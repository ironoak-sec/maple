//! Statement and control-flow lowering (if/else, switch, try/catch, loops, assignments, and C preprocessor conditionals).

use super::*;

/// Flattens a Rust `block` (`"{" statements block_tail "}"`) into `(leading_stmts, trailing_expr)`
/// in exact source order, properly preserving all `block_continuation` and `bare_match_continuation`
/// items following `if`/`for`/`while`/`loop`/`match`/`unsafe`/`const`/`try`/`gen` expressions.
pub(super) fn flatten_rust_block_items<'t, 'g>(
    body: NodeRef<'t, 'g>,
) -> (Vec<NodeRef<'t, 'g>>, Option<NodeRef<'t, 'g>>) {
    let mut items: Vec<NodeRef<'t, 'g>> = Vec::new();
    let mut stack: Vec<NodeRef<'t, 'g>> = Vec::new();
    let body_kids: Vec<_> = body
        .children()
        .filter(|c| !matches!(node_text(*c).trim(), "{" | "}" | ""))
        .collect();
    for ch in body_kids.into_iter().rev() {
        stack.push(ch);
    }
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        let ct = node_text(cur).trim();
        if ct.is_empty() || matches!(ct, "{" | "}" | ";") {
            continue;
        }
        if matches!(
            ck,
            "statements" | "block_tail" | "block_continuation" | "bare_match_continuation"
        ) {
            let kids: Vec<_> = cur
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            for ch in kids.into_iter().rev() {
                stack.push(ch);
            }
            continue;
        }
        if ck == "statement_attributes" {
            continue;
        }
        items.push(cur);
    }

    let trailing = if let Some(&last) = items.last() {
        let lk = last.kind();
        let is_non_value_stmt = matches!(
            lk,
            "statement"
                | "nonempty_statement"
                | "empty_statement"
                | "let_statement"
                | "use_item"
                | "struct_item"
                | "enum_item"
                | "trait_item"
                | "impl_item"
                | "static_item"
                | "const_item"
                | "type_item"
                | "alias_item"
                | "module_item"
                | "extern_crate_item"
                | "extern_block_item"
                | "block_function_item"
                | "function_item"
                | "macro_rules_definition"
                | "attributed_stmt"
                | "attributed_statement"
        ) || node_text(last).trim_end().ends_with(';');
        if is_non_value_stmt { None } else { items.pop() }
    } else {
        None
    };

    (items, trailing)
}

// -----------------------------------------------------------------------------
// Statement Lowering (CFG Construction)
// -----------------------------------------------------------------------------

pub(super) fn lower_stmt(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    if depth > 128 || fb.is_cur_terminated() {
        return;
    }
    let kind = node.kind();

    // Function-local Python imports (`import pkg.mod`, `from pkg import fn`): record into
    // `fb.local_imports` (flushed into `file.imports`) so lazy imports inside route handlers
    // are visible to both the cross-file linker and sibling context discovery!
    if fb.language == "python"
        && (matches!(kind, "import_statement" | "import_from_statement")
            || (kind == "simple_statement" && {
                let trimmed = node_text(node).trim();
                trimmed.starts_with("import ") || trimmed.starts_with("from ")
            }))
    {
        extract_python_import_into(&mut fb.local_imports, node);
        return;
    }

    // Nested functions / decorated nested functions (e.g. Flask `@app.route` inside `create_app`):
    // lower into their own `LoweredFunction` so their `return` NEVER terminates the enclosing function!
    if is_function_node(fb.language, node) {
        if fb.language == "rust"
            && let Some((vfn_name, vcs)) = prove_rust_regex_validator_fn(node)
        {
            fb.rust_validator_fn_charsets.insert(vfn_name, vcs);
        }
        lower_nested_function(fb, node, &[]);
        return;
    }
    // Rust local `#[derive(...Validate...)] struct S { #[validate(custom(function = "f"))] field: ... }`:
    // bind `(S, field) -> proven_cs` STRICTLY when `f` was body-proven in `rust_validator_fn_charsets`!
    if fb.language == "rust"
        && matches!(
            kind,
            "attributed_stmt" | "attributed_statement" | "struct_item"
        )
    {
        let stxt = node_text(node);
        if stxt.contains("validate(")
            && let Some(sitem) = if kind == "struct_item" {
                Some(node)
            } else {
                find_first(node, |n| n.kind() == "struct_item")
            }
        {
            record_rust_validate_struct_fields(fb, sitem);
        }
    }
    if kind == "decorated_definition" {
        let decs = extract_decorators_from_wrapper(node);
        if let Some(inner_fn) = find_first(node, |n| is_function_node(fb.language, n)) {
            lower_nested_function(fb, inner_fn, &decs);
            return;
        }
    }

    // Nested classes / Rust local `impl` blocks inside method bodies:
    // lower their methods as nested functions with `class_name = Some(local_cname)`.
    if matches!(kind, "class_declaration" | "class_definition" | "impl_item")
        && let Some(local_cname) = extract_type_name(fb.language, node)
    {
        let prev_class = fb.class_name.replace(local_cname);
        let mut stack = vec![node];
        while let Some(cur) = stack.pop() {
            if cur.byte_range() != node.byte_range() && is_function_node(fb.language, cur) {
                lower_nested_function(fb, cur, &[]);
                continue;
            }
            push_children_rev(&mut stack, cur);
        }
        fb.class_name = prev_class;
        return;
    }

    // Rust local `static` / `const` items inside function bodies (e.g.
    // `static _RE: std::sync::LazyLock<regex::Regex> = std::sync::LazyLock::new(|| regex::Regex::new("...").unwrap());`
    // or `const BASE: &str = "/var/app";`): bind the declared identifier to its initializer!
    if fb.language == "rust" && matches!(kind, "static_item" | "const_item") {
        let kids: Vec<_> = node
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if let Some(eq_pos) = kids.iter().position(|c| node_text(*c).trim() == "=")
            && let Some(&rhs_node) = kids.get(eq_pos + 1)
            && let Some(name_node) = kids[..eq_pos]
                .iter()
                .copied()
                .find(|c| c.kind() == "ident_name" || is_ident_kind(c.kind()))
        {
            let name = node_text(name_node).trim().to_string();
            if !name.is_empty() && name != "_" {
                let span = node_span(node);
                let rhs_v = lower_expr(fb, rhs_node, depth + 1);
                let dst = fb.get_or_alloc_var(&name);
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst,
                        src1: rhs_v,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, rhs_v);
                // Extract anchored regex pattern inside `LazyLock::new(|| Regex::new(pat)...)` /
                // `Lazy::new(|| Regex::new(pat)...)` / `Regex::new(pat)` initializers!
                let rhs_txt = node_text(rhs_node);
                if (rhs_txt.contains("Regex::new") || rhs_txt.contains("RegexBuilder::new"))
                    && let Some(pat_str) = extract_rust_regex_new_pattern(rhs_node)
                    && let Some(cs) = charset::compile_anchored_regex_charset_for_lang(
                        &pat_str, "rust", true, true,
                    )
                {
                    fb.var_regex_charset.insert(dst, cs);
                }
            }
        }
        return;
    }

    // C++ most-vexing-parse disambiguation: a standalone single-argument qualified call
    // such as `std::system(buf);` or `std::free(ptr);` parses syntactically as
    // `declaration(type_specifier(qualified_type), init_declarator(parenthesized_declarator(arg)))`.
    // When `arg` is already a known variable (or the qualified name is a known call/sink),
    // lower it directly as a function call!
    if fb.language == "cpp"
        && kind == "declaration"
        && let Some(ts) = child_of_kind(node, "type_specifier")
        && let Some(qtype) = find_first(ts, |n| n.kind() == "qualified_type")
        && let Some(init_list) = child_of_kind(node, "init_declarator_list")
        && let Some(pdecl) = find_first(init_list, |n| n.kind() == "parenthesized_declarator")
        && !node_text(init_list).contains('=')
        && let Some(arg_node) = pdecl
            .children()
            .find(|c| !matches!(node_text(*c).trim(), "(" | ")" | ""))
    {
        let callee_raw = node_text(qtype).trim().to_string();
        let arg_txt = node_text(arg_node).trim();
        let arg_known = fb.var_ids.contains_key(&normalize_var_name("cpp", arg_txt));
        let lower_callee = callee_raw.to_ascii_lowercase();
        let (_, mname) = split_callee(&callee_raw);
        let is_known_call = matches!(
            lower_callee.as_str(),
            "std::system" | "std::free" | "std::remove" | "std::puts" | "std::printf"
        ) || !catalog::classify_sinks_with_types(
            "cpp",
            &callee_raw,
            Some("std"),
            None,
            None,
            &mname,
            &[arg_txt.to_string()],
            &[None],
        )
        .is_empty();
        if arg_known || is_known_call {
            let _ = lower_call_expr(
                fb,
                node,
                CallParts {
                    callee_raw,
                    args: vec![arg_node],
                    receiver_node: None,
                    callee_expr_node: None,
                    macro_arg_slices: Vec::new(),
                    turbofish_type: None,
                },
                node_span(node),
                depth + 1,
            );
            return;
        }
    }

    // Record local variable declared types (`InitialDirContext idc = ...`, `XPath xp = ...`,
    // Java `try (ObjectInputStream ois = ...)` `resource`, C# `using (StreamReader sr = ...)`,
    // C/C++ unsigned/pointer/uninitialized locals)
    if matches!(
        kind,
        "local_declaration"
            | "local_variable_declaration"
            | "declaration"
            | "using_resource"
            | "resource"
    ) {
        record_typed_decl_into(node, &mut fb.var_types);
        if is_c_or_cpp(fb.language) && kind == "declaration" {
            record_c_local_decl_metadata(fb, node);
        }
    }

    // Unwrap block/statement wrapper spines iteratively
    if is_stmt_wrapper_kind(kind)
        && !is_return_node(node)
        && !is_terminating_jump_node(node)
        && !is_if_node(node)
        && !is_switch_node(node)
        && !is_loop_node(node)
        && !is_try_node(node)
        && !is_php_echo_node(node)
        && !is_py_assignment_wrapper(node)
        && !is_py_import_wrapper(node)
    {
        let children = flatten_stmt_wrappers(node);
        if is_c_or_cpp(fb.language)
            && children
                .iter()
                .any(|c| classify_c_preproc_conditional(*c).is_some() || has_leading_c_preproc(*c))
        {
            let items = flatten_c_preproc_items(&children);
            lower_c_preproc_items(fb, &items, depth + 1);
            return;
        }
        for child in children {
            if fb.is_cur_terminated() {
                break;
            }
            lower_stmt(fb, child, depth + 1);
        }
        return;
    }

    // Return statements
    if is_return_node(node) {
        lower_return(fb, node, depth);
        return;
    }

    // Terminating jumps (`throw`, `raise`, `break`, `continue`)
    if is_terminating_jump_node(node) {
        lower_terminating_jump(fb, node, depth);
        return;
    }

    // Branch statements (`if` / `elif` / `else`)
    if is_if_node(node) {
        lower_if(fb, node, depth);
        return;
    }

    // Switch / Match statements
    if is_switch_node(node) {
        lower_switch(fb, node, depth);
        return;
    }

    // Loops (`while`, `for`, `do`, `loop`)
    if is_loop_node(node) {
        lower_loop(fb, node, depth);
        return;
    }

    // Python `with expr as var: suite`
    if kind == "with_statement" {
        lower_with_stmt(fb, node, depth);
        return;
    }

    // Try / Catch / Finally: lower catch and finally blocks even when try ends in return.
    if is_try_node(node) {
        lower_try_stmt(fb, node, depth);
        return;
    }

    // Variable declarations & assignments
    if lower_assignment_or_decl(fb, node, depth) {
        return;
    }

    // PHP echo statement
    if is_php_echo_node(node) {
        lower_php_echo(fb, node, depth);
        return;
    }

    // PHP standalone `include`/`require` or backtick shell command statement
    if matches!(fb.language, "php" | "php_only")
        && matches!(kind, "include_expression" | "shell_command_expression")
    {
        let _ = lower_expr(fb, node, depth + 1);
        return;
    }

    // Bash `command` pairing a `compound_command` (`while_statement`) with sibling `redirects`
    // (e.g. `while IFS= read -r line; do ... done <<< "$user_input"`):
    if fb.language == "bash"
        && kind == "command"
        && let Some(while_node) = find_first(node, |n| n.kind() == "while_statement")
    {
        let mut redir_var: Option<u16> = None;
        for ch in node.children() {
            if matches!(ch.kind(), "redirects" | "redirect") {
                if let Some(rv) = extract_bash_input_redirect_var(fb, ch) {
                    redir_var = Some(rv);
                }
                check_bash_net_redirects(fb, ch, node_span(ch));
            }
        }
        let prev_redir = fb.pending_bash_redir_var;
        if redir_var.is_some() {
            fb.pending_bash_redir_var = redir_var;
        }
        lower_loop(fb, while_node, depth + 1);
        fb.pending_bash_redir_var = prev_redir;
        return;
    }

    // Bash simple_command
    if fb.language == "bash" && kind == "simple_command" {
        if node.parent().is_none_or(|p| p.kind() != "simple_command") {
            lower_bash_command(fb, node);
        }
        return;
    }

    // C++ `delete p;` / `delete[] p;` statement
    if fb.language == "cpp" && kind == "delete_expression" {
        if let Some(target) = node
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .last()
        {
            let ptr_var = lower_expr(fb, target, depth + 1);
            emit_c_free(fb, ptr_var, node_span(node));
        }
        return;
    }

    // C/C++ standalone pointer/scalar increment/decrement statement (`p++;`, `++p;`, `p--;`, `--p;`)
    if is_c_or_cpp(fb.language) {
        let stxt = node_text(node).trim().trim_end_matches(';').trim();
        if (stxt.starts_with("++")
            || stxt.starts_with("--")
            || stxt.ends_with("++")
            || stxt.ends_with("--"))
            && !stxt.contains('=')
            && !stxt.contains('(')
        {
            let kids: Vec<_> = node
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            let target_node = if kids.len() == 2 && node_text(kids[1]).trim() == ";" {
                kids[0]
            } else {
                node
            };
            let _ = lower_expr(fb, target_node, depth + 1);
            return;
        }
    }

    // C++ standalone stream insertion/extraction statement (`std::cout << ...;`, `std::cin >> x;`, `ss << data;`)
    if fb.language == "cpp" && kind == "shift_expression" {
        let _ = lower_expr(fb, node, depth + 1);
        return;
    }

    // Standalone expression / call statement
    if let Some(parts) = decompose_call(node) {
        let is_term_call = is_terminating_callee(&parts.callee_raw);
        let _ = lower_call_expr(fb, node, parts, node_span(node), depth + 1);
        if is_term_call {
            fb.mark_terminated();
        }
        return;
    }

    // Recurse into children for unrecognized statement wrappers (e.g. `expression_statement`)
    for child in node.children() {
        if fb.is_cur_terminated() {
            break;
        }
        if is_punct_or_keyword_leaf(child) {
            continue;
        }
        lower_stmt(fb, child, depth + 1);
    }
}

fn is_py_aug_assign_kind(kind: &str) -> bool {
    matches!(
        kind,
        "augmented_assignment"
            | "add"
            | "sub"
            | "mul"
            | "div"
            | "mod"
            | "floor_div"
            | "pow"
            | "bit_and"
            | "bit_or"
            | "bit_xor"
            | "lshift"
            | "rshift"
            | "matmul"
    )
}

pub(super) fn is_py_assignment_wrapper(node: NodeRef<'_, '_>) -> bool {
    node.kind() == "simple_statement"
        && node.children().any(|c| {
            matches!(c.kind(), "assignment" | "annotated_assignment")
                || (is_py_aug_assign_kind(c.kind()) && c.children().count() >= 3)
        })
}

fn lower_with_stmt(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let span = node_span(node);
    // Bind every `with_item` (`expr as target`)
    let mut stack = vec![node];
    let mut suite_node = None;
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if ck == "suite" || ck == "strict_suite" {
            suite_node = Some(cur);
            continue;
        }
        if ck == "with_item" {
            let kids: Vec<_> = cur
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if let Some(as_pos) = kids.iter().position(|c| node_text(*c).trim() == "as") {
                if as_pos > 0 && as_pos + 1 < kids.len() {
                    let expr_var = lower_expr(fb, kids[as_pos - 1], depth + 1);
                    let tgt_txt = node_text(kids[as_pos + 1]).trim();
                    let tgt_name = find_first(kids[as_pos + 1], is_ident_node)
                        .map(|n| node_text(n).trim())
                        .unwrap_or(tgt_txt);
                    if !tgt_name.is_empty() {
                        let dst = fb.get_or_alloc_var(tgt_name);
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: expr_var,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, expr_var);
                    }
                }
            } else if let Some(&first) = kids.first() {
                let _ = lower_expr(fb, first, depth + 1);
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    if let Some(suite) = suite_node {
        lower_stmt(fb, suite, depth + 1);
    }
}

pub(super) fn emit_return_inst(fb: &mut FnBuilder<'_>, ret_var: u16, span: (u32, u32)) {
    // Hybrid Lambda Lifting escape site (return):
    // 1. Flush any previously escaped lambdas whose captured variables were mutated after escape.
    flush_escaped_mutated_lambdas(fb, span);
    // 2. If returning a lifted closure, emit a synthetic escape call using the parent
    //    registers at the return point and merge its return value into `ret_var`!
    if let Some(lname) = fb.tmp_lambda_fn.get(&ret_var).cloned()
        && let Some(esc_ret) = emit_lifted_lambda_escape_call(fb, &lname, span)
    {
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst: ret_var,
                src1: ret_var,
                src2: esc_ret,
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(ret_var, ret_var, esc_ret);
    }
    // Route handlers (Flask, FastAPI, NestJS, Ktor, etc.) returning a dynamically constructed
    // HTML template string (or Flask route response string built via `+=` / concatenation) directly
    // to the HTTP client constitute an XSS sink.
    // SOUNDNESS: NEVER emit XSS on non-HTML class/dataclass constructors (e.g. `SolvedDependency(...)`),
    // dicts, lists, or undecorated Python helper functions returning non-HTML values!
    let flags = fb.var_str_flags.get(&ret_var).copied().unwrap_or(0);
    let ret_is_non_html_obj = fb.var_dict_entries.contains_key(&ret_var)
        || fb.var_list_items.contains_key(&ret_var)
        || fb.var_resolved_type.get(&ret_var).is_some_and(|ty| {
            let tl = ty.to_ascii_lowercase();
            !matches!(
                tl.as_str(),
                "str" | "string" | "html" | "markup" | "safestring"
            ) && !tl.contains("response")
                && !tl.contains("html")
        });
    let py_route_str_return = fb.language == "python"
        && !fb.decorators.is_empty()
        && !ret_is_non_html_obj
        && (flags & STR_FLAG_IS_STR) != 0;
    if fb.is_entrypoint
        && !fb.var_const_str.contains_key(&ret_var)
        && !ret_is_non_html_obj
        && (flags & STR_FLAG_DYNAMIC) != 0
        && ((flags & STR_FLAG_HINT_HTML) != 0 || py_route_str_return || fb.ruby_html_content_type)
    {
        emit_sink_inst(fb, 3, HAZ_XSS, Some("html"), ret_var, span);
    }
    let has_http_mapping_dec = fb.decorators.iter().any(|d| {
        let dl = d.to_ascii_lowercase();
        dl.contains("getmapping")
            || dl.contains("postmapping")
            || dl.contains("putmapping")
            || dl.contains("deletemapping")
            || dl.contains("patchmapping")
            || dl.contains("requestmapping")
    });
    if matches!(fb.language, "java" | "kotlin")
        && (fb.is_entrypoint || has_http_mapping_dec)
        && !fb.var_const_str.contains_key(&ret_var)
        && (flags & STR_FLAG_DYNAMIC) != 0
        && (flags & STR_FLAG_HINT_REDIRECT) != 0
    {
        emit_sink_inst(fb, 11, HAZ_REDIRECT, None, ret_var, span);
    }
    if let Some(&cs_idx) = fb.var_from_call.get(&ret_var)
        && let Some(cs) = fb.call_sites.get_mut(cs_idx)
    {
        cs.ret_reaches_caller_ret = true;
    }
    fb.emit(
        MapleInst {
            op: OP_RETURN,
            aux: 0,
            dst: 0,
            src1: ret_var,
            src2: 0,
            imm: 0,
        },
        span,
    );
    fb.mark_terminated();
}

pub(super) fn is_builtin_noreturn_call(
    language: &str,
    callee_lower: &str,
    method_lower: &str,
) -> bool {
    match language {
        "c" | "cpp" => matches!(
            callee_lower,
            "abort"
                | "exit"
                | "_exit"
                | "quick_exit"
                | "thrd_exit"
                | "__assert_fail"
                | "_wassert"
                | "__assert_rtn"
                | "__builtin_trap"
                | "longjmp"
                | "siglongjmp"
                | "std::abort"
                | "std::exit"
                | "std::terminate"
                | "err"
                | "errx"
                | "verr"
                | "verrx"
        ),
        "go" => matches!(
            callee_lower,
            "os.exit" | "panic" | "log.fatal" | "log.fatalf" | "log.fatalln"
        ),
        "python" => matches!(callee_lower, "sys.exit" | "os._exit"),
        "javascript" | "typescript" => callee_lower == "process.exit",
        "rust" => {
            let c = callee_lower.trim_end_matches('!');
            let m = method_lower.trim_end_matches('!');
            matches!(
                c,
                "panic"
                    | "std::process::exit"
                    | "std::process::abort"
                    | "core::panic"
                    | "std::panic"
                    | "unreachable"
                    | "todo"
                    | "unimplemented"
            ) || (matches!(m, "panic" | "unreachable" | "todo" | "unimplemented")
                && (c == m || c.starts_with("std::") || c.starts_with("core::")))
        }
        "php" | "php_only" => matches!(callee_lower, "exit" | "die"),
        "java" | "kotlin" => {
            callee_lower == "system.exit" || callee_lower == "java.lang.system.exit"
        }
        "csharp" => matches!(
            callee_lower,
            "environment.exit"
                | "system.environment.exit"
                | "environment.failfast"
                | "system.environment.failfast"
        ),
        _ => false,
    }
}

fn is_terminating_callee(callee_raw: &str) -> bool {
    let lower = callee_raw.trim().to_ascii_lowercase();
    let leaf = lower.rsplit(['.', ':', '>']).next().unwrap_or(&lower);
    matches!(
        lower.as_str(),
        "sys.exit"
            | "os.exit"
            | "os._exit"
            | "process.exit"
            | "system.exit"
            | "flask.abort"
            | "panic!"
            | "unreachable!"
            | "std::process::exit"
    ) || matches!(leaf, "abort" | "halt" | "die" | "exit" | "panic!")
}

pub(super) fn is_terminating_jump_node(node: NodeRef<'_, '_>) -> bool {
    let kind = node.kind();
    if matches!(
        kind,
        "throw_statement"
            | "throw_expression"
            | "raise_statement"
            | "break_statement"
            | "continue_statement"
            | "break_expression"
            | "continue_expression"
            | "block_tail_break_expression"
    ) {
        return true;
    }
    if kind == "jump_statement" {
        let t = node_text(node).trim_start();
        return t.starts_with("break") || t.starts_with("continue") || t.starts_with("throw");
    }
    if matches!(
        kind,
        "simple_statement"
            | "matched_statement"
            | "closed_statement"
            | "statement"
            | "statement_node"
            | "non_if_statement"
            | "open_statement"
            | "non_if_stmt"
            | "open_stmt"
            | "unlabeled_statement"
    ) {
        let first = first_non_empty_child_text(node);
        return matches!(first, "raise" | "throw" | "break" | "continue");
    }
    false
}

pub(super) fn lower_terminating_jump(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let first = first_non_empty_child_text(node);
    let kind = node.kind();
    if kind == "break_statement" || kind == "break_expression" || first == "break" {
        if let Some(&target) = fb.break_targets.last() {
            let cur = fb.cur_block;
            fb.connect_fallthrough(cur, target);
        }
        if !fb.break_exit_snaps.is_empty() {
            let snap = fb.snapshot_flow_state();
            if let Some(exits) = fb.break_exit_snaps.last_mut() {
                exits.push(snap);
            }
        }
        fb.mark_terminated();
        return;
    }
    if kind == "continue_statement" || kind == "continue_expression" || first == "continue" {
        if let Some(&target) = fb.continue_targets.last() {
            let cur = fb.cur_block;
            fb.connect_fallthrough(cur, target);
        }
        fb.mark_terminated();
        return;
    }
    // `throw expr` / `raise expr`: evaluate inner expression then terminate block
    for child in node.children() {
        let t = node_text(child).trim();
        if matches!(t, "raise" | "throw" | ";" | "" | "\n") {
            continue;
        }
        let _ = lower_expr(fb, child, depth + 1);
    }
    fb.mark_terminated();
}

pub(super) fn lower_return(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let span = node_span(node);
    if fb.language == "go" {
        let exprs = collect_go_return_exprs(node);
        let mut slot_vars: Vec<u16> = Vec::with_capacity(exprs.len());
        for (idx, &e) in exprs.iter().enumerate() {
            if idx == fb.return_slot_index {
                record_factory_return_from_expr(fb, e);
            }
            slot_vars.push(lower_expr(fb, e, depth + 1));
        }
        let ret_var = slot_vars
            .get(fb.return_slot_index)
            .copied()
            .unwrap_or_else(|| fb.emit_unknown_clean(span));
        emit_return_inst(fb, ret_var, span);
        return;
    }
    // Find the expression child after the `return` keyword
    let mut expr_node = None;
    let mut saw_return = false;
    for child in node.children() {
        let t = node_text(child).trim();
        if t == "return" || child.kind() == "return" || child.kind() == "keyword_return" {
            saw_return = true;
            continue;
        }
        if saw_return && !matches!(t, ";" | "" | "\n") {
            expr_node = Some(child);
            break;
        }
    }
    let ret_expr_txt = expr_node.map(|e| node_text(e).trim());
    let ret_var = match expr_node {
        Some(e) => {
            record_factory_return_from_expr(fb, e);
            lower_expr(fb, e, depth + 1)
        }
        None => fb.emit_unknown_clean(span),
    };
    if is_c_or_cpp(fb.language) {
        emit_c_memory_leak_checks(fb, expr_node.map(|_| ret_var), ret_expr_txt, span);
    }
    emit_return_inst(fb, ret_var, span);
}

fn has_leading_c_preproc(node: NodeRef<'_, '_>) -> bool {
    let raw = node_text(node).trim_start();
    raw.starts_with('#')
}

/// Extracts leading `#if`/`#ifdef`/`#ifndef`/`#elif`/`#else`/`#endif` lines embedded inside a C/C++
/// statement node (when Ironoak C attaches `conditional_directive`/`preproc_conditional` inside
/// `conditional_expression_fragment` before an expression statement) into an interleaved
/// `CPreprocItem` stream alongside sibling `preprocessor_line` nodes.
fn flatten_c_preproc_items<'t, 'g>(stmts: &[NodeRef<'t, 'g>]) -> Vec<CPreprocItem<'t, 'g>> {
    let mut out = Vec::with_capacity(stmts.len() + 4);
    for &st in stmts {
        if let Some(d) = classify_c_preproc_conditional(st) {
            out.push(CPreprocItem::Dir(d));
            continue;
        }
        let raw = node_text(st);
        if raw.trim_start().starts_with('#') {
            for line in raw.lines() {
                let lt = line.trim();
                if lt.is_empty() {
                    continue;
                }
                if !lt.starts_with('#') {
                    break;
                }
                if let Some(d) = classify_c_preproc_line_text(lt) {
                    out.push(CPreprocItem::Dir(d));
                }
            }
        }
        out.push(CPreprocItem::Stmt(st));
    }
    out
}

fn classify_c_preproc_line_text(raw: &str) -> Option<CPreprocDir> {
    let after_hash = raw.trim().strip_prefix('#')?.trim_start();
    let kw_len = after_hash
        .bytes()
        .take_while(|b| b.is_ascii_alphabetic())
        .count();
    let kw = &after_hash[..kw_len];
    let rest = after_hash[kw_len..].trim();
    match kw {
        "if" => {
            if rest == "0" {
                Some(CPreprocDir::OpenZero)
            } else {
                Some(CPreprocDir::Open)
            }
        }
        "ifdef" | "ifndef" => Some(CPreprocDir::Open),
        "elif" | "elifdef" | "elifndef" => Some(CPreprocDir::Elif),
        "else" => Some(CPreprocDir::Else),
        "endif" => Some(CPreprocDir::Endif),
        _ => None,
    }
}

fn classify_c_preproc_conditional(node: NodeRef<'_, '_>) -> Option<CPreprocDir> {
    if !matches!(
        node.kind(),
        "preprocessor_line" | "preproc_conditional" | "conditional_line"
    ) {
        return None;
    }
    classify_c_preproc_line_text(node_text(node))
}

/// Lowers a C/C++ interleaved preprocessor-directive + statement stream, turning balanced
/// `#if`/`#ifdef`/`#ifndef ... #elif ... #else ... #endif` preprocessor conditionals into mutually
/// exclusive CFG branches instead of straight-line sequential code.
///
/// This prevents false use-after-free and double-free alarms across mutually exclusive platform/allocator
/// compilation arms (e.g. `#elif HAVE_MALLOC_SIZE { free(ptr); } #else { oldsize = *(size_t*)realptr; free(realptr); }`).
fn lower_c_preproc_items(fb: &mut FnBuilder<'_>, items: &[CPreprocItem<'_, '_>], depth: u32) {
    if depth > 64 {
        return;
    }
    let mut i = 0usize;
    while i < items.len() {
        if fb.is_cur_terminated() {
            break;
        }
        let dir = match items[i] {
            CPreprocItem::Dir(d) => Some(d),
            CPreprocItem::Stmt(st) => {
                lower_stmt(fb, st, depth);
                i += 1;
                continue;
            }
        };
        if !matches!(dir, Some(CPreprocDir::Open | CPreprocDir::OpenZero)) {
            i += 1;
            continue;
        }

        // Scan forward for balanced `#elif` / `#else` / `#endif` at nesting depth 1.
        let mut nest = 1usize;
        let mut arm_ranges: Vec<(bool, usize, usize)> = Vec::new(); // (is_dead_zero, start, end)
        let mut cur_arm_start = i + 1;
        let mut cur_arm_dead = dir == Some(CPreprocDir::OpenZero);
        let mut has_else = false;
        let mut endif_pos: Option<usize> = None;

        let mut j = i + 1;
        while j < items.len() {
            if let CPreprocItem::Dir(d) = items[j] {
                match d {
                    CPreprocDir::Open | CPreprocDir::OpenZero => nest += 1,
                    CPreprocDir::Elif if nest == 1 => {
                        arm_ranges.push((cur_arm_dead, cur_arm_start, j));
                        cur_arm_start = j + 1;
                        cur_arm_dead = false;
                    }
                    CPreprocDir::Else if nest == 1 => {
                        arm_ranges.push((cur_arm_dead, cur_arm_start, j));
                        cur_arm_start = j + 1;
                        cur_arm_dead = false;
                        has_else = true;
                    }
                    CPreprocDir::Endif => {
                        nest -= 1;
                        if nest == 0 {
                            arm_ranges.push((cur_arm_dead, cur_arm_start, j));
                            endif_pos = Some(j);
                            break;
                        }
                    }
                    _ => {}
                }
            }
            j += 1;
        }

        let Some(end_idx) = endif_pos else {
            // Unbalanced directive inside this block (e.g. preprocessor splits braces): fall back safely.
            i += 1;
            continue;
        };

        let mut live_arms: Vec<&[CPreprocItem<'_, '_>]> = arm_ranges
            .into_iter()
            .filter_map(|(dead, s, e)| (!dead).then_some(&items[s..e]))
            .collect();
        if !has_else {
            live_arms.push(&[]);
        }

        if live_arms.is_empty() {
            i = end_idx + 1;
            continue;
        }
        if live_arms.len() == 1 {
            lower_c_preproc_items(fb, live_arms[0], depth + 1);
            i = end_idx + 1;
            continue;
        }

        let pre_snap = fb.snapshot_flow_state();
        let merge_blk = fb.new_block();
        let mut dispatch_blk = fb.cur_block;
        let mut joined_snap: Option<Box<FlowSnapshot>> = None;
        let mut any_live_tail = false;

        for (arm_idx, arm) in live_arms.iter().enumerate() {
            let is_last = arm_idx + 1 == live_arms.len();
            let arm_blk = if is_last {
                dispatch_blk
            } else {
                let b_arm = fb.new_block();
                let b_next = fb.new_block();
                fb.set_branch_edges(dispatch_blk, b_arm, b_next);
                dispatch_blk = b_next;
                b_arm
            };

            fb.restore_flow_state(&pre_snap);
            fb.switch_to(arm_blk);
            lower_c_preproc_items(fb, arm, depth + 1);
            let arm_tail = fb.cur_block;
            let arm_term = fb.is_cur_terminated();
            let arm_snap = fb.snapshot_flow_state();
            fb.connect_fallthrough(arm_tail, merge_blk);

            if !arm_term {
                any_live_tail = true;
                if let Some(prev) = joined_snap.take() {
                    fb.restore_flow_state(&prev);
                    fb.join_flow_states(&prev, &arm_snap);
                    joined_snap = Some(fb.snapshot_flow_state());
                } else {
                    joined_snap = Some(arm_snap);
                }
            }
        }

        if let Some(js) = joined_snap {
            fb.restore_flow_state(&js);
        } else {
            fb.restore_flow_state(&pre_snap);
        }
        fb.switch_to(merge_blk);
        if !any_live_tail {
            fb.mark_terminated();
        }
        i = end_idx + 1;
    }
}

fn lower_if(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let span = node_span(node);
    let kids: Vec<_> = node.children().collect();

    // Extract optional Go-style init statement (`if init; cond { ... }`), condition, then_body,
    // and optional elif/else branches across all Ironoak grammars.
    let mut init_node = None;
    let mut cond_node = None;
    let mut then_body = None;
    let mut else_nodes = Vec::new();

    // Detect `condition_simple_statement` / `condition_short_var_declaration` or a `";"` separator
    // preceding the actual condition (Go `if err := foo(); err != nil { ... }`).
    let semi_pos = kids.iter().position(|k| node_text(*k).trim() == ";");

    for (i, &ch) in kids.iter().enumerate() {
        let ck = ch.kind();
        let ct = node_text(ch).trim();
        if matches!(
            ct,
            "if" | "elif" | "else" | ":" | ";" | "(" | ")" | "then" | "fi" | ""
        ) {
            continue;
        }
        if ck.contains("elif") || ck.contains("else") {
            else_nodes.push(ch);
            continue;
        }
        if matches!(
            ck,
            "condition_simple_statement"
                | "condition_short_var_declaration"
                | "for_initializer"
                | "for_init"
                | "init_statement"
        ) || semi_pos.is_some_and(|sp| i < sp)
        {
            if init_node.is_none() {
                init_node = Some(ch);
            }
            continue;
        }
        if cond_node.is_none() {
            cond_node = Some(ch);
        } else if then_body.is_none() {
            then_body = Some(ch);
        } else {
            // C/Java `if (cond) stmt else stmt` where `else` was skipped above
            let prev_is_else = i > 0 && node_text(kids[i - 1]).trim() == "else";
            if prev_is_else || !else_nodes.is_empty() {
                else_nodes.push(ch);
            }
        }
    }

    // Lower Go `if init; cond` init statement BEFORE evaluating the condition!
    if let Some(init) = init_node {
        lower_stmt(fb, init, depth + 1);
    }

    // Handle Rust `if let Pat = expr` (`let_tail` inside `condition_top`) and
    // C++ `if (Type var = init_expr)` (`condition_declaration`)
    let mut if_let_bindings: Vec<(String, u16)> = Vec::new();
    let cond_var = match cond_node {
        Some(c) => {
            if let Some(lt) = find_first(c, |n| n.kind() == "let_tail") {
                if let Some((bound_names, rhs_v)) = lower_rust_let_tail(fb, lt, depth + 1) {
                    for bn in bound_names {
                        if_let_bindings.push((bn, rhs_v));
                    }
                }
                fb.emit_unknown_clean(span)
            } else if is_c_or_cpp(fb.language)
                && let Some(cdecl) = find_first(c, |n| n.kind() == "condition_declaration")
            {
                lower_cpp_condition_decl(fb, cdecl, depth + 1)
                    .unwrap_or_else(|| fb.emit_unknown_clean(span))
            } else {
                let prev_cond = fb.in_condition;
                fb.in_condition = true;
                let v = lower_expr(fb, c, depth + 1);
                fb.in_condition = prev_cond;
                v
            }
        }
        None => fb.emit_unknown_clean(span),
    };
    let guards = cond_node
        .map(|c| extract_guard_sanitizers(fb, c))
        .unwrap_or_default();

    let cond_const = fb.var_const_int.get(&cond_var).copied();
    let pre_snap = fb.snapshot_flow_state();

    let cond_blk = fb.cur_block;
    fb.emit(
        MapleInst {
            op: OP_BRANCH_CONST,
            aux: 0,
            dst: 0,
            src1: cond_var,
            src2: 0,
            imm: 0,
        },
        span,
    );

    let then_blk = fb.new_block();
    let else_blk = fb.new_block();
    let merge_blk = fb.new_block();
    fb.set_branch_edges(cond_blk, then_blk, else_blk);

    // Detect dominating `PHP_SAPI === 'cli'` / `php_sapi_name() === 'cli'` guard:
    // `Some(true)` -> true branch is CLI; `Some(false)` -> false branch is CLI!
    let php_cli_branch_side = if matches!(fb.language, "php" | "php_only") {
        cond_node.and_then(detect_php_sapi_cli_condition)
    } else {
        None
    };
    let prev_php_cli = fb.in_php_cli_branch;

    // True branch
    fb.switch_to(then_blk);
    if php_cli_branch_side == Some(true) {
        fb.in_php_cli_branch = true;
        emit_php_cli_clear_http_taint(fb, span);
    }
    for (bn, rhs_v) in &if_let_bindings {
        let dst = fb.get_or_alloc_var(bn);
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: *rhs_v,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, *rhs_v);
    }
    for g in &guards {
        if g.on_true {
            emit_guard_spec(fb, g, span);
        }
    }
    if let Some(tb) = then_body {
        lower_stmt(fb, tb, depth + 1);
    }
    let then_tail = fb.cur_block;
    let then_term = fb.is_cur_terminated();
    let then_cli = fb.in_php_cli_branch;
    let then_snap = fb.snapshot_flow_state();
    fb.connect_fallthrough(then_tail, merge_blk);

    // False branch (elif / else)
    fb.restore_flow_state(&pre_snap);
    fb.in_php_cli_branch = prev_php_cli;
    fb.switch_to(else_blk);
    if php_cli_branch_side == Some(false) {
        fb.in_php_cli_branch = true;
        emit_php_cli_clear_http_taint(fb, span);
    }
    for g in &guards {
        if !g.on_true {
            emit_guard_spec(fb, g, span);
        }
    }
    lower_else_chain(fb, &else_nodes, depth + 1);
    let else_tail = fb.cur_block;
    let else_term = fb.is_cur_terminated();
    let else_cli = fb.in_php_cli_branch;
    let else_snap = fb.snapshot_flow_state();
    fb.connect_fallthrough(else_tail, merge_blk);

    // Soundly join concrete flow state at merge_blk
    if let Some(c) = cond_const {
        if c != 0 {
            fb.restore_flow_state(&then_snap);
            fb.in_php_cli_branch = then_cli;
        } else {
            fb.restore_flow_state(&else_snap);
            fb.in_php_cli_branch = else_cli;
        }
    } else if then_term && !else_term {
        fb.restore_flow_state(&else_snap);
        fb.in_php_cli_branch = else_cli;
    } else if !then_term && else_term {
        fb.restore_flow_state(&then_snap);
        fb.in_php_cli_branch = then_cli;
    } else {
        fb.join_flow_states(&then_snap, &else_snap);
        fb.in_php_cli_branch = prev_php_cli || (then_cli && else_cli);
    }

    fb.switch_to(merge_blk);
}

/// Extracts `(bound_var_names, rhs_var)` from a Rust `let_tail` (`let Ok(x) = expr`).
pub(super) fn lower_rust_let_tail(
    fb: &mut FnBuilder<'_>,
    lt: NodeRef<'_, '_>,
    depth: u32,
) -> Option<(Vec<String>, u16)> {
    let kids: Vec<_> = lt
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    let eq_pos = kids.iter().position(|k| node_text(*k).trim() == "=")?;
    let pat_node = kids.get(eq_pos.checked_sub(1)?)?;
    let expr_node = kids.get(eq_pos + 1)?;
    let rhs_var = lower_expr(fb, *expr_node, depth + 1);
    let names = extract_rust_pattern_idents(*pat_node);
    Some((names, rhs_var))
}

/// Collects all bound variable identifiers from a Rust pattern (e.g. `(a, b)`, `Ok(v)`, `Some((x, y))`),
/// skipping enum variant / constructor path heads such as `Ok`, `Err`, `Some`, `None`.
pub(super) fn extract_rust_pattern_idents(pat: NodeRef<'_, '_>) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack = vec![pat];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if ck == "tuple_struct_pattern" {
            // Recurse into all children EXCEPT the leading variant `path` (handles nested
            // `Some(Ok(mut _field))`, `Ok(Some(_field))`, `Ok((_conn, mut _ldap))`, etc.).
            let mut skipped_path = false;
            let mut kids = Vec::new();
            for ch in cur.children() {
                if !skipped_path && ch.kind() == "path" {
                    skipped_path = true;
                    continue;
                }
                kids.push(ch);
            }
            for ch in kids.into_iter().rev() {
                stack.push(ch);
            }
            continue;
        }
        if is_ident_kind(ck) {
            let t = node_text(cur).trim();
            if !t.is_empty()
                && t != "_"
                && !matches!(t, "Ok" | "Err" | "Some" | "None" | "mut" | "ref")
                && !out.iter().any(|s| s == t)
            {
                out.push(t.to_string());
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    out
}

fn lower_else_chain(fb: &mut FnBuilder<'_>, else_nodes: &[NodeRef<'_, '_>], depth: u32) {
    if else_nodes.is_empty() {
        return;
    }
    let mut flat = Vec::new();
    for &n in else_nodes {
        if n.kind() == "elif_clauses" {
            let mut stack = vec![n];
            while let Some(cur) = stack.pop() {
                if cur.kind() == "elif_clauses" {
                    push_children_rev(&mut stack, cur);
                } else {
                    flat.push(cur);
                }
            }
        } else {
            flat.push(n);
        }
    }

    let mut idx = 0;
    while idx < flat.len() {
        let cur = flat[idx];
        if cur.kind() == "elif_clause" {
            // Lower `elif cond: body` as nested if with remaining clauses as else!
            let span = node_span(cur);
            let mut cond_node = None;
            let mut body_node = None;
            for ch in cur.children() {
                let t = node_text(ch).trim();
                if matches!(t, "elif" | ":") {
                    continue;
                }
                if cond_node.is_none() {
                    cond_node = Some(ch);
                } else if body_node.is_none() {
                    body_node = Some(ch);
                }
            }
            let cond_var = match cond_node {
                Some(c) => lower_expr(fb, c, depth + 1),
                None => fb.emit_unknown_clean(span),
            };
            let guards = cond_node
                .map(|c| extract_guard_sanitizers(fb, c))
                .unwrap_or_default();
            let cblk = fb.cur_block;
            fb.emit(
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: cond_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            let tblk = fb.new_block();
            let fblk = fb.new_block();
            let mblk = fb.new_block();
            fb.set_branch_edges(cblk, tblk, fblk);

            fb.switch_to(tblk);
            for g in &guards {
                if g.on_true {
                    emit_guard_spec(fb, g, span);
                }
            }
            if let Some(b) = body_node {
                lower_stmt(fb, b, depth + 1);
            }
            let ttail = fb.cur_block;
            fb.connect_fallthrough(ttail, mblk);

            fb.switch_to(fblk);
            for g in &guards {
                if !g.on_true {
                    emit_guard_spec(fb, g, span);
                }
            }
            lower_else_chain(fb, &flat[idx + 1..], depth + 1);
            let ftail = fb.cur_block;
            fb.connect_fallthrough(ftail, mblk);

            fb.switch_to(mblk);
            return;
        }
        // Only unwrap explicit `else_clause`/`else_body` wrappers; otherwise pass `cur` intact to
        // `lower_stmt` so nested `open_if_statement` / `if_statement` / bare statements keep CFG shape.
        if matches!(cur.kind(), "else_clause" | "else_body") {
            for ch in cur.children() {
                let t = node_text(ch).trim();
                if matches!(t, "else" | ":" | "fi") {
                    continue;
                }
                lower_stmt(fb, ch, depth + 1);
            }
        } else if !matches!(node_text(cur).trim(), "else" | ":" | "fi" | "") {
            lower_stmt(fb, cur, depth + 1);
        }
        idx += 1;
    }
}

/// Collects all case pattern nodes inside a Java/C#/C/JS `switch_label` (supporting both
/// multiple `switch_label` siblings and comma-separated `switch_case_items`).
fn collect_switch_label_patterns<'t, 'g>(
    label: NodeRef<'t, 'g>,
    out_pats: &mut Vec<NodeRef<'t, 'g>>,
    is_default: &mut bool,
) {
    let lt = node_text(label).trim();
    if lt == "default" || lt.starts_with("default:") || lt.starts_with("default ") {
        *is_default = true;
    }
    let mut found_item = false;
    let mut stack = vec![label];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if ck == "switch_case_item" {
            let ct = node_text(cur).trim();
            if ct == "default" {
                *is_default = true;
            } else if !ct.is_empty() {
                out_pats.push(cur);
            }
            found_item = true;
            continue;
        }
        if matches!(ck, "case_const_expr" | "case_const_atom") {
            out_pats.push(cur);
            found_item = true;
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    if !found_item && !*is_default {
        // Fallback: non-keyword child of `switch_label`
        for ch in label.children() {
            let t = node_text(ch).trim();
            if !matches!(t, "case" | "when" | ":" | "->" | "=>" | "" | ",") {
                out_pats.push(ch);
            }
        }
    }
}

fn lower_switch(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let span = node_span(node);
    // Find scrutinee expression, switch body container, and case clauses/groups/arms in source order.
    let mut scrut_node = None;
    let mut switch_body_node = None;
    let mut cases = Vec::new();

    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if cur.byte_range() != node.byte_range() && is_switch_node(cur) {
            continue;
        }
        if matches!(
            ck,
            "switch_clause"
                | "switch_group"
                | "switch_section"
                | "switch_case"
                | "case_clause"
                | "default_clause"
                | "match_arm"
                | "block_match_arm"
                | "expr_case_clause"
        ) {
            cases.push(cur);
            continue;
        }
        if cur.byte_range() == node.byte_range() {
            let mut to_push = Vec::new();
            for ch in cur.children() {
                let t = node_text(ch).trim();
                if matches!(t, "switch" | "match" | "(" | ")" | "{" | "}") {
                    continue;
                }
                if scrut_node.is_none()
                    && !ch.kind().contains("block")
                    && !ch.kind().contains("body")
                    && !ch.kind().contains("clauses")
                    && !ch.kind().contains("arms")
                {
                    scrut_node = Some(ch);
                } else {
                    if switch_body_node.is_none() {
                        switch_body_node = Some(ch);
                    }
                    to_push.push(ch);
                }
            }
            // Reverse before pushing onto LIFO stack so switch cases are visited in source order.
            to_push.reverse();
            stack.extend(to_push);
            continue;
        }
        push_children_rev(&mut stack, cur);
    }

    let scrut_var = match scrut_node {
        Some(s) => lower_expr(fb, s, depth + 1),
        None => fb.emit_unknown_clean(span),
    };

    struct ParsedSwitchCase<'t, 'g> {
        cspan: (u32, u32),
        is_default: bool,
        is_arrow: bool,
        pat_nodes: Vec<NodeRef<'t, 'g>>,
        body_nodes: Vec<NodeRef<'t, 'g>>,
        body_blk: u32,
        const_charset: Option<MapleCharSet128>,
    }

    fn push_flattened_pat<'t, 'g>(
        node: NodeRef<'t, 'g>,
        out: &mut Vec<NodeRef<'t, 'g>>,
        is_def: &mut bool,
    ) {
        let mut pstack = vec![node];
        while let Some(cur) = pstack.pop() {
            let ck = cur.kind();
            let t = node_text(cur).trim();
            if t.is_empty() || matches!(t, "," | "|") {
                continue;
            }
            if t == "_" {
                *is_def = true;
                continue;
            }
            if matches!(ck, "expression_list" | "patterns" | "match_arm_head")
                || (cur
                    .children()
                    .any(|c| matches!(node_text(c).trim(), "," | "|"))
                    && !is_quoted_string_literal_text(t))
            {
                push_children_rev(&mut pstack, cur);
                continue;
            }
            out.push(cur);
        }
    }

    let mut parsed_cases: Vec<ParsedSwitchCase<'_, '_>> = Vec::with_capacity(cases.len());
    let mut default_idx: Option<usize> = None;

    if cases.is_empty()
        && is_c_or_cpp(fb.language)
        && let Some(mut bnode) = switch_body_node
    {
        // Ironoak's C grammar parses `switch (x) { case 1: stmt1; stmt2; break; default: ... }`
        // as flat `block_items` inside `compound_statement`, where each `case_statement` wraps
        // only the first statement after `:` and subsequent statements (`break;`, etc.) are
        // direct siblings in `compound_statement` wrapped in statement wrapper nonterminals.
        fn unwrap_c_stmt_wrapper<'t, 'g>(mut n: NodeRef<'t, 'g>) -> NodeRef<'t, 'g> {
            for _ in 0..16 {
                if !matches!(
                    n.kind(),
                    "statement"
                        | "matched_statement"
                        | "unmatched_statement"
                        | "unconditional_matched_statement"
                        | "unconditional_unmatched_statement"
                        | "non_if_statement"
                        | "unlabeled_statement"
                        | "terminal_label"
                ) {
                    break;
                }
                let mut non_empty = n.children().filter(|c| !node_text(*c).trim().is_empty());
                if let Some(first) = non_empty.next()
                    && non_empty.next().is_none()
                {
                    n = first;
                } else {
                    break;
                }
            }
            n
        }

        bnode = unwrap_c_stmt_wrapper(bnode);
        let mut items: Vec<NodeRef<'_, '_>> = Vec::new();
        let mut bstack = vec![bnode];
        while let Some(cur) = bstack.pop() {
            let ck = cur.kind();
            let ct = node_text(cur).trim();
            if matches!(ct, "" | "{" | "}") {
                continue;
            }
            if (cur.byte_range() == bnode.byte_range()
                && matches!(
                    ck,
                    "compound_statement"
                        | "conditional_compound"
                        | "conditional_if_compound"
                        | "conditional_plain_compound"
                ))
                || matches!(
                    ck,
                    "conditional_compound"
                        | "conditional_if_compound"
                        | "conditional_plain_compound"
                        | "block_items"
                        | "statement_sequence"
                        | "terminal_labels"
                )
            {
                push_children_rev(&mut bstack, cur);
                continue;
            }
            items.push(unwrap_c_stmt_wrapper(cur));
        }

        let mut pre_case_decls: Vec<NodeRef<'_, '_>> = Vec::new();
        for item in items {
            if matches!(
                item.kind(),
                "case_statement" | "unmatched_case_statement" | "terminal_case_label"
            ) {
                let cspan = node_span(item);
                let mut pat_nodes = Vec::new();
                let mut is_default = false;
                let mut first_body = None;
                let mut cur_case = item;
                loop {
                    let mut saw_colon = false;
                    let mut next_stmt = None;
                    for ch in cur_case.children() {
                        let t = node_text(ch).trim();
                        if t.is_empty() || t == "case" {
                            continue;
                        }
                        if t == "default" {
                            is_default = true;
                            continue;
                        }
                        if t == ":" {
                            saw_colon = true;
                            continue;
                        }
                        if !saw_colon {
                            pat_nodes.push(ch);
                        } else if next_stmt.is_none() {
                            next_stmt = Some(ch);
                        }
                    }
                    if let Some(ns) = next_stmt {
                        let unwrapped_ns = unwrap_c_stmt_wrapper(ns);
                        if matches!(
                            unwrapped_ns.kind(),
                            "case_statement" | "unmatched_case_statement"
                        ) {
                            cur_case = unwrapped_ns;
                            continue;
                        }
                        first_body = Some(unwrapped_ns);
                    }
                    break;
                }
                if is_default && default_idx.is_none() {
                    default_idx = Some(parsed_cases.len());
                }
                let body_blk = fb.new_block();
                parsed_cases.push(ParsedSwitchCase {
                    cspan,
                    is_default,
                    is_arrow: false,
                    pat_nodes,
                    body_nodes: first_body.into_iter().collect(),
                    body_blk,
                    const_charset: None,
                });
            } else if let Some(last_arm) = parsed_cases.last_mut() {
                last_arm.body_nodes.push(item);
            } else {
                pre_case_decls.push(item);
            }
        }
        for d in pre_case_decls {
            lower_stmt(fb, d, depth + 1);
        }
    } else {
        for (idx, case_node) in cases.into_iter().enumerate() {
            let cspan = node_span(case_node);
            let ct = node_text(case_node).trim();
            let mut is_default = ct.starts_with("default")
                || ct.starts_with("_ =>")
                || ct.starts_with("_=>")
                || ct.starts_with("case _:")
                || ct.starts_with("case _ ");
            let mut is_arrow = false;
            let mut pat_nodes = Vec::new();
            let mut body_nodes = Vec::new();
            let mut saw_sep = false;

            for ch in case_node.children() {
                let ck = ch.kind();
                let t = node_text(ch).trim();
                if t.is_empty() {
                    continue;
                }
                if ck == "switch_label" {
                    collect_switch_label_patterns(ch, &mut pat_nodes, &mut is_default);
                    saw_sep = t.ends_with(':');
                    continue;
                }
                if matches!(t, "case" | "when" | "default") {
                    if t == "default" {
                        is_default = true;
                    }
                    saw_sep = false;
                    continue;
                }
                if matches!(t, ":" | "=>" | "->") {
                    if matches!(t, "=>" | "->") {
                        is_arrow = true;
                    }
                    saw_sep = true;
                    continue;
                }
                if !saw_sep {
                    push_flattened_pat(ch, &mut pat_nodes, &mut is_default);
                } else {
                    body_nodes.push(ch);
                }
            }

            if is_default && default_idx.is_none() {
                default_idx = Some(idx);
            }
            let body_blk = fb.new_block();
            parsed_cases.push(ParsedSwitchCase {
                cspan,
                is_default,
                is_arrow,
                pat_nodes,
                body_nodes,
                body_blk,
                const_charset: None,
            });
        }
    }

    if parsed_cases.is_empty() {
        return;
    }

    let merge_blk = fb.new_block();
    fb.break_targets.push(merge_blk);
    fb.break_exit_snaps.push(Vec::new());
    let pre_snap = fb.snapshot_flow_state();
    let scrut_const_str = fb.var_const_str.get(&scrut_var).cloned();
    let scrut_const_int = fb.var_const_int.get(&scrut_var).copied();

    // 1. Emit dispatch chain for all case labels (OR'ing multiple labels to the same `body_blk`)
    //    and compute the exact `MapleCharSet128` union whenever all labels of a case are constant
    //    string or char literals (e.g. Go `case "fast", "full":`, Java `case "A": case "B":`).
    let mut matched_case_idx: Option<usize> = None;
    for (idx, pc) in parsed_cases.iter_mut().enumerate() {
        let mut all_const_str = !pc.is_default && !pc.pat_nodes.is_empty();
        let mut union_cs = MapleCharSet128::EMPTY;
        for &pat_node in &pc.pat_nodes {
            let pat_var = lower_expr(fb, pat_node, depth + 1);
            if all_const_str {
                if let Some(ps) = fb.var_const_str.get(&pat_var) {
                    union_cs = union_cs.union(MapleCharSet128::from_bytes(ps.as_bytes()));
                } else {
                    let pt = node_text(pat_node).trim();
                    if is_quoted_string_literal_text(pt) {
                        let unq = unquote_string(pt);
                        union_cs = union_cs.union(MapleCharSet128::from_bytes(unq.as_bytes()));
                    } else {
                        all_const_str = false;
                    }
                }
            }
            let case_matches = match (&scrut_const_str, scrut_const_int) {
                (Some(ss), _) => fb.var_const_str.get(&pat_var).is_some_and(|ps| ps == ss),
                (_, Some(si)) => fb.var_const_int.get(&pat_var).is_some_and(|&pi| pi == si),
                _ => false,
            };
            if case_matches && matched_case_idx.is_none() {
                matched_case_idx = Some(idx);
            }
            let cmp_var = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CONST_BINOP,
                    aux: BIN_EQ,
                    dst: cmp_var,
                    src1: scrut_var,
                    src2: pat_var,
                    imm: 0,
                },
                pc.cspan,
            );
            let test_blk = fb.cur_block;
            fb.emit(
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: cmp_var,
                    src2: 0,
                    imm: 0,
                },
                pc.cspan,
            );
            let next_test_blk = fb.new_block();
            fb.set_branch_edges(test_blk, pc.body_blk, next_test_blk);
            fb.switch_to(next_test_blk);
        }
        if all_const_str {
            pc.const_charset = Some(union_cs);
        }
    }
    let dispatch_tail = fb.cur_block;
    if let Some(def_i) = default_idx {
        fb.connect_fallthrough(dispatch_tail, parsed_cases[def_i].body_blk);
        if matched_case_idx.is_none() && (scrut_const_str.is_some() || scrut_const_int.is_some()) {
            matched_case_idx = Some(def_i);
        }
    } else {
        fb.connect_fallthrough(dispatch_tail, merge_blk);
    }

    // 2. Lower every case body in source order, wiring non-terminated colon cases to fall through
    //    into the next case's `body_blk` (e.g. Java/C/JS `case 'C': case 'D': bar = param; break;`)!
    let lang_allows_fallthrough = !matches!(fb.language, "go" | "rust" | "python");
    let mut matched_snap: Option<Box<FlowSnapshot>> = None;
    let mut matched_break_range: Option<(usize, usize)> = None;
    let mut in_matched_fallthrough = false;
    let mut prev_fallthrough_snap: Option<Box<FlowSnapshot>> = None;
    let mut exiting_uninit: Vec<HashSet<u16>> = Vec::new();
    // Tracks the accumulated `MapleCharSet128` from falling-through predecessor cases:
    // `None` = no fallthrough predecessor; `Some(Some(cs))` = all falling-through preds were constant;
    // `Some(None)` = at least one falling-through pred was non-constant or default.
    let mut prev_fallthrough_cs: Option<Option<MapleCharSet128>> = None;

    for idx in 0..parsed_cases.len() {
        let is_matched_entry = matched_case_idx == Some(idx);
        if is_matched_entry {
            fb.restore_flow_state(&pre_snap);
            in_matched_fallthrough = true;
            let start = fb.break_exit_snaps.last().map_or(0, Vec::len);
            matched_break_range = Some((start, start));
        } else if in_matched_fallthrough {
            // Keep exact flow state flowing from the matched fallthrough predecessor
        } else if let Some(ref prev_s) = prev_fallthrough_snap {
            fb.join_flow_states(&pre_snap, prev_s);
        } else {
            fb.restore_flow_state(&pre_snap);
        }

        fb.switch_to(parsed_cases[idx].body_blk);
        let eff_cs: Option<MapleCharSet128> =
            match (prev_fallthrough_cs, parsed_cases[idx].const_charset) {
                (None, cur) => cur,
                (Some(Some(pcs)), Some(ccs)) => Some(pcs.union(ccs)),
                (Some(_), _) => None,
            };
        if let Some(cs) = eff_cs {
            let clear_mask = charset::hazards_cleared_by_charset(cs);
            emit_guard_spec(
                fb,
                &GuardSpec {
                    var_id: scrut_var,
                    parent_var: fb.root_parent_var(scrut_var),
                    clear_mask,
                    charset_mask: Some(cs),
                    clear_typestate: 0,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: true,
                },
                parsed_cases[idx].cspan,
            );
        }
        let body_nodes = parsed_cases[idx].body_nodes.clone();
        for b in body_nodes {
            if fb.is_cur_terminated() {
                break;
            }
            lower_stmt(fb, b, depth + 1);
        }

        let btail = fb.cur_block;
        let terminated = fb.is_cur_terminated();
        let allows_ft = lang_allows_fallthrough && !parsed_cases[idx].is_arrow;

        if !terminated && allows_ft && idx + 1 < parsed_cases.len() {
            // Fallthrough to the next case's body_blk!
            fb.connect_fallthrough(btail, parsed_cases[idx + 1].body_blk);
            prev_fallthrough_snap = Some(fb.snapshot_flow_state());
            prev_fallthrough_cs = Some(eff_cs);
        } else {
            if !terminated {
                exiting_uninit.push(fb.c_uninit_vars.clone());
            }
            if in_matched_fallthrough {
                matched_snap = Some(fb.snapshot_flow_state());
                if let Some((start, _)) = matched_break_range {
                    let end = fb.break_exit_snaps.last().map_or(start, Vec::len);
                    matched_break_range = Some((start, end));
                }
                in_matched_fallthrough = false;
            }
            fb.connect_fallthrough(btail, merge_blk);
            prev_fallthrough_snap = None;
            prev_fallthrough_cs = None;
        }
        let _ = parsed_cases[idx].is_default;
    }

    fb.break_targets.pop();
    let break_snaps = fb.break_exit_snaps.pop().unwrap_or_default();
    exiting_uninit.extend(break_snaps.iter().map(|s| s.c_uninit_vars.clone()));
    let has_default = default_idx.is_some();

    if let Some(ms) = matched_snap {
        fb.restore_flow_state(&ms);
        if let Some((start, end)) = matched_break_range {
            for bsnap in &break_snaps[start.min(break_snaps.len())..end.min(break_snaps.len())] {
                let cur = fb.snapshot_flow_state();
                fb.join_flow_states(&cur, bsnap);
            }
        }
    } else {
        // Conservative: keep only constants unchanged across switch & all `break` exits
        let cur_snap = fb.snapshot_flow_state();
        fb.join_flow_states(&pre_snap, &cur_snap);
        for bsnap in &break_snaps {
            let cur = fb.snapshot_flow_state();
            fb.join_flow_states(&cur, bsnap);
        }
        if has_default && !exiting_uninit.is_empty() {
            let mut union_uninit = HashSet::new();
            for u in &exiting_uninit {
                union_uninit.extend(u.iter().copied());
            }
            fb.c_uninit_vars = union_uninit;
        } else {
            fb.c_uninit_vars = pre_snap.c_uninit_vars.clone();
        }
    }
    fb.switch_to(merge_blk);
}

fn lower_try_stmt(fb: &mut FnBuilder<'_>, mut node: NodeRef<'_, '_>, depth: u32) {
    // Unwrap single-child wrappers (e.g. C# `embedded_statement` -> `try_statement`) so
    // `try_nodes` contains the try body block rather than the outer `try_statement`!
    for _ in 0..8 {
        let kids: Vec<_> = node
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if kids.len() == 1 {
            node = kids[0];
        } else {
            break;
        }
    }
    let span = node_span(node);
    let mut try_nodes = Vec::new();
    let mut catch_nodes = Vec::new();
    let mut else_nodes = Vec::new();
    let mut finally_nodes = Vec::new();

    let mut saw_finally = false;
    for ch in node.children() {
        let ck = ch.kind();
        let ct = node_text(ch).trim();
        if matches!(ct, "" | "try" | ":") {
            continue;
        }
        if ct == "finally" {
            saw_finally = true;
            continue;
        }
        if saw_finally || ck.contains("finally") || ct.starts_with("finally") {
            finally_nodes.push(ch);
        } else if ck.contains("catch")
            || ck.contains("except")
            || ct.starts_with("catch")
            || ct.starts_with("except")
        {
            catch_nodes.push(ch);
        } else if ck.contains("else") || ct.starts_with("else") {
            else_nodes.push(ch);
        } else {
            try_nodes.push(ch);
        }
    }

    let pre_blk = fb.cur_block;
    let try_blk = fb.new_block();
    let merge_blk = fb.new_block();

    // Branch from entry to try block (and first catch block if present, modeling possible throw).
    if catch_nodes.is_empty() {
        fb.connect_fallthrough(pre_blk, try_blk);
    } else {
        let first_catch_blk = fb.new_block();
        fb.set_branch_edges(pre_blk, try_blk, first_catch_blk);

        // Collect exception-dominating validator guards called inside `try` (e.g. `int(x)`,
        // `UUID(x)`).
        let mut try_validator_guards = Vec::new();
        for &tn in &try_nodes {
            extract_try_validator_guards(fb, tn, &mut try_validator_guards);
        }

        // Lower try body; emit exception-dominating validator guards ONLY on the normal `try`
        // exit edge BEFORE connecting to `merge_blk`! Snapshot/restore/join flow state cleanly
        // across `try` and every `catch` handler so path-sensitive proofs (such as
        // `var_parse_proof` where `parsed` starts in `var_null_init`, is assigned a strict parse
        // inside `try`, and stays `null` on every non-terminated `catch`) survive IFF sound!
        let pre_try_snap = fb.snapshot_flow_state();
        fb.switch_to(try_blk);
        for tn in try_nodes {
            if !fb.is_cur_terminated() {
                lower_stmt(fb, tn, depth + 1);
            }
        }
        if !fb.is_cur_terminated() {
            for g in &try_validator_guards {
                emit_guard_spec(fb, g, span);
            }
        }
        let try_tail = fb.cur_block;
        if !else_nodes.is_empty() && !fb.is_cur_terminated() {
            for en in else_nodes {
                if !fb.is_cur_terminated() {
                    lower_stmt(fb, en, depth + 1);
                }
            }
            let else_tail = fb.cur_block;
            fb.connect_fallthrough(else_tail, merge_blk);
        } else {
            fb.connect_fallthrough(try_tail, merge_blk);
        }
        #[allow(clippy::vec_box)]
        let mut live_merge_snaps: Vec<Box<FlowSnapshot>> = Vec::new();
        if !fb.is_cur_terminated() {
            live_merge_snaps.push(fb.snapshot_flow_state());
        }

        // Lower every catch/except handler in its own reachable non-terminated block!
        for (idx, cn) in catch_nodes.into_iter().enumerate() {
            let cblk = if idx == 0 {
                first_catch_blk
            } else {
                let nb = fb.new_block();
                if fb.blocks[try_blk as usize].succ_false == MAPLE_NO_BLOCK {
                    fb.blocks[try_blk as usize].succ_false = nb;
                }
                nb
            };
            fb.restore_flow_state(&pre_try_snap);
            fb.switch_to(cblk);
            lower_stmt(fb, cn, depth + 1);
            if !fb.is_cur_terminated() {
                live_merge_snaps.push(fb.snapshot_flow_state());
            }
            let ctail = fb.cur_block;
            fb.connect_fallthrough(ctail, merge_blk);
        }

        if let Some(first_snap) = live_merge_snaps.first() {
            fb.restore_flow_state(first_snap);
            for extra_snap in &live_merge_snaps[1..] {
                let cur_snap = fb.snapshot_flow_state();
                fb.join_flow_states(&cur_snap, extra_snap);
            }
        } else {
            fb.restore_flow_state(&pre_try_snap);
        }

        fb.switch_to(merge_blk);
        for fn_node in finally_nodes {
            if !fb.is_cur_terminated() {
                lower_stmt(fb, fn_node, depth + 1);
            }
        }
        return;
    }

    // No catch clauses (e.g. `try { return x; } finally { sink(x); }`)
    fb.switch_to(try_blk);
    for tn in try_nodes {
        if !fb.is_cur_terminated() {
            lower_stmt(fb, tn, depth + 1);
        }
    }
    let try_tail = fb.cur_block;
    fb.connect_fallthrough(try_tail, merge_blk);
    if !finally_nodes.is_empty() && fb.blocks[pre_blk as usize].succ_false == MAPLE_NO_BLOCK {
        // Ensure finally block is always reachable from pre_blk even if try terminated in return.
        fb.blocks[pre_blk as usize].succ_false = merge_blk;
    }

    fb.switch_to(merge_blk);
    for fn_node in finally_nodes {
        if !fb.is_cur_terminated() {
            lower_stmt(fb, fn_node, depth + 1);
        }
    }
}

/// Returns `true` iff `raw` is a null / None / nil / undefined / C# nullable-null literal.
fn is_null_literal_expr_text(raw: &str) -> bool {
    let t = raw.trim();
    if matches!(
        t,
        "null" | "None" | "nil" | "undefined" | "NULL" | "nullptr" | "default"
    ) {
        return true;
    }
    if let Some(inner) = t.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        return is_null_literal_expr_text(inner);
    }
    // C# nullable cast `(int?)null` / `default(int?)`
    if let Some(after_cast) = t.strip_prefix('(')
        && let Some((_, rest)) = after_cast.split_once(')')
        && rest.trim() == "null"
    {
        return true;
    }
    if let Some(inner) = t.strip_prefix("default(").and_then(|s| s.strip_suffix(')'))
        && inner.trim().ends_with('?')
    {
        return true;
    }
    false
}

/// If `expr` is a strict single-arg throwing parser call (`int.Parse(x)`, `Integer.valueOf(x)`,
/// `int(x)`, `float(x)`, `Double.parseDouble(x)`, `UUID.fromString(x)`, `Guid.Parse(x)`),
/// returns `(src_var, proven_charset)` where `proven_charset` accurately includes any leading/
/// trailing ASCII whitespace permitted by that language's parser spec.
fn extract_strict_throwing_parse_proof(
    fb: &mut FnBuilder<'_>,
    expr: NodeRef<'_, '_>,
) -> Option<(u16, MapleCharSet128)> {
    let unwrapped = unwrap_transparent_expr(expr);
    let parts = decompose_call(unwrapped)?;
    if parts.args.len() != 1 {
        return None;
    }
    let callee_lower = parts.callee_raw.to_ascii_lowercase();
    let cs = match callee_lower.as_str() {
        // Java strict integer parsers reject ALL whitespace per JDK spec.
        "integer.parseint" | "integer.valueof" | "long.parselong" | "long.valueof"
        | "short.parseshort" | "short.valueof" | "byte.parsebyte" | "byte.valueof"
        | "strconv.atoi" => MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-")),
        // C# `int.Parse` / `Convert.ToInt32` (NumberStyles.Integer) & Python `int()` allow ASCII whitespace.
        "int" | "int.parse" | "int32.parse" | "int64.parse" | "int16.parse" | "uint.parse"
        | "uint32.parse" | "uint64.parse" | "long.parse" | "short.parse" | "byte.parse"
        | "sbyte.parse" | "convert.toint32" | "convert.toint64" | "convert.toint16" => {
            let extra: &[u8] = if fb.language == "python" {
                b"+- \t\r\n\x0b\x0c_"
            } else {
                b"+- \t\r\n"
            };
            MapleCharSet128::digits().union(MapleCharSet128::from_bytes(extra))
        }
        "float" | "double.parse" | "float.parse" | "single.parse" | "decimal.parse"
        | "convert.todouble" | "convert.todecimal" | "double.parsedouble" | "double.valueof"
        | "float.parsefloat" | "float.valueof" => {
            let extra: &[u8] = if fb.language == "python" {
                b"+-.eEiInNfFaAtTyY \t\r\n\x0b\x0c_"
            } else {
                b"+-.eEiInNfFaAtTyY \t\r\n"
            };
            MapleCharSet128::digits().union(MapleCharSet128::from_bytes(extra))
        }
        "uuid.uuid" | "uuid" | "uuid.fromstring" | "guid.parse" => {
            MapleCharSet128::hex().with_byte(b'-')
        }
        _ => return None,
    };
    let (src_v, _, _) = resolve_guarded_target(fb, parts.args[0])?;
    Some((src_v, cs))
}

/// Scans statements inside a `try` block for throwing stdlib parse calls (`int(x)`, `float(x)`,
/// `UUID(x)`) whose validation dominates the post-`try` block whenever every `except`/`catch` terminates.
fn extract_try_validator_guards(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    out: &mut Vec<GuardSpec>,
) {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        // SOUNDNESS: NEVER descend into conditional/looping/short-circuit control flow inside `try`
        // (e.g. `try { if (strictMode) int.Parse(data); }` does NOT unconditionally execute!).
        if is_if_node(cur)
            || is_loop_node(cur)
            || is_switch_node(cur)
            || is_function_node(fb.language, cur)
            || (cur.byte_range() != node.byte_range()
                && matches!(ck, "try_statement" | "try_expression"))
            || matches!(
                ck,
                "else_clause"
                    | "else_body"
                    | "elif_clause"
                    | "match_statement"
                    | "match_expression"
                    | "bare_match_expression"
                    | "ternary_expression"
                    | "if_expression"
                    | "catch_clause"
                    | "except_clause"
                    | "arrow_function"
                    | "lambda_expression"
                    | "closure_expression"
            )
        {
            continue;
        }
        // Reject short-circuit logical expressions (`cond && int.Parse(data)`, `cond and int(data)`)
        let k3: Vec<_> = cur
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if k3.len() >= 3 && matches!(node_text(k3[1]).trim(), "&&" | "||" | "and" | "or" | "?") {
            continue;
        }

        if let Some(parts) = decompose_call(cur) {
            let callee_lower = parts.callee_raw.to_ascii_lowercase();

            // 1. Built-in throwing parsers/validators (`int.Parse(x)`, `Integer.parseInt(x)`,
            //    `int(x)`, `float(x)`, `Double.parseDouble(x)`, `UUID(x)`, `UUID.fromString(x)`):
            //    SOUNDNESS (Challenger 4.5):
            //    - Require `args.len() == 1` (rejecting `NumberStyles.Any` / radix 36!).
            //    - Raw string input to `int.Parse`/`Integer.parseInt`/`int`/`float`/`Double.parseDouble`
            //      may still contain surrounding ASCII whitespace `[ \t\r\n]` (plus `\v\f_` in Python)
            //      so CRLF Header Injection (`"1.0\r\nSet-Cookie: a=1"`) stays caught!
            let is_int_parse_call = matches!(
                callee_lower.as_str(),
                "int"
                    | "int.parse"
                    | "int32.parse"
                    | "int64.parse"
                    | "int16.parse"
                    | "uint.parse"
                    | "uint32.parse"
                    | "uint64.parse"
                    | "long.parse"
                    | "short.parse"
                    | "integer.parseint"
                    | "long.parselong"
                    | "short.parseshort"
                    | "strconv.atoi"
            );
            let is_float_parse_call = matches!(
                callee_lower.as_str(),
                "float"
                    | "double.parse"
                    | "float.parse"
                    | "single.parse"
                    | "decimal.parse"
                    | "double.parsedouble"
                    | "float.parsefloat"
            );
            let is_uuid_parse_call = matches!(
                callee_lower.as_str(),
                "uuid.uuid" | "uuid" | "uuid.fromstring" | "guid.parse"
            );
            if is_int_parse_call && parts.args.len() == 1 {
                let extra: &[u8] = if fb.language == "python" {
                    b"+- \t\r\n\x0b\x0c_"
                } else {
                    b"+- \t\r\n"
                };
                let raw_int_cs =
                    MapleCharSet128::digits().union(MapleCharSet128::from_bytes(extra));
                let clear_mask = charset::hazards_cleared_by_charset(raw_int_cs);
                if let Some((v, pvar, _)) = resolve_guarded_target(fb, parts.args[0]) {
                    out.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask,
                        charset_mask: Some(raw_int_cs),
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: true,
                    });
                }
            } else if is_float_parse_call && parts.args.len() == 1 {
                let extra: &[u8] = if fb.language == "python" {
                    b"+-.eEiInNfFaAtTyY \t\r\n\x0b\x0c_"
                } else {
                    b"+-.eEiInNfFaAtTyY \t\r\n"
                };
                let raw_float_cs =
                    MapleCharSet128::digits().union(MapleCharSet128::from_bytes(extra));
                let clear_mask = charset::hazards_cleared_by_charset(raw_float_cs);
                if let Some((v, pvar, _)) = resolve_guarded_target(fb, parts.args[0]) {
                    out.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask,
                        charset_mask: Some(raw_float_cs),
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: true,
                    });
                }
            } else if is_uuid_parse_call && parts.args.len() == 1 {
                let uuid_cs = MapleCharSet128::hex().with_byte(b'-');
                let clear_mask = charset::hazards_cleared_by_charset(uuid_cs);
                if let Some((v, pvar, _)) = resolve_guarded_target(fb, parts.args[0]) {
                    out.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask,
                        charset_mask: Some(uuid_cs),
                        clear_typestate: 0,
                        remerge_base_var: None,
                        bash_http_scheme_checked: false,
                        trailing_only_nl: false,
                        on_true: true,
                    });
                }
            }
        }
        push_children_rev(&mut stack, cur);
    }
}

fn lower_loop(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let span = node_span(node);
    let kids: Vec<_> = node
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();

    let loop_txt_start = node_text(node).trim_start();
    let is_do_while = matches!(node.kind(), "do_statement" | "do_while_statement")
        || (loop_txt_start.starts_with("do")
            && !loop_txt_start[2..].starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_'));

    // Detect for-each loops (`for target in iterable`, `for (T target : iterable)`,
    // `for (const target of iterable)`, `foreach ($arr as $item)`).
    let mut foreach_targets: Vec<String> = Vec::new();
    let mut foreach_iter: Option<NodeRef<'_, '_>> = None;
    let mut init_nodes: Vec<NodeRef<'_, '_>> = Vec::new();
    let mut cond_node: Option<NodeRef<'_, '_>> = None;
    let mut update_node: Option<NodeRef<'_, '_>> = None;
    let body_node: Option<NodeRef<'_, '_>>;

    if is_do_while {
        let while_pos = kids.iter().position(|c| {
            let t = node_text(*c).trim();
            t == "while"
                || (t.starts_with("while")
                    && !t[5..].starts_with(|ch: char| ch.is_ascii_alphanumeric() || ch == '_'))
        });
        body_node = if let Some(wp) = while_pos {
            kids[..wp]
                .iter()
                .copied()
                .find(|c| !matches!(node_text(*c).trim(), "do" | ""))
        } else {
            kids.iter()
                .copied()
                .find(|c| !matches!(node_text(*c).trim(), "do" | ";" | ""))
        };
        cond_node = if let Some(wp) = while_pos {
            if node_text(kids[wp]).trim() == "while" {
                kids[wp + 1..]
                    .iter()
                    .copied()
                    .find(|c| !matches!(node_text(*c).trim(), "(" | ")" | ";" | ""))
            } else {
                kids[wp]
                    .children()
                    .find(|c| !matches!(node_text(*c).trim(), "while" | "(" | ")" | ";" | ""))
            }
        } else {
            None
        };
    } else {
        // Locate loop body (the last block container or final child).
        let body_idx = kids
            .iter()
            .rposition(|c| is_block_container(c.kind()))
            .or_else(|| (kids.len() >= 2).then_some(kids.len() - 1));
        body_node = body_idx.map(|idx| kids[idx]);
        let header_nodes: Vec<NodeRef<'_, '_>> = match body_idx {
            Some(idx) => kids[..idx].to_vec(),
            None => kids.clone(),
        };

        // Flatten a single parenthesized header group or PHP `foreach_head`.
        // Preserve interior `:` (C++/Java range-for `for (char c : input)`), skipping `:` only
        // when it is the trailing header terminator (Python `for x in xs:`).
        let mut flat_hdr = Vec::new();
        for (h_idx, h) in header_nodes.iter().enumerate() {
            let hk = h.kind();
            let ht = node_text(*h).trim();
            if matches!(ht, "while" | "for" | "foreach" | "do" | "loop" | "(" | ")")
                || (ht == ":" && h_idx + 1 == header_nodes.len())
            {
                continue;
            }
            if matches!(
                hk,
                "foreach_head" | "for_header" | "for_init" | "for_initializer"
            ) || (ht.starts_with('(') && ht.ends_with(')') && h.children().count() > 2)
            {
                let is_cpp_for_init_with_semi =
                    fb.language == "cpp" && hk == "for_initializer" && ht.ends_with(';');
                let mut pushed_semi = false;
                for ch in h.children() {
                    let ct = node_text(ch).trim();
                    if !ct.is_empty() && !matches!(ct, "foreach" | "(" | ")") {
                        if ct == ";" {
                            pushed_semi = true;
                        }
                        flat_hdr.push(ch);
                        // In Ironoak C++ CST, `for_initializer` wraps `(declaration ... ";")` so
                        // the `;` sits inside `declaration` rather than as a sibling in `flat_hdr`.
                        // Push that trailing `;` node into `flat_hdr` so `parts` splits `[init, cond, update]` cleanly!
                        if is_cpp_for_init_with_semi
                            && !pushed_semi
                            && ch.kind() == "declaration"
                            && let Some(semi_ch) =
                                ch.children().find(|sub| node_text(*sub).trim() == ";")
                        {
                            flat_hdr.push(semi_ch);
                            pushed_semi = true;
                        }
                    }
                }
            } else {
                flat_hdr.push(*h);
            }
        }

        if let Some(sep_pos) = flat_hdr
            .iter()
            .position(|n| matches!(node_text(*n).trim(), "in" | "of" | ":" | "as"))
        {
            let sep_tok = node_text(flat_hdr[sep_pos]).trim();
            if sep_tok == "as" {
                // PHP `foreach ($iterable as $item)` or `foreach ($iterable as $k => $v)`
                if sep_pos > 0 {
                    foreach_iter = Some(flat_hdr[sep_pos - 1]);
                }
                for &tgt in &flat_hdr[sep_pos + 1..] {
                    for id in collect_identifiers_vec(tgt) {
                        if !foreach_targets.contains(&id) {
                            foreach_targets.push(id);
                        }
                    }
                }
            } else {
                // Python / Rust / JS / Java / C# `for item in/: /of iterable`
                if sep_pos > 0 {
                    let ids = collect_identifiers_vec(flat_hdr[sep_pos - 1]);
                    if fb.language == "python" || fb.language == "rust" {
                        // Support multi-target destructuring `for k, v in request.form.items():`
                        for id in &ids {
                            if id != "_" && !foreach_targets.contains(id) {
                                foreach_targets.push(id.clone());
                            }
                        }
                    } else if let Some(tgt) = ids.last().cloned() {
                        if ids.len() >= 2 {
                            fb.record_var_type(&tgt, &ids[ids.len() - 2]);
                        } else if sep_pos >= 2 {
                            fb.record_var_type(&tgt, node_text(flat_hdr[sep_pos - 2]));
                        }
                        foreach_targets.push(tgt);
                    }
                }
                if let Some(&it) = flat_hdr.get(sep_pos + 1) {
                    foreach_iter = Some(it);
                }
            }
        } else if flat_hdr.iter().any(|n| node_text(*n).trim() == ";") {
            // C-style 3-part `for (init; cond; update)`
            let mut parts: Vec<Vec<NodeRef<'_, '_>>> = vec![Vec::new()];
            for n in flat_hdr {
                if node_text(n).trim() == ";" {
                    parts.push(Vec::new());
                } else {
                    parts.last_mut().unwrap().push(n);
                }
            }
            init_nodes = parts.first().cloned().unwrap_or_default();
            cond_node = parts.get(1).and_then(|p| p.first().copied());
            update_node = parts.get(2).and_then(|p| p.first().copied());
        } else {
            // `while (cond)` or single-condition `for cond`
            cond_node = flat_hdr.first().copied();
        }
    }

    // Lower `init` statement or `iterable` expression BEFORE entering loop header.
    if init_nodes.len() == 1 {
        lower_stmt(fb, init_nodes[0], depth + 1);
    } else if init_nodes.len() >= 2 {
        // Flattened C `for (int i = 0; ...)` -> `[type_spec, declarator_name, optional_initializer]`
        // or `[type_spec, declarator, "=", expr]`.
        if let Some(opt_init) = init_nodes
            .iter()
            .copied()
            .find(|n| n.kind() == "optional_initializer" || node_text(*n).trim().starts_with('='))
        {
            let rhs = child_of_kind(opt_init, "initializer_value")
                .or_else(|| {
                    opt_init.children().find(|c| {
                        let t = node_text(*c).trim();
                        !t.is_empty() && t != "="
                    })
                })
                .unwrap_or(opt_init);
            if let Some(decl_id) = init_nodes
                .iter()
                .rev()
                .skip(1)
                .find_map(|n| find_first(*n, is_ident_node))
            {
                lower_assign_pair(fb, decl_id, "=", rhs, span, depth + 1);
            }
        } else if let Some(eq_pos) = init_nodes.iter().position(|n| node_text(*n).trim() == "=")
            && eq_pos > 0
            && let Some(&rhs) = init_nodes.get(eq_pos + 1)
            && let Some(decl_id) = find_first(init_nodes[eq_pos - 1], is_ident_node)
        {
            lower_assign_pair(fb, decl_id, "=", rhs, span, depth + 1);
        } else {
            for &init_n in &init_nodes {
                lower_stmt(fb, init_n, depth + 1);
            }
        }
    }
    let iter_var = foreach_iter.map(|it| lower_expr(fb, it, depth + 1));

    // Universal Character-Escaping Loop Theorem:
    // `for (char c : src) { if (c == '&') out += "&amp;"; else if (c == '<') out += "&lt;"; ... else out.push_back(c); }`
    // When `out` is a freshly clean/empty string and every branch either replaces a single byte
    // `c == lit_i` with a constant literal `repl_i` or appends `c` unchanged in the final `else`,
    // then `out`'s exact output alphabet is `(AllASCII \ EscapedChars) ∪ Chars(repl_1..k)`!
    if foreach_targets.len() == 1
        && let (Some(src_v), Some(b_node)) = (iter_var, body_node)
        && try_lower_char_escape_loop(fb, &foreach_targets[0], src_v, b_node, span)
    {
        return;
    }

    let c_for_max =
        extract_c_for_loop_max_bound(fb, init_nodes.last().copied(), cond_node, update_node);
    let c_for_desc = extract_c_for_loop_desc_min_bound(fb, cond_node, update_node);

    // C/C++ CWE-835 Infinite Loop check (`rule_id = 32`):
    // - `while (1)` / `while (true)` / `for (;;)` with NO `break`/`return`/`goto`/`exit`/`abort`/`throw`
    // - `while (x >= 0)` / `for (...; x >= 0; ...)` where `x` is an `unsigned` variable and no break/exit
    if is_c_or_cpp(fb.language)
        && foreach_iter.is_none()
        && let Some(b_node) = body_node
    {
        let body_txt = node_text(b_node);
        let has_exit = body_txt.contains("break")
            || body_txt.contains("return")
            || body_txt.contains("goto")
            || body_txt.contains("exit(")
            || body_txt.contains("_exit(")
            || body_txt.contains("abort(")
            || body_txt.contains("longjmp(")
            || body_txt.contains("throw");
        if !has_exit {
            let loop_txt = node_text(node).trim_start();
            let is_do_while = loop_txt.starts_with("do")
                && !loop_txt[2..].starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_');
            let is_uncond_true = if let Some(cn) = cond_node {
                let ct = node_text(cn).trim().trim_matches(['(', ')']).trim();
                ct == "true" || eval_c_const_int_expr(fb, ct).is_some_and(|v| v != 0)
            } else {
                !is_do_while && loop_txt.starts_with("for")
            };
            let is_unsigned_ge_zero = cond_node.is_some_and(|cn| {
                let unwrapped = unwrap_transparent_expr(cn);
                let ck: Vec<_> = unwrapped
                    .children()
                    .filter(|c| !node_text(*c).trim().is_empty())
                    .collect();
                if ck.len() == 3 {
                    let op = node_text(ck[1]).trim();
                    let lt = node_text(ck[0]).trim();
                    let rt = node_text(ck[2]).trim();
                    if op == ">=" && rt == "0" && is_simple_ident(lt) {
                        let norm = normalize_var_name(fb.language, lt);
                        return fb
                            .var_ids
                            .get(&norm)
                            .is_some_and(|v| fb.c_unsigned_vars.contains(v));
                    }
                    if op == "<=" && lt == "0" && is_simple_ident(rt) {
                        let norm = normalize_var_name(fb.language, rt);
                        return fb
                            .var_ids
                            .get(&norm)
                            .is_some_and(|v| fb.c_unsigned_vars.contains(v));
                    }
                }
                false
            });
            if is_uncond_true {
                fb.push_direct(
                    32,
                    span,
                    "Infinite loop with constant true condition and no reachable exit (`break`/`return`/`goto`).".to_string(),
                    node_text(node),
                );
            } else if is_unsigned_ge_zero {
                fb.push_direct(
                    32,
                    span,
                    "Infinite loop: unsigned variable compared with `>= 0` is always true."
                        .to_string(),
                    node_text(node),
                );
            }
        }
    }

    let pre_snap = fb.snapshot_flow_state();
    let entry_tail = fb.cur_block;
    let hdr_blk = fb.new_block();
    let body_blk = fb.new_block();
    let exit_blk = fb.new_block();

    if is_do_while {
        // `do { body } while (cond)`: execute `body` unconditionally FIRST so variables
        // initialized inside `body` are initialized before evaluating `cond` and after the loop!
        fb.connect_fallthrough(entry_tail, body_blk);
        fb.break_targets.push(exit_blk);
        fb.break_exit_snaps.push(Vec::new());
        fb.continue_targets.push(hdr_blk);

        fb.switch_to(body_blk);
        if let Some(b) = body_node {
            lower_stmt(fb, b, depth + 1);
        }
        let body_tail = fb.cur_block;
        let body_term = fb.is_cur_terminated();
        fb.connect_fallthrough(body_tail, hdr_blk);

        fb.break_targets.pop();
        fb.continue_targets.pop();
        let break_snaps = fb.break_exit_snaps.pop().unwrap_or_default();

        fb.switch_to(hdr_blk);
        if let Some(c) = cond_node {
            let prev_cond = fb.in_condition;
            fb.in_condition = true;
            let cond_var = lower_expr(fb, c, depth + 1);
            fb.in_condition = prev_cond;
            fb.emit(
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: cond_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
        } else {
            fb.emit(
                MapleInst {
                    op: OP_NOP,
                    aux: 0,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
        }
        let hdr_tail = fb.cur_block;
        fb.set_branch_edges(hdr_tail, body_blk, exit_blk);

        let post_snap = fb.snapshot_flow_state();
        fb.join_flow_states(&pre_snap, &post_snap);
        for bsnap in &break_snaps {
            let cur = fb.snapshot_flow_state();
            fb.join_flow_states(&cur, bsnap);
        }
        let mut exit_uninit = if !body_term || break_snaps.is_empty() {
            post_snap.c_uninit_vars.clone()
        } else {
            HashSet::new()
        };
        for bs in &break_snaps {
            exit_uninit.extend(bs.c_uninit_vars.iter().copied());
        }
        fb.c_uninit_vars = exit_uninit;
        fb.switch_to(exit_blk);
    } else {
        fb.connect_fallthrough(entry_tail, hdr_blk);

        fb.switch_to(hdr_blk);
        let mut while_let_bindings: Vec<(String, u16)> = Vec::new();
        let mut loop_guards: Vec<GuardSpec> = Vec::new();
        if let Some(c) = cond_node {
            let mut extract_guards = false;
            let cond_var = if fb.language == "bash"
                && find_first(c, |n| n.kind() == "simple_command").is_some()
            {
                // Lower Bash `while IFS= read -r line; do ... done` condition command(s) directly!
                let mut sc_stack = vec![c];
                while let Some(cur) = sc_stack.pop() {
                    if cur.kind() == "simple_command" {
                        lower_bash_command(fb, cur);
                        continue;
                    }
                    push_children_rev(&mut sc_stack, cur);
                }
                fb.emit_unknown_clean(span)
            } else if let Some(lt) = find_first(c, |n| n.kind() == "let_tail") {
                if let Some((bound_names, rhs_v)) = lower_rust_let_tail(fb, lt, depth + 1) {
                    for bn in bound_names {
                        while_let_bindings.push((bn, rhs_v));
                    }
                }
                fb.emit_unknown_clean(span)
            } else {
                extract_guards = true;
                let prev_cond = fb.in_condition;
                fb.in_condition = true;
                let v = lower_expr(fb, c, depth + 1);
                fb.in_condition = prev_cond;
                v
            };
            if extract_guards {
                loop_guards = extract_guard_sanitizers(fb, c);
            }
            fb.emit(
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: cond_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
        } else {
            fb.emit(
                MapleInst {
                    op: OP_NOP,
                    aux: 0,
                    dst: 0,
                    src1: 0,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
        }
        let hdr_tail = fb.cur_block;
        fb.set_branch_edges(hdr_tail, body_blk, exit_blk);

        fb.break_targets.push(exit_blk);
        fb.break_exit_snaps.push(Vec::new());
        fb.continue_targets.push(hdr_blk);
        fb.switch_to(body_blk);
        for g in &loop_guards {
            if g.on_true {
                emit_guard_spec(fb, g, span);
            }
        }
        // Propagate iterable taint into loop variables (`for item in iterable`, `while let Some(x) = e`)!
        if let Some(iv) = iter_var {
            for tgt_name in &foreach_targets {
                let tgt_var = fb.get_or_alloc_var(tgt_name);
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst: tgt_var,
                        src1: iv,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(tgt_var, iv);
            }
        }
        for (bn, rhs_v) in &while_let_bindings {
            let dst = fb.get_or_alloc_var(bn);
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: *rhs_v,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, *rhs_v);
        }
        let prev_loop_max = c_for_max
            .or_else(|| c_for_desc.and_then(|(iv, _, omax)| omax.map(|m| (iv, m))))
            .map(|(ivar, max_v)| {
                let old = fb.loop_var_max_const.insert(ivar, max_v);
                (ivar, old)
            });
        let prev_loop_min = c_for_desc.map(|(ivar, min_v, _)| {
            let old = fb.loop_var_min_const.insert(ivar, min_v);
            (ivar, old)
        });
        if let Some(b) = body_node {
            lower_stmt(fb, b, depth + 1);
        }
        if let Some((ivar, old)) = prev_loop_max {
            if let Some(prev_v) = old {
                fb.loop_var_max_const.insert(ivar, prev_v);
            } else {
                fb.loop_var_max_const.remove(&ivar);
            }
        }
        if let Some((ivar, old)) = prev_loop_min {
            if let Some(prev_v) = old {
                fb.loop_var_min_const.insert(ivar, prev_v);
            } else {
                fb.loop_var_min_const.remove(&ivar);
            }
        }
        if let Some(upd) = update_node
            && !fb.is_cur_terminated()
        {
            // In C/C++ `for (int i = 0; ...; i++)`, mutate `i` via `OP_CONST_BINOP(BIN_ADD, i, i, 1)`
            // so the CFG fixed point widens `i.val` to `CONST_TOP_VAL` instead of freezing it at `0`.
            // If incrementing/decrementing a pointer `p++`/`p--`, also set `TS_PTR_OFFSET` (CWE-761)!
            let upd_t = node_text(upd).trim();
            let mut handled_inc = false;
            if is_c_or_cpp(fb.language) {
                let compact: String = upd_t.chars().filter(|c| !c.is_whitespace()).collect();
                let inc_var = compact
                    .strip_suffix("++")
                    .or_else(|| compact.strip_prefix("++"));
                let dec_var = compact
                    .strip_suffix("--")
                    .or_else(|| compact.strip_prefix("--"));
                if let Some(vn) = inc_var.filter(|s| is_simple_ident(s)) {
                    let v = fb.get_or_alloc_var(vn);
                    if fb.heap_alloc_vars.contains(&v) || fb.c_ptr_vars.contains(&v) {
                        fb.emit(
                            MapleInst {
                                op: OP_TYPESTATE,
                                aux: TS_OP_SET,
                                dst: v,
                                src1: 0,
                                src2: 0,
                                imm: TS_PTR_OFFSET,
                            },
                            node_span(upd),
                        );
                    } else {
                        let one = fb.emit_const_int(1, node_span(upd));
                        fb.emit(
                            MapleInst {
                                op: OP_CONST_BINOP,
                                aux: BIN_ADD,
                                dst: v,
                                src1: v,
                                src2: one,
                                imm: 0,
                            },
                            node_span(upd),
                        );
                        fb.var_const_int.remove(&v);
                    }
                    handled_inc = true;
                } else if let Some(vn) = dec_var.filter(|s| is_simple_ident(s)) {
                    let v = fb.get_or_alloc_var(vn);
                    if fb.heap_alloc_vars.contains(&v) || fb.c_ptr_vars.contains(&v) {
                        fb.emit(
                            MapleInst {
                                op: OP_TYPESTATE,
                                aux: TS_OP_SET,
                                dst: v,
                                src1: 0,
                                src2: 0,
                                imm: TS_PTR_OFFSET,
                            },
                            node_span(upd),
                        );
                    } else {
                        let one = fb.emit_const_int(1, node_span(upd));
                        fb.emit(
                            MapleInst {
                                op: OP_CONST_BINOP,
                                aux: BIN_SUB,
                                dst: v,
                                src1: v,
                                src2: one,
                                imm: 0,
                            },
                            node_span(upd),
                        );
                        fb.var_const_int.remove(&v);
                    }
                    handled_inc = true;
                }
            }
            if !handled_inc {
                lower_stmt(fb, upd, depth + 1);
            }
        }
        let body_tail = fb.cur_block;
        // Back-edge to loop header!
        fb.connect_fallthrough(body_tail, hdr_blk);
        fb.break_targets.pop();
        let break_snaps = fb.break_exit_snaps.pop().unwrap_or_default();
        fb.continue_targets.pop();

        let post_snap = fb.snapshot_flow_state();
        fb.join_flow_states(&pre_snap, &post_snap);
        for bsnap in &break_snaps {
            let cur = fb.snapshot_flow_state();
            fb.join_flow_states(&cur, bsnap);
        }
        fb.switch_to(exit_blk);
    }

    // C/C++ char-class validation loop guard (`for (...) { if (!isalpha(s[i]) ...) return; }`):
    // emit exact `OP_CHARSET_GUARD` on `s` in the post-loop exit block!
    if is_c_or_cpp(fb.language)
        && let Some(b_node) = body_node
        && let Some((target_ident, allowed_cs)) = extract_c_char_validation_loop_ident(b_node)
    {
        let norm = normalize_var_name(fb.language, &target_ident);
        if let Some(&s_var) = fb.var_ids.get(&norm) {
            let clear_mask = charset::hazards_cleared_by_charset(allowed_cs);
            emit_guard_spec(
                fb,
                &GuardSpec {
                    var_id: s_var,
                    parent_var: fb.root_parent_var(s_var),
                    clear_mask,
                    charset_mask: Some(allowed_cs),
                    clear_typestate: 0,
                    remerge_base_var: None,
                    bash_http_scheme_checked: false,
                    trailing_only_nl: false,
                    on_true: true,
                },
                span,
            );
        }
    }
}

fn lower_php_echo(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let span = node_span(node);
    for ch in node.children() {
        let t = node_text(ch).trim();
        if matches!(t, "" | "echo" | "<?=" | ";" | "," | "?>") {
            continue;
        }
        let v = lower_expr(fb, ch, depth + 1);
        emit_sink_inst(fb, 3, HAZ_XSS, Some("html"), v, span);
    }
}

/// Lowers a C++ `condition_declaration` (`if (FILE *_fp = std::fopen(...))`) by binding the
/// declared variable to its initializer expression and returning the variable's slot ID.
fn lower_cpp_condition_decl(
    fb: &mut FnBuilder<'_>,
    decl: NodeRef<'_, '_>,
    depth: u32,
) -> Option<u16> {
    let span = node_span(decl);
    let kids: Vec<_> = decl
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    if let Some(eq_pos) = kids.iter().position(|k| node_text(*k).trim() == "=")
        && eq_pos > 0
        && let Some(&rhs) = kids.get(eq_pos + 1)
    {
        let lhs_decl = kids[eq_pos - 1];
        if let Some(id) = find_first(lhs_decl, is_ident_node) {
            lower_assign_pair(fb, id, "=", rhs, span, depth);
            return Some(fb.get_or_alloc_var(node_text(id).trim()));
        }
    }
    if let Some(init_node) = find_first(decl, |n| n.kind() == "init_declarator")
        && lower_assignment_or_decl(fb, init_node, depth)
        && let Some(id) = find_first(init_node, is_ident_node)
    {
        return Some(fb.get_or_alloc_var(node_text(id).trim()));
    }
    None
}

/// Extracts ordered tuple binding slots from a Rust tuple pattern `(a, _, mut b)` ->
/// `Some(vec![Some("a"), None, Some("b")])`. Returns `None` for non-tuple patterns.
fn extract_rust_tuple_pattern_slots(pat: NodeRef<'_, '_>) -> Option<Vec<Option<String>>> {
    let inner = find_first(pat, |n| n.kind() == "tuple_pattern")?;
    let mut elem_nodes: Vec<NodeRef<'_, '_>> = Vec::new();
    let mut stack = vec![inner];
    while let Some(cur) = stack.pop() {
        let k = cur.kind();
        let t = node_text(cur).trim();
        if matches!(t, "(" | ")" | "," | "") {
            continue;
        }
        if matches!(
            k,
            "tuple_pattern" | "tuple_pattern_tail" | "pattern_list" | "patterns"
        ) || is_list_spine(k)
        {
            push_children_rev(&mut stack, cur);
            continue;
        }
        elem_nodes.push(cur);
    }
    if elem_nodes.len() < 2 {
        return None;
    }
    let mut slots = Vec::with_capacity(elem_nodes.len());
    for elem in elem_nodes {
        let txt = node_text(elem).trim();
        if txt == "_" {
            slots.push(None);
        } else {
            let idents = extract_rust_pattern_idents(elem);
            slots.push(idents.into_iter().next());
        }
    }
    Some(slots)
}

/// Extracts ordered tuple expression element nodes from a Rust tuple literal `(expr1, expr2, ...)`.
fn extract_rust_tuple_expr_elements<'t, 'g>(rhs: NodeRef<'t, 'g>) -> Option<Vec<NodeRef<'t, 'g>>> {
    let unwrapped = unwrap_transparent_expr(rhs);
    if unwrapped.kind() != "tuple_expression" {
        return None;
    }
    let mut out: Vec<NodeRef<'t, 'g>> = Vec::new();
    let mut stack = vec![unwrapped];
    while let Some(cur) = stack.pop() {
        let k = cur.kind();
        let t = node_text(cur).trim();
        if matches!(t, "(" | ")" | "," | "") {
            continue;
        }
        if matches!(
            k,
            "tuple_expression"
                | "tuple_expression_tail"
                | "tuple_expression_elements"
                | "tuple_items"
                | "tuple_suffix"
        ) || is_list_spine(k)
        {
            push_children_rev(&mut stack, cur);
            continue;
        }
        out.push(cur);
    }
    (out.len() >= 2).then_some(out)
}

// -----------------------------------------------------------------------------
// Assignments, Declarations, and Map/Field Stores
// -----------------------------------------------------------------------------

fn lower_assignment_or_decl(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) -> bool {
    let kind = node.kind();
    let span = node_span(node);

    // Unwrap Python `simple_statement` wrapping an assignment or augmented assignment (`add`, `sub`, ...)
    if kind == "simple_statement" && is_py_assignment_wrapper(node) {
        for ch in node.children() {
            if matches!(ch.kind(), "assignment" | "annotated_assignment")
                || is_py_aug_assign_kind(ch.kind())
            {
                return lower_assignment_or_decl(fb, ch, depth + 1);
            }
        }
        return false;
    }

    if is_py_aug_assign_kind(kind) {
        let kids: Vec<_> = node.children().collect();
        if kids.len() >= 3 {
            let op_text = node_text(kids[1]).trim();
            if op_text.ends_with('=')
                && !matches!(op_text, "==" | "===" | "!=" | "!==" | "<=" | ">=")
            {
                lower_assign_pair(fb, kids[0], op_text, *kids.last().unwrap(), span, depth);
                return true;
            }
        }
    }

    match kind {
        "assignment" | "annotated_assignment" => {
            let kids: Vec<_> = node.children().collect();
            if kids.len() < 2 {
                return false;
            }
            let lhs = kids[0];
            let rhs = *kids.last().unwrap();
            let op_text = kids
                .iter()
                .skip(1)
                .take(kids.len().saturating_sub(2))
                .map(|k| node_text(*k).trim())
                .find(|s| s.ends_with('='))
                .unwrap_or("=");
            lower_assign_pair(fb, lhs, op_text, rhs, span, depth);
            true
        }
        "assignment_expression"
        | "assigned_operand"
        | "s_assign"
        | "statement_assignment"
        | "statement_assignment_expression"
        | "statement_expression"
        | "short_var_declaration"
        | "condition_short_var_declaration"
        | "assignment_statement" => {
            let kids: Vec<_> = node
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if kids.len() < 3 {
                return false;
            }
            let Some(op_pos) = kids.iter().position(|k| {
                let op = node_text(*k).trim();
                op.ends_with('=') && !matches!(op, "==" | "===" | "!=" | "!==" | "<=" | ">=")
            }) else {
                return false;
            };
            if op_pos == 0 || op_pos + 1 >= kids.len() {
                return false;
            }
            let op = node_text(kids[op_pos]).trim();
            if op_pos == 1 && kids.len() == 3 {
                lower_assign_pair(fb, kids[0], op, kids[2], span, depth);
                return true;
            }
            // Go multi-LHS short-var decl / assignment flattened into siblings:
            // `[lhs0, ",", lhs1..., ":=" | "=", rhs0, ("," rhs1...)]`
            let mut lhs_nodes: Vec<NodeRef<'_, '_>> = Vec::new();
            for &ch in &kids[..op_pos] {
                if node_text(ch).trim() == "," {
                    continue;
                }
                if ch.kind().ends_with("_list") {
                    for sub in ch.children() {
                        let st = node_text(sub).trim();
                        if !st.is_empty() && st != "," {
                            lhs_nodes.push(sub);
                        }
                    }
                } else {
                    lhs_nodes.push(ch);
                }
            }
            let mut rhs_nodes: Vec<NodeRef<'_, '_>> = Vec::new();
            for &ch in &kids[op_pos + 1..] {
                if node_text(ch).trim() == "," {
                    continue;
                }
                if ch.kind().ends_with("_list") {
                    for sub in ch.children() {
                        let st = node_text(sub).trim();
                        if !st.is_empty() && st != "," {
                            rhs_nodes.push(sub);
                        }
                    }
                } else {
                    rhs_nodes.push(ch);
                }
            }
            if rhs_nodes.is_empty() || lhs_nodes.is_empty() {
                return false;
            }
            if lhs_nodes.len() == rhs_nodes.len() {
                for (ln, rn) in lhs_nodes.into_iter().zip(rhs_nodes) {
                    if node_text(ln).trim() == "_" {
                        let _ = lower_expr(fb, rn, depth + 1);
                    } else {
                        lower_assign_pair(fb, ln, op, rn, span, depth);
                    }
                }
                return true;
            }
            // Multi-value return (`rawBytes, _ := io.ReadAll(r.Body)`, `v, ok := m[k]`, `val, err := fn(x)`)
            let rhs_expr = rhs_nodes[0];
            let rhs_var = lower_expr(fb, rhs_expr, depth + 1);
            let lhs0_txt = node_text(lhs_nodes[0]).trim();
            if lhs0_txt != "_" && is_simple_ident(lhs0_txt) {
                let dst0 = fb.get_or_alloc_var(lhs0_txt);
                fb.invalidate_copy_aliases(dst0);
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst: dst0,
                        src1: rhs_var,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst0, rhs_var);
            }
            let rhs_call_info = fb
                .var_from_call
                .get(&rhs_var)
                .and_then(|&cs_idx| fb.call_sites.get(cs_idx))
                .cloned();
            for (slot_idx, &lhs_k) in lhs_nodes.iter().enumerate().skip(1) {
                let lhs_txt = node_text(lhs_k).trim();
                if lhs_txt == "_" || !is_simple_ident(lhs_txt) {
                    continue;
                }
                let dst_k = fb.get_or_alloc_var(lhs_txt);
                let saved_ev = if slot_idx == 1 {
                    fb.var_err_validator.get(&rhs_var).copied()
                } else {
                    None
                };
                fb.invalidate_copy_aliases(dst_k);
                let unwrapped_rhs = unwrap_transparent_expr(rhs_expr);
                if slot_idx == 1
                    && let Some((map_node, key_node)) = decompose_subscript(unwrapped_rhs)
                {
                    let map_txt = node_text(map_node).trim();
                    let map_var = if is_simple_ident(map_txt) {
                        fb.get_or_alloc_var(map_txt)
                    } else {
                        lower_container_target(fb, map_node, depth + 1)
                    };
                    if let Some((key_v, _, _)) = resolve_guarded_target(fb, key_node) {
                        fb.var_map_membership.insert(dst_k, (map_var, key_v));
                    }
                } else if fb.language == "go"
                    && let Some(ref cs) = rhs_call_info
                {
                    // Query per-slot Go multi-return projection (`callee.__ret_slot_{slot_idx}`):
                    // resolves to exact slot summary if callee is an internal multi-return fn/closure,
                    // and stays clean if callee is an external stdlib call returning `err`!
                    let proj_method = format!("{}.__ret_slot_{slot_idx}", cs.method_name);
                    let proj_callee = match &cs.receiver_name {
                        Some(r) => format!("{r}.{proj_method}"),
                        None => proj_method.clone(),
                    };
                    let eff_args = if let Some(info) = fb.lifted_lambdas.get(&proj_callee).cloned()
                    {
                        build_lifted_call_args(fb, &cs.arg_vars, &info, span)
                    } else {
                        cs.arg_vars.clone()
                    };
                    let capped = eff_args.len().min(MAPLE_MAX_PARAMS);
                    let mut apm = [MAPLE_ARG_NONE; MAPLE_MAX_PARAMS];
                    let mut asm = 0u64;
                    for (aidx, &av) in eff_args.iter().take(capped).enumerate() {
                        fb.emit(
                            MapleInst {
                                op: OP_ARG,
                                aux: aidx as u8,
                                dst: 0,
                                src1: av,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        if let Some(&p) = fb.var_param_origin.get(&av) {
                            apm[aidx] = p;
                        }
                        if let Some(&sm) = fb.var_sanitize_mask.get(&av) {
                            asm |= sm;
                        }
                    }
                    let proj_ret = fb.alloc_tmp();
                    let (pblk, plocal) = fb.emit(
                        MapleInst {
                            op: OP_CALL_SUMMARY,
                            aux: capped as u8,
                            dst: proj_ret,
                            src1: cs.receiver_var.unwrap_or(u16::MAX),
                            src2: 0,
                            imm: u32::MAX as u64,
                        },
                        span,
                    );
                    let pcs_idx = fb.call_sites.len();
                    fb.call_sites.push(PendingCallSite {
                        inst_idx: 0,
                        block_idx: pblk as u16,
                        callee_raw: proj_callee,
                        receiver_name: cs.receiver_name.clone(),
                        receiver_type: cs.receiver_type.clone(),
                        method_name: proj_method,
                        receiver_var: cs.receiver_var,
                        arg_vars: eff_args,
                        arg_kw_names: Vec::new(),
                        ret_var: proj_ret,
                        arg_param_map: apm,
                        arg_sanitize_mask: asm,
                        ret_reaches_caller_ret: false,
                        start_byte: span.0,
                        end_byte: span.1,
                        resolved_targets: Vec::new(),
                        receiver_source_call: cs.receiver_source_call,
                        speculative_sink_insts: Vec::new(),
                    });
                    fb.call_locs.push((pcs_idx, pblk, plocal));
                    fb.emit(
                        MapleInst {
                            op: OP_COPY,
                            aux: 0,
                            dst: dst_k,
                            src1: proj_ret,
                            src2: 0,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(dst_k, proj_ret);
                }
                if let Some(ev) = saved_ev {
                    fb.var_err_validator.insert(dst_k, ev);
                }
            }
            true
        }
        "resource" => {
            // Java `try (Type var = expr; ...)` resource declaration:
            // `(resource (unann_type ...) (ident var) (opt_dims) "=" (expression ...))`
            let kids: Vec<_> = node
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if let Some(eq_pos) = kids.iter().position(|k| node_text(*k).trim() == "=")
                && eq_pos > 0
                && let Some(&rhs) = kids.get(eq_pos + 1)
            {
                let lhs_opt = kids[..eq_pos]
                    .iter()
                    .rev()
                    .copied()
                    .find(|c| matches!(c.kind(), "ident" | "identifier"))
                    .or_else(|| {
                        kids[..eq_pos]
                            .iter()
                            .rev()
                            .find_map(|c| find_first(*c, is_ident_node))
                    });
                if let Some(lhs) = lhs_opt {
                    lower_assign_pair(fb, lhs, "=", rhs, span, depth);
                    return true;
                }
            }
            false
        }
        "variable_declarator" | "var_decl" | "var_spec" | "const_spec" => {
            let kids: Vec<_> = node.children().collect();
            let rhs_opt = child_of_kind(node, "optional_initializer")
                .and_then(|init| {
                    find_first(init, |n| n.kind() == "expression")
                        .or_else(|| init.children().find(|c| node_text(*c).trim() != "="))
                })
                .or_else(|| {
                    kids.iter()
                        .position(|k| node_text(*k).trim() == "=")
                        .and_then(|idx| kids.get(idx + 1).copied())
                });
            // JS/TS object & array destructuring: `const { a, b: alias, c = "d" } = obj;`, `const [first, , third] = arr;`
            if matches!(fb.language, "javascript" | "typescript")
                && let Some(rhs) = rhs_opt
                && let Some(bp) = child_of_kind(node, "binding_pattern")
                && let Some(pat) = find_first(bp, |n| {
                    matches!(n.kind(), "object_binding_pattern" | "array_binding_pattern")
                })
            {
                let rhs_var = lower_expr(fb, rhs, depth + 1);
                lower_js_destructuring_pattern(fb, pat, rhs_var, span, depth);
                return true;
            }
            // TypeScript uses `optional_initializer`; Java/C# uses `"=" rhs`
            let id_node = find_first(node, is_ident_node);
            // Record TypeScript `const svc: UserService = ...` type annotation if present
            if let (Some(id), Some(opt_ty)) = (id_node, child_of_kind(node, "optional_type")) {
                let ty_txt = node_text(opt_ty).trim().trim_start_matches(':').trim();
                fb.record_var_type(node_text(id).trim(), ty_txt);
            }
            if let (Some(lhs), Some(rhs)) = (id_node, rhs_opt) {
                lower_assign_pair(fb, lhs, "=", rhs, span, depth);
                return true;
            }
            false
        }
        "let_statement" => {
            let kids: Vec<_> = node.children().collect();
            let eq_pos = kids.iter().position(|k| node_text(*k).trim() == "=");
            let rhs = eq_pos.and_then(|i| kids.get(i + 1).copied());
            let pat_node = kids
                .iter()
                .take(eq_pos.unwrap_or(kids.len()))
                .copied()
                .find(|k| !matches!(node_text(*k).trim(), "let" | "mut" | ":"));
            if let (Some(pat), Some(r)) = (pat_node, rhs) {
                // Exact element-wise Rust tuple pattern destructuring:
                // `let (a, b) = (expr1, expr2);` -> bind `a = expr1`, `b = expr2` individually!
                if let (Some(slots), Some(elems)) = (
                    extract_rust_tuple_pattern_slots(pat),
                    extract_rust_tuple_expr_elements(r),
                ) && slots.len() == elems.len()
                {
                    for (slot, elem_node) in slots.into_iter().zip(elems) {
                        let ev = lower_expr(fb, elem_node, depth + 1);
                        if let Some(name) = slot {
                            let dst = fb.get_or_alloc_var(&name);
                            fb.emit(
                                MapleInst {
                                    op: OP_COPY,
                                    aux: 0,
                                    dst,
                                    src1: ev,
                                    src2: 0,
                                    imm: 0,
                                },
                                span,
                            );
                            fb.emit_copy_metadata(dst, ev);
                        }
                    }
                    return true;
                }
                let bound = extract_rust_pattern_idents(pat);
                if bound.len() > 1
                    || (bound.len() == 1
                        && find_first(pat, |n| n.kind() == "tuple_pattern").is_some())
                {
                    // Non-literal tuple / struct destructuring: `let (a, b) = expr;` or `let (_, b) = expr;`
                    let rhs_var = lower_expr(fb, r, depth + 1);
                    for name in bound {
                        let dst = fb.get_or_alloc_var(&name);
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: rhs_var,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, rhs_var);
                    }
                    return true;
                }
                if let Some(l) = find_first(pat, is_ident_node) {
                    lower_assign_pair(fb, l, "=", r, span, depth);
                    return true;
                }
            }
            false
        }
        "condition_declaration" if is_c_or_cpp(fb.language) => {
            lower_cpp_condition_decl(fb, node, depth).is_some()
        }
        "declaration" if is_c_or_cpp(fb.language) => {
            // C function pointer declaration with initializer:
            // `const char *(*_fn)(const char *) = c_passthrough;`
            if let (Some(fp_decl), Some(opt_init)) = (
                child_of_kind(node, "ordinary_function_pointer_declarator"),
                child_of_kind(node, "optional_initializer"),
            ) {
                let fn_name_node = find_first(fp_decl, |n| n.kind() == "declarator_name")
                    .and_then(|dn| find_first(dn, is_ident_node))
                    .or_else(|| find_first(fp_decl, is_ident_node));
                let rhs_node = child_of_kind(opt_init, "initializer_value")
                    .or_else(|| opt_init.children().find(|c| node_text(*c).trim() != "="));
                if let (Some(id), Some(rhs)) = (fn_name_node, rhs_node) {
                    let vname = node_text(id).trim();
                    let rhs_clean = node_text(rhs).trim().trim_start_matches('&').trim();
                    if is_simple_ident(vname) && is_simple_ident(rhs_clean) {
                        let norm = normalize_var_name(fb.language, vname);
                        fb.var_fn_ptr_target.insert(norm, rhs_clean.to_string());
                        let dst = fb.get_or_alloc_var(vname);
                        fb.c_uninit_vars.remove(&dst);
                        return true;
                    }
                }
            }
            false
        }
        "init_declarator" => {
            let kids: Vec<_> = node.children().collect();
            if kids.len() >= 3 && node_text(kids[1]).trim() == "=" {
                if let Some(id) = find_first(kids[0], is_ident_node) {
                    lower_assign_pair(fb, id, "=", kids[2], span, depth);
                    try_register_c_stack_array(fb, kids[0], Some(kids[2]), span);
                    return true;
                }
            } else if let Some(opt_init) = child_of_kind(node, "optional_initializer") {
                let rhs = child_of_kind(opt_init, "initializer_value")
                    .or_else(|| opt_init.children().nth(1));
                if let (Some(id), Some(r)) = (find_first(kids[0], is_ident_node), rhs) {
                    lower_assign_pair(fb, id, "=", r, span, depth);
                    try_register_c_stack_array(fb, kids[0], Some(r), span);
                    return true;
                }
            } else if fb.language == "cpp"
                && kids.len() == 1
                && let Some(fdecl) = find_first(kids[0], |n| n.kind() == "function_declarator")
                && let Some(plist) = find_first(fdecl, |n| n.kind() == "parameter_list")
            {
                // C++ most-vexing-parse direct-init disambiguation (`HeldValue _held(user_input);`,
                // `std::ifstream _in(_path);`, `std::string s(data);`, `std::stringstream ss(data);`):
                // When every item in `parameter_list` is a live local variable/parameter (or literal)
                // rather than a type declaration, C++ §6.8 parses it syntactically as a function
                // declarator even though semantically it is a variable constructor invocation!
                let vname_opt = fdecl
                    .children()
                    .find(|c| {
                        c.byte_range() != plist.byte_range() && !node_text(*c).trim().is_empty()
                    })
                    .and_then(|c| find_first(c, is_ident_node));
                let mut ctor_arg_nodes: Vec<NodeRef<'_, '_>> = Vec::new();
                let mut all_live_expr_args = true;
                let mut pstack = vec![plist];
                while let Some(cur) = pstack.pop() {
                    if cur.kind() == "parameter_declaration" {
                        let pt = node_text(cur).trim();
                        let is_live_var = is_simple_ident(pt)
                            && fb.var_ids.contains_key(&normalize_var_name("cpp", pt));
                        let is_lit = is_quoted_string_literal_text(pt)
                            || parse_int_or_bool_literal(cur.kind(), pt).is_some();
                        if is_live_var || is_lit {
                            ctor_arg_nodes.push(cur);
                        } else {
                            all_live_expr_args = false;
                            break;
                        }
                        continue;
                    }
                    push_children_rev(&mut pstack, cur);
                }
                if all_live_expr_args
                    && !ctor_arg_nodes.is_empty()
                    && let Some(id) = vname_opt
                {
                    let vname = node_text(id).trim();
                    let dst = fb.get_or_alloc_var(vname);
                    fb.c_uninit_vars.remove(&dst);
                    let decl_ty = fb.lookup_var_type(Some(vname));
                    let arg_texts_preview: Vec<String> = ctor_arg_nodes
                        .iter()
                        .map(|a| node_text(*a).trim().to_string())
                        .collect();
                    let none_consts: Vec<Option<String>> = vec![None; arg_texts_preview.len()];
                    let is_ctor_or_sink = decl_ty.as_deref().is_some_and(|ty| {
                        let ty_leaf = ty.rsplit("::").next().unwrap_or(ty);
                        fb.file_ctx.defined_fns.contains(ty)
                            || fb.file_ctx.defined_fns.contains(ty_leaf)
                            || ty_leaf
                                .chars()
                                .next()
                                .is_some_and(|c| c.is_ascii_uppercase())
                            || !catalog::classify_sinks_with_types(
                                "cpp",
                                ty,
                                None,
                                None,
                                None,
                                ty_leaf,
                                &arg_texts_preview,
                                &none_consts,
                            )
                            .is_empty()
                    });
                    if is_ctor_or_sink && let Some(ty) = decl_ty {
                        let ctor_res = lower_call_expr(
                            fb,
                            node,
                            CallParts {
                                callee_raw: ty.clone(),
                                args: ctor_arg_nodes,
                                receiver_node: None,
                                callee_expr_node: None,
                                macro_arg_slices: Vec::new(),
                                turbofish_type: None,
                            },
                            span,
                            depth + 1,
                        );
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: ctor_res,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, ctor_res);
                        fb.var_resolved_type.insert(dst, ty.clone());
                        fb.record_var_type(vname, &ty);
                    } else if ctor_arg_nodes.len() == 1 {
                        lower_assign_pair(fb, id, "=", ctor_arg_nodes[0], span, depth);
                    } else {
                        let mut acc = lower_expr(fb, ctor_arg_nodes[0], depth + 1);
                        for &arg in &ctor_arg_nodes[1..] {
                            let av = lower_expr(fb, arg, depth + 1);
                            let tmp = fb.alloc_tmp();
                            fb.emit(
                                MapleInst {
                                    op: OP_MERGE,
                                    aux: 0,
                                    dst: tmp,
                                    src1: acc,
                                    src2: av,
                                    imm: 0,
                                },
                                span,
                            );
                            fb.emit_merge_metadata(tmp, acc, av);
                            acc = tmp;
                        }
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: acc,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, acc);
                    }
                    return true;
                }
            } else if fb.language == "cpp"
                && kids.len() == 2
                && let Some(id) = find_first(kids[0], is_ident_node)
            {
                // C++ direct brace-init (`Payload p{user_input};`, `std::string s{input};`)
                // and parenthesized-init (`Payload p(user_input);`)
                let init_node = kids[1];
                let init_txt = node_text(init_node).trim();
                if (init_txt.starts_with('{') && init_txt.ends_with('}'))
                    || (init_txt.starts_with('(') && init_txt.ends_with(')'))
                {
                    let args = collect_cpp_init_args(init_node);
                    let vname = node_text(id).trim();
                    let dst = fb.get_or_alloc_var(vname);
                    fb.c_uninit_vars.remove(&dst);
                    if fb.var_regex_charset.contains_key(&dst)
                        || fb.var_regex_fullmatch_charset.contains_key(&dst)
                    {
                        return true;
                    }
                    let decl_ty = fb.lookup_var_type(Some(vname));
                    // Handle `static std::regex re("...");` / `std::regex re(pat, flags);` directly
                    if decl_ty
                        .as_deref()
                        .is_some_and(|t| matches!(t, "std::regex" | "regex"))
                        && let Some((pat, flags_ok)) = extract_inline_cpp_regex_arg("cpp", init_txt)
                    {
                        if flags_ok {
                            if let Some(cs) = charset::compile_anchored_regex_charset_for_lang(
                                &pat, "cpp", true, true,
                            ) {
                                fb.var_regex_charset.insert(dst, cs);
                            }
                            if let Some(fcs) = charset::compile_anchored_regex_charset_for_lang(
                                &pat, "cpp", false, false,
                            ) {
                                fb.var_regex_fullmatch_charset.insert(dst, fcs);
                            }
                        }
                        if is_redos_pattern(&pat) {
                            fb.redos_regex_vars.insert(dst);
                        }
                        return true;
                    }
                    if args.is_empty() {
                        try_register_c_stack_array(fb, kids[0], None, span);
                        return true;
                    }
                    let arg_texts_preview: Vec<String> = args
                        .iter()
                        .map(|a| node_text(*a).trim().to_string())
                        .collect();
                    let none_consts: Vec<Option<String>> = vec![None; arg_texts_preview.len()];
                    let is_ctor_or_sink = decl_ty.as_deref().is_some_and(|ty| {
                        fb.file_ctx.defined_fns.contains(ty)
                            || !catalog::classify_sinks_with_types(
                                "cpp",
                                ty,
                                None,
                                None,
                                None,
                                ty,
                                &arg_texts_preview,
                                &none_consts,
                            )
                            .is_empty()
                    });
                    if is_ctor_or_sink && let Some(ty) = decl_ty {
                        let ctor_res = lower_call_expr(
                            fb,
                            node,
                            CallParts {
                                callee_raw: ty,
                                args,
                                receiver_node: None,
                                callee_expr_node: None,
                                macro_arg_slices: Vec::new(),
                                turbofish_type: None,
                            },
                            span,
                            depth + 1,
                        );
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: ctor_res,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, ctor_res);
                    } else if args.len() == 1 {
                        lower_assign_pair(fb, id, "=", args[0], span, depth);
                    } else {
                        let mut acc = lower_expr(fb, args[0], depth + 1);
                        let mut items = vec![acc];
                        for &arg in &args[1..] {
                            let av = lower_expr(fb, arg, depth + 1);
                            items.push(av);
                            let tmp = fb.alloc_tmp();
                            fb.emit(
                                MapleInst {
                                    op: OP_MERGE,
                                    aux: 0,
                                    dst: tmp,
                                    src1: acc,
                                    src2: av,
                                    imm: 0,
                                },
                                span,
                            );
                            fb.emit_merge_metadata(tmp, acc, av);
                            acc = tmp;
                        }
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: acc,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, acc);
                        fb.var_list_items.insert(dst, items);
                    }
                    try_register_c_stack_array(fb, kids[0], Some(init_node), span);
                    return true;
                }
            }
            !kids.is_empty() && try_register_c_stack_array(fb, kids[0], None, span).is_some()
        }
        "for_init" | "for_initializer" | "for_declarator_list" => {
            let kids: Vec<_> = node
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            let mut lowered_any = false;
            if let Some(decl_list) = child_of_kind(node, "for_declarator_list") {
                lowered_any |= lower_assignment_or_decl(fb, decl_list, depth + 1);
            }
            if let Some(opt_init) = child_of_kind(node, "optional_initializer") {
                let rhs = child_of_kind(opt_init, "initializer_value")
                    .or_else(|| opt_init.children().nth(1));
                let decl = child_of_kind(node, "for_declarator")
                    .or_else(|| kids.iter().rev().nth(1).copied());
                if let (Some(d), Some(r)) = (decl, rhs)
                    && let Some(id) = find_first(d, is_ident_node)
                {
                    lower_assign_pair(fb, id, "=", r, span, depth);
                    return true;
                }
            } else if !lowered_any
                && let Some(eq_pos) = kids.iter().position(|k| node_text(*k).trim() == "=")
                && eq_pos > 0
                && let Some(&rhs) = kids.get(eq_pos + 1)
                && let Some(id) = find_first(kids[eq_pos - 1], is_ident_node)
            {
                lower_assign_pair(fb, id, "=", rhs, span, depth);
                return true;
            }
            lowered_any
        }
        "unresolved_pointer_declaration" if is_c_or_cpp(fb.language) => {
            let kids: Vec<_> = node
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if let Some(eq_pos) = kids.iter().position(|k| node_text(*k).trim() == "=")
                && eq_pos > 0
                && let Some(&rhs) = kids.get(eq_pos + 1)
                && let Some(id) = find_first(kids[eq_pos - 1], is_ident_node)
            {
                lower_assign_pair(fb, id, "=", rhs, span, depth);
                return true;
            }
            false
        }
        "unresolved_init_declarator" | "unresolved_array_declarator" | "array_declarator"
            if is_c_or_cpp(fb.language) =>
        {
            let kids: Vec<_> = node
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if let Some(eq_pos) = kids.iter().position(|k| node_text(*k).trim() == "=")
                && eq_pos > 0
                && let Some(&rhs) = kids.get(eq_pos + 1)
                && let Some(id) = find_first(kids[0], is_ident_node)
            {
                lower_assign_pair(fb, id, "=", rhs, span, depth);
                try_register_c_stack_array(fb, kids[0], Some(rhs), span);
                return true;
            }
            try_register_c_stack_array(fb, node, None, span).is_some()
        }
        "variable_assignment" => {
            let raw = node_text(node).trim();
            lower_bash_assign_str(fb, raw, span)
        }
        _ => false,
    }
}

pub(super) fn lower_assign_pair(
    fb: &mut FnBuilder<'_>,
    lhs: NodeRef<'_, '_>,
    op: &str,
    rhs: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    // Strip leading `=` if Python wrapped `= expr` inside rhs
    let rhs_expr = if node_text(rhs).trim().starts_with('=') && rhs.children().count() >= 2 {
        rhs.children()
            .find(|c| node_text(*c).trim() != "=")
            .unwrap_or(rhs)
    } else {
        rhs
    };
    let lhs_text = node_text(lhs).trim();
    let prev_lambda_p0_ty = if let Some(p0_ty) = fb
        .lookup_var_type(Some(lhs_text))
        .and_then(|t| effects::functional_interface_param0_type(fb.language, &t))
    {
        fb.next_lambda_param0_type.replace(p0_ty.to_string())
    } else {
        fb.next_lambda_param0_type.take()
    };
    let rhs_var = lower_expr(fb, rhs_expr, depth + 1);
    fb.next_lambda_param0_type = prev_lambda_p0_ty;
    let rhs_text = node_text(rhs_expr).trim();

    // Direct semantic check ONLY on literal RHS values (never raw call/`new` expressions
    // such as `new secretsmanager.Secret(...)`!):
    // - Known string literals (`var_const_str` or quoted string literal) -> full secret + TLS check
    // - Boolean / numeric literals (`true`, `false`, `0`, `1`) -> TLS / config check only
    if let Some(const_str) = fb.var_const_str.get(&rhs_var).cloned() {
        if let Some(m) = catalog::check_direct_assignment(lhs_text, &const_str) {
            fb.push_direct(m.rule_id, span, m.message, lhs_text);
        }
    } else if is_quoted_string_literal_text(rhs_text) {
        let unq = unquote_string(rhs_text);
        if let Some(m) = catalog::check_direct_assignment(lhs_text, &unq) {
            fb.push_direct(m.rule_id, span, m.message, lhs_text);
        }
    } else if is_bool_or_zero_one_literal(rhs_text)
        && let Some(m) = catalog::check_direct_assignment(lhs_text, rhs_text)
        && m.rule_id != 21
    {
        fb.push_direct(m.rule_id, span, m.message, lhs_text);
    }

    // 0b. PHP empty-bracket array append (`$arr[] = $val;` / `$arr[ ] = $val;`):
    //     mutates `$arr`, invalidating container allowlist immutability and merging `$val` into `$arr`!
    if matches!(fb.language, "php" | "php_only")
        && let Some(base_raw) = lhs_text.trim().strip_suffix(']')
        && let Some(open_pos) = base_raw.rfind('[')
        && base_raw[open_pos + 1..].trim().is_empty()
    {
        let base_name = base_raw[..open_pos].trim();
        if is_simple_ident(base_name.trim_start_matches('$')) {
            let obj_var = fb.get_or_alloc_var(base_name);
            fb.invalidate_container_immutability(obj_var);
            fb.invalidate_copy_aliases(obj_var);
            if let Some(items) = fb.var_list_items.get_mut(&obj_var)
                && items.len() < MAX_LIST_TRACKED_ITEMS
            {
                items.push(rhs_var);
            }
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: obj_var,
                    src1: obj_var,
                    src2: rhs_var,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(obj_var, obj_var, rhs_var);
            return rhs_var;
        }
    }

    // 1. Subscript assignment: `d["a"] = x` / `map[k] = x` -> `OP_STORE_KEY`
    //    Also detects `session["k"] = bar` / `flask.session["k"] = bar` -> Trust Boundary sink!
    //    In C/C++, also emits pointer deref checks (`TS_MAYBE_NULL`/`TS_FREED`) and hardware
    //    `OP_INT_CHECK(INT_CHECK_IN_BOUNDS)` write bounds checks (`rule_id = 26`).
    if let Some((obj_node, key_node)) = decompose_subscript(lhs) {
        let obj_txt = node_text(obj_node).trim().to_ascii_lowercase();
        if obj_txt == "session" || obj_txt.ends_with(".session") {
            emit_sink_inst(fb, 15, HAZ_TRUSTBOUND, None, rhs_var, span);
            if extract_static_key_bytes(key_node).is_none() {
                let kv = lower_expr(fb, key_node, depth + 1);
                emit_sink_inst(fb, 15, HAZ_TRUSTBOUND, None, kv, span);
            }
        }
        let obj_var = lower_container_target(fb, obj_node, depth + 1);
        // Any subscript write mutates the container: drop `const_value_maps` / allowlist immutability
        // and invalidate copy aliases.
        fb.invalidate_container_immutability(obj_var);
        fb.invalidate_copy_aliases(obj_var);
        if let Some(lname) = fb.tmp_lambda_fn.get(&rhs_var).cloned().or_else(|| {
            fb.var_lambda_fn
                .get(&normalize_var_name(fb.language, rhs_text))
                .cloned()
        }) {
            let _ = emit_lifted_lambda_escape_call(fb, &lname, span);
        }
        if is_c_or_cpp(fb.language) {
            let idx_var = lower_expr(fb, key_node, depth + 1);
            emit_c_deref_checks(fb, obj_var, !fb.stack_array_vars.contains(&obj_var), span);
            emit_c_subscript_bounds_check(fb, obj_var, idx_var, true, span);
            // Nested subscript truncation (`argv[1][0] = '\0'`): emit `OP_STORE_KEY(argv, "1", "")`
            // ONLY when inner index is constant `"0"` and RHS is NUL — NEVER killing `argv` or non-zero indices,
            // and ONLY AFTER emitting `emit_c_deref_checks` & `emit_c_subscript_bounds_check`!
            if let Some((base_node, outer_key_node)) = decompose_subscript(obj_node) {
                let inner_sk = extract_static_key_bytes(key_node);
                if inner_sk.as_deref() == Some("0") && matches!(rhs_text, "'\\0'" | "0" | "'\\x00'")
                {
                    let base_var = lower_container_target(fb, base_node, depth + 1);
                    if let Some(outer_sk) = extract_static_key_bytes(outer_key_node) {
                        let empty_v = fb.emit_const_str("", span);
                        fb.emit(
                            MapleInst {
                                op: OP_STORE_KEY,
                                aux: 1,
                                dst: base_var,
                                src1: 0,
                                src2: empty_v,
                                imm: fnv1a_56(outer_sk.as_bytes()),
                            },
                            span,
                        );
                        return rhs_var;
                    }
                }
            }
            // Storing a heap pointer into an array element escapes ownership (prevents CWE-401 FP).
            if fb.heap_alloc_vars.contains(&rhs_var) {
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst: rhs_var,
                        src1: 0,
                        src2: 0,
                        imm: TS_ALLOCATED,
                    },
                    span,
                );
            }
            if let Some(sk) = extract_static_key_bytes(key_node) {
                // `s[0] = '\0'` or `s[0] = 0` truncates C string `s` to empty -> clear taint!
                if sk == "0" && matches!(rhs_text, "'\\0'" | "0" | "'\\x00'") {
                    fb.emit(
                        MapleInst {
                            op: OP_KILL,
                            aux: 0,
                            dst: obj_var,
                            src1: 0,
                            src2: 0,
                            imm: pack_const_str(fnv1a_56(b"")) as u64,
                        },
                        span,
                    );
                    fb.var_const_str.insert(obj_var, String::new());
                    fb.var_str_flags.remove(&obj_var);
                    fb.var_source_mask.remove(&obj_var);
                    fb.loaded_field_vars.remove(&obj_var);
                }
                fb.emit(
                    MapleInst {
                        op: OP_STORE_KEY,
                        aux: 1,
                        dst: obj_var,
                        src1: 0,
                        src2: rhs_var,
                        imm: fnv1a_56(sk.as_bytes()),
                    },
                    span,
                );
                if !(sk == "0" && matches!(rhs_text, "'\\0'" | "0" | "'\\x00'")) {
                    fb.emit(
                        MapleInst {
                            op: OP_MERGE,
                            aux: 0,
                            dst: obj_var,
                            src1: obj_var,
                            src2: rhs_var,
                            imm: 0,
                        },
                        span,
                    );
                }
            } else {
                fb.emit(
                    MapleInst {
                        op: OP_STORE_KEY,
                        aux: 0,
                        dst: obj_var,
                        src1: idx_var,
                        src2: rhs_var,
                        imm: 0,
                    },
                    span,
                );
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: obj_var,
                        src1: obj_var,
                        src2: rhs_var,
                        imm: 0,
                    },
                    span,
                );
            }
            return rhs_var;
        }
        emit_store_key_node(fb, obj_var, key_node, rhs_var, span, depth + 1);
        // Indexed write into an instance field (`$this->input[1] = $_GET['UserData']`):
        // propagate stored taint into `this` and class-field provenance so peer getters
        // (`return $this->input[1]`) see constructor/setter-populated array elements!
        if let Some((base_obj, field_name)) = decompose_field_lhs(node_text(obj_node).trim())
            && matches!(base_obj.as_str(), "self" | "this" | "$this")
        {
            let this_var = fb.get_or_alloc_var(&base_obj);
            fb.emit(
                MapleInst {
                    op: OP_STORE_FIELD_SUMMARY,
                    aux: 0,
                    dst: 0,
                    src1: this_var,
                    src2: rhs_var,
                    imm: 0,
                },
                span,
            );
            if fb.is_constructor {
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: this_var,
                        src1: this_var,
                        src2: rhs_var,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(this_var, this_var, rhs_var);
            }
            let from_ctor_param = fb.var_param_origin.get(&rhs_var).copied();
            let mut source_mask = fb.var_source_mask.get(&rhs_var).copied().unwrap_or(0);
            if source_mask == 0
                && fb
                    .lookup_var_type(Some(rhs_text))
                    .is_some_and(|ty| catalog::is_request_handle_param(rhs_text, &ty))
            {
                source_mask = maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ;
            }
            let is_setter = fb.name.to_ascii_lowercase().starts_with("set");
            if fb.is_constructor || is_setter || from_ctor_param.is_some() || source_mask != 0 {
                fb.record_class_field_flow(
                    &field_name,
                    FieldFlow {
                        from_ctor_param,
                        source_mask,
                    },
                );
            }
        }
        return rhs_var;
    }

    // 1b. C/C++ pointer dereference assignment LHS: `*p = val` -> null & UAF checks!
    if is_c_or_cpp(fb.language) && lhs_text.starts_with('*') {
        let unwrapped_lhs = unwrap_transparent_expr(lhs);
        let lhs_kids: Vec<_> = unwrapped_lhs
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        let ptr_var = if lhs_kids.len() == 2 && node_text(lhs_kids[0]).trim() == "*" {
            lower_expr(fb, lhs_kids[1], depth + 1)
        } else {
            let inner_name = lhs_text.trim_start_matches('*').trim();
            fb.get_or_alloc_var(inner_name)
        };
        // Writing `*p = NULL` / `*p = 0` / `*p = nullptr` clears a dangling pointer (e.g. after `free(*p)`):
        // skip `TS_FREED` UAF check and clear `TS_FREED` on `ptr_var`.
        if matches!(rhs_text, "NULL" | "0" | "nullptr") {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_CLEAR,
                    dst: ptr_var,
                    src1: 0,
                    src2: 0,
                    imm: TS_FREED,
                },
                span,
            );
        } else {
            emit_c_deref_checks(fb, ptr_var, true, span);
        }
        // Writing a local heap pointer to an out-parameter `*out = p` escapes ownership (CWE-401).
        if fb.heap_alloc_vars.contains(&rhs_var) {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_CLEAR,
                    dst: rhs_var,
                    src1: 0,
                    src2: 0,
                    imm: TS_ALLOCATED,
                },
                span,
            );
        }
        fb.emit(
            MapleInst {
                op: OP_STORE_KEY,
                aux: 1,
                dst: ptr_var,
                src1: 0,
                src2: rhs_var,
                imm: fnv1a_56(b"*"),
            },
            span,
        );
        return rhs_var;
    }

    // 2. Field assignment: `obj.field = x` / `p->field = x` / `self.field = x` -> `OP_STORE_KEY`
    if let Some((obj_text, field_name)) = decompose_field_lhs(lhs_text) {
        if matches!(
            field_name.as_str(),
            "innerHTML" | "outerHTML" | "dangerouslySetInnerHTML"
        ) {
            emit_sink_inst(fb, 3, HAZ_XSS, Some("html"), rhs_var, span);
        }
        let obj_var = fb.get_or_alloc_var(&obj_text);
        fb.c_uninit_vars.remove(&obj_var);
        if is_c_or_cpp(fb.language) {
            if lhs_text.contains("->") {
                emit_c_deref_checks(fb, obj_var, true, span);
            }
            // Storing a local heap pointer into a struct field escapes ownership (CWE-401).
            if fb.heap_alloc_vars.contains(&rhs_var) {
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst: rhs_var,
                        src1: 0,
                        src2: 0,
                        imm: TS_ALLOCATED,
                    },
                    span,
                );
            }
        }
        let khash = fnv1a_56(field_name.as_bytes());
        if let Some(lname) = fb.tmp_lambda_fn.get(&rhs_var).cloned().or_else(|| {
            fb.var_lambda_fn
                .get(&normalize_var_name(fb.language, rhs_text))
                .cloned()
        }) {
            let _ = emit_lifted_lambda_escape_call(fb, &lname, span);
        }
        fb.emit(
            MapleInst {
                op: OP_STORE_KEY,
                aux: 1,
                dst: obj_var,
                src1: 0,
                src2: rhs_var,
                imm: khash,
            },
            span,
        );
        // OOP command/query/filter/process property assignments (`cmd.CommandText = ...`,
        // `cmd.CommandText += ...`, `search.Filter = ...`, `cmd.Command = ...`,
        // `psi.Arguments = ...`): merge into receiver `obj_var` so 0-arg `ExecuteNonQuery()`,
        // `ExecuteReader()`, `ExecuteScalar()`, `FindOne()`, `FindAll()`, `Start()` fire cleanly!
        let field_lower = field_name.to_ascii_lowercase();
        if matches!(
            field_lower.as_str(),
            "commandtext"
                | "command"
                | "filter"
                | "selectcommand"
                | "arguments"
                | "filename"
                | "url"
                | "uri"
        ) {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: obj_var,
                    src1: obj_var,
                    src2: rhs_var,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(obj_var, obj_var, rhs_var);
        }
        if matches!(obj_text.as_str(), "self" | "this" | "$this") {
            fb.emit(
                MapleInst {
                    op: OP_STORE_FIELD_SUMMARY,
                    aux: 0,
                    dst: 0,
                    src1: obj_var,
                    src2: rhs_var,
                    imm: 0,
                },
                span,
            );
            // In constructors (`this.field = param`), merge stored taint into `this` so the
            // constructor's implicit `OP_RETURN(this)` propagates taint to the new object!
            if fb.is_constructor {
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: obj_var,
                        src1: obj_var,
                        src2: rhs_var,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(obj_var, obj_var, rhs_var);
            }
            // Track class-field provenance in constructors & setters so peer methods reading
            // `this.field` / `self.field` see constructor-injected or sourced taint!
            let from_ctor_param = fb.var_param_origin.get(&rhs_var).copied();
            let mut source_mask = fb.var_source_mask.get(&rhs_var).copied().unwrap_or(0);
            if source_mask == 0
                && fb
                    .lookup_var_type(Some(rhs_text))
                    .is_some_and(|ty| catalog::is_request_handle_param(rhs_text, &ty))
            {
                source_mask = maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ;
            }
            let is_setter = fb.name.to_ascii_lowercase().starts_with("set");
            if fb.is_constructor || is_setter || from_ctor_param.is_some() || source_mask != 0 {
                fb.record_class_field_flow(
                    &field_name,
                    FieldFlow {
                        from_ctor_param,
                        source_mask,
                    },
                );
            }
            if let Some(ty) = fb
                .lookup_var_type(Some(rhs_text))
                .or_else(|| infer_type_from_rhs_text(rhs_text))
            {
                fb.record_var_type(&field_name, &ty);
                fb.record_var_type(&format!("this.{field_name}"), &ty);
                fb.record_var_type(&format!("self.{field_name}"), &ty);
            }
        }
        return rhs_var;
    }

    // 2b. Go multi-target assignment / short-var decl (`_, ok := allowed[x]`, `v, ok := m[k]`,
    //     `val, err := fn(x)`): bind each non-`_` LHS identifier cleanly and link comma-ok map
    //     membership (`ok -> (map_var, key_var)`) or validator error (`err -> validator`).
    if fb.language == "go" && lhs_text.contains(',') {
        let lhs_names: Vec<&str> = lhs_text.split(',').map(str::trim).collect();
        if lhs_names.len() == 2 && lhs_names.iter().all(|n| *n == "_" || is_simple_ident(n)) {
            if lhs_names[0] != "_" {
                let dst0 = fb.get_or_alloc_var(lhs_names[0]);
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst: dst0,
                        src1: rhs_var,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst0, rhs_var);
            }
            if lhs_names[1] != "_" {
                let dst1 = fb.get_or_alloc_var(lhs_names[1]);
                let unwrapped_rhs = unwrap_transparent_expr(rhs_expr);
                if let Some((map_node, key_node)) = decompose_subscript(unwrapped_rhs) {
                    let map_txt = node_text(map_node).trim();
                    let map_var = if is_simple_ident(map_txt) {
                        fb.get_or_alloc_var(map_txt)
                    } else {
                        lower_container_target(fb, map_node, depth + 1)
                    };
                    if let Some((key_v, _, _)) = resolve_guarded_target(fb, key_node) {
                        fb.var_map_membership.insert(dst1, (map_var, key_v));
                    }
                }
                if let Some(&ev) = fb.var_err_validator.get(&rhs_var) {
                    fb.var_err_validator.insert(dst1, ev);
                }
            }
            return rhs_var;
        }
    }

    // 2c. Python tuple/sequence destructuring (`before, sep, after = s.partition("/")`,
    //     `a, b = pair`, `(x, y) = expr`)
    if fb.language == "python" && lhs_text.contains(',') {
        let stripped = lhs_text
            .strip_prefix('(')
            .and_then(|s| s.strip_suffix(')'))
            .or_else(|| lhs_text.strip_prefix('[').and_then(|s| s.strip_suffix(']')))
            .unwrap_or(lhs_text);
        let lhs_names: Vec<&str> = stripped
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .collect();
        if lhs_names.len() >= 2 && lhs_names.iter().all(|n| *n == "_" || is_simple_ident(n)) {
            if let Some(items) = fb.var_list_items.get(&rhs_var).cloned() {
                for (idx, &lname) in lhs_names.iter().enumerate() {
                    if lname == "_" {
                        continue;
                    }
                    let dst_i = fb.get_or_alloc_var(lname);
                    let src_elem = items.get(idx).copied().unwrap_or(rhs_var);
                    fb.emit(
                        MapleInst {
                            op: OP_COPY,
                            aux: 0,
                            dst: dst_i,
                            src1: src_elem,
                            src2: 0,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(dst_i, src_elem);
                }
            } else {
                for (idx, &lname) in lhs_names.iter().enumerate() {
                    if lname == "_" {
                        continue;
                    }
                    let dst_i = fb.get_or_alloc_var(lname);
                    fb.emit(
                        MapleInst {
                            op: OP_LOAD_KEY,
                            aux: 1,
                            dst: dst_i,
                            src1: rhs_var,
                            src2: 0,
                            imm: fnv1a_56(idx.to_string().as_bytes()),
                        },
                        span,
                    );
                }
            }
            return rhs_var;
        }
    }

    // 2d. PHP array / `list(...)` destructuring (`[$data] = [$userInput, 'http'];`,
    //     `[$safe, $tainted] = ['const', $raw];`, `list($a, $b) = $arr;`, `['k' => $v] = $map;`).
    //     Uses exact per-index slot binding so clean slots remain 100% CLEAN!
    if matches!(fb.language, "php" | "php_only") {
        let destruct_inner: Option<&str> = lhs_text
            .strip_prefix('[')
            .and_then(|s| s.strip_suffix(']'))
            .or_else(|| {
                let low = lhs_text.to_ascii_lowercase();
                if low.starts_with("list(") && lhs_text.ends_with(')') {
                    Some(&lhs_text[5..lhs_text.len() - 1])
                } else {
                    None
                }
            });
        if let Some(inner) = destruct_inner {
            let slots = split_php_destruct_slots(inner);
            if !slots.is_empty()
                && slots.iter().all(|s| {
                    let st = s.trim();
                    if st.is_empty() {
                        return true;
                    }
                    let var_part = st.rsplit_once("=>").map(|(_, r)| r.trim()).unwrap_or(st);
                    var_part.starts_with('$') && is_simple_ident(var_part.trim_start_matches('$'))
                })
            {
                let list_items_opt = fb.var_list_items.get(&rhs_var).cloned();
                for (idx, raw_slot) in slots.iter().enumerate() {
                    let st = raw_slot.trim();
                    if st.is_empty() {
                        continue;
                    }
                    if let Some((key_part, var_part)) = st.rsplit_once("=>") {
                        let k = unquote_string(key_part.trim());
                        let dst_i = fb.get_or_alloc_var(var_part.trim());
                        fb.invalidate_copy_aliases(dst_i);
                        fb.emit(
                            MapleInst {
                                op: OP_LOAD_KEY,
                                aux: 1,
                                dst: dst_i,
                                src1: rhs_var,
                                src2: 0,
                                imm: fnv1a_56(k.as_bytes()),
                            },
                            span,
                        );
                    } else {
                        let dst_i = fb.get_or_alloc_var(st);
                        fb.invalidate_copy_aliases(dst_i);
                        if let Some(ref items) = list_items_opt {
                            if let Some(&src_elem) = items.get(idx) {
                                fb.emit(
                                    MapleInst {
                                        op: OP_COPY,
                                        aux: 0,
                                        dst: dst_i,
                                        src1: src_elem,
                                        src2: 0,
                                        imm: 0,
                                    },
                                    span,
                                );
                                fb.emit_copy_metadata(dst_i, src_elem);
                                if dst_i != src_elem {
                                    let root = fb
                                        .copy_alias_parent
                                        .get(&src_elem)
                                        .copied()
                                        .unwrap_or(src_elem);
                                    if root != dst_i {
                                        fb.copy_alias_parent.insert(dst_i, root);
                                    }
                                }
                            } else {
                                let clean = fb.emit_unknown_clean(span);
                                fb.emit(
                                    MapleInst {
                                        op: OP_COPY,
                                        aux: 0,
                                        dst: dst_i,
                                        src1: clean,
                                        src2: 0,
                                        imm: 0,
                                    },
                                    span,
                                );
                                fb.emit_copy_metadata(dst_i, clean);
                            }
                        } else {
                            fb.emit(
                                MapleInst {
                                    op: OP_LOAD_KEY,
                                    aux: 1,
                                    dst: dst_i,
                                    src1: rhs_var,
                                    src2: 0,
                                    imm: fnv1a_56(idx.to_string().as_bytes()),
                                },
                                span,
                            );
                        }
                    }
                }
                return rhs_var;
            }
        }
    }

    // 3. Simple variable assignment (or augmented `+=`, `.=`)
    let (var_name, opt_ann_type) = match lhs_text.split_once(':') {
        Some((n, ty)) => (n.trim(), Some(ty.trim())),
        None => (lhs_text, None),
    };
    if var_name.is_empty() {
        return rhs_var;
    }
    let dst = fb.get_or_alloc_var(var_name);
    // Snapshot prior null-initialization state BEFORE invalidating `dst` so a strict throwing
    // parse (`parsedNum = int.Parse(data)`) onto a variable proven currently `null`/`None` can
    // record a sound derived-parse non-null proof (`parsedNum -> (data, numeric_cs)`).
    let was_null_init = op == "=" && fb.var_null_init.contains(&dst);
    let derived_parse_proof = if was_null_init {
        extract_strict_throwing_parse_proof(fb, rhs_expr).filter(|&(src_v, _)| src_v != dst)
    } else {
        None
    };
    let rhs_is_null_lit = op == "=" && is_null_literal_expr_text(rhs_text);
    // Invalidate any stale copy-alias, parse-proof, or relational facts on `dst` BEFORE emitting!
    fb.invalidate_copy_aliases(dst);
    if rhs_is_null_lit {
        fb.var_null_init.insert(dst);
    } else if let Some(proof) = derived_parse_proof {
        fb.var_parse_proof.insert(dst, proof);
    }
    mark_captured_var_mutated(fb, var_name);
    // Any assignment initializes the variable (CWE-457)
    fb.c_uninit_vars.remove(&dst);
    if let Some(ty) = opt_ann_type {
        fb.record_var_type(var_name, ty);
    }
    if let Some(inferred_ty) = infer_type_from_rhs_text(rhs_text) {
        if inferred_ty.eq_ignore_ascii_case("ConfigParser") {
            fb.config_parser_vars.insert(dst);
        }
        fb.record_var_type(var_name, &inferred_ty);
    }
    if let Some(resolved_ty) = fb.var_resolved_type.get(&rhs_var).cloned() {
        fb.record_var_type(var_name, &resolved_ty);
    } else if fb.language == "cpp"
        && is_simple_ident(rhs_text.trim_start_matches('&').trim())
        && let Some(rhs_ty) = fb.lookup_var_type(Some(rhs_text.trim_start_matches('&').trim()))
        && rhs_ty
            .rsplit("::")
            .next()
            .unwrap_or(&rhs_ty)
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_uppercase())
    {
        fb.record_var_type(var_name, &rhs_ty);
    }
    if is_c_or_cpp(fb.language) {
        let norm_v = normalize_var_name(fb.language, var_name);
        let rhs_fn = rhs_text.trim_start_matches('&').trim();
        if is_simple_ident(rhs_fn) && fb.file_ctx.defined_fns.contains(rhs_fn) {
            fb.var_fn_ptr_target.insert(norm_v, rhs_fn.to_string());
        } else {
            fb.var_fn_ptr_target.remove(&norm_v);
        }
    }
    if let Some(lambda_name) = fb.tmp_lambda_fn.get(&rhs_var).cloned() {
        let norm = normalize_var_name(fb.language, var_name);
        fb.var_lambda_fn.insert(norm, lambda_name.clone());
        fb.tmp_lambda_fn.insert(dst, lambda_name);
    } else {
        let norm = normalize_var_name(fb.language, var_name);
        fb.var_lambda_fn.remove(&norm);
        fb.tmp_lambda_fn.remove(&dst);
    }
    // PHP numeric compound assignment:
    // - `+=` in PHP performs ARRAY UNION (`$a = []; $a += $_GET`) when operands are arrays!
    //   Narrow to numeric scalar ONLY when at least one operand is proven numeric scalar AND
    //   neither operand is a known array/dict/superglobal!
    // - `-=`/`*=`/`/=`/`%=` never perform array union; narrow when neither is a known array.
    if matches!(fb.language, "php" | "php_only") && matches!(op, "+=" | "-=" | "*=" | "/=" | "%=") {
        let lhs_arr = is_php_known_array_expr(fb, dst, lhs_text);
        let rhs_arr = is_php_known_array_expr(fb, rhs_var, rhs_text);
        let can_narrow = if op == "+=" {
            !lhs_arr
                && !rhs_arr
                && (is_php_proven_numeric_scalar(fb, dst, lhs_text)
                    || is_php_proven_numeric_scalar(fb, rhs_var, rhs_text))
        } else {
            !lhs_arr && !rhs_arr
        };
        fb.invalidate_container_immutability(dst);
        fb.var_const_int.remove(&dst);
        if can_narrow {
            // Merge `dst` and `rhs_var` BEFORE narrowing so `$x = 0; $x += $_GET['a']` does NOT
            // freeze `$x` at `CONST_INT(0)` while soundly narrowing the result to numeric scalar!
            let merged = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: merged,
                    src1: dst,
                    src2: rhs_var,
                    imm: 0,
                },
                span,
            );
            let san_var = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_SANITIZE,
                    aux: 0,
                    dst: san_var,
                    src1: merged,
                    src2: 0,
                    imm: ALL_INJECTION_HAZ,
                },
                span,
            );
            let num_cs = MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.eE"));
            let mask_idx = fb.intern_charset_mask(num_cs);
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_INTERSECT,
                    aux: 0,
                    dst,
                    src1: san_var,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
            let prev = fb.var_sanitize_mask.get(&dst).copied().unwrap_or(0);
            fb.var_sanitize_mask.insert(dst, prev | ALL_INJECTION_HAZ);
            fb.var_numeric_scalar.insert(dst);
            fb.var_const_str.remove(&dst);
            fb.var_str_flags.remove(&dst);
            return dst;
        }
        // Array union or unproven operands: preserve taint via plain OP_MERGE (never MERGE_STR_CONCAT!)
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst,
                src1: dst,
                src2: rhs_var,
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(dst, dst, rhs_var);
        if let Some(rhs_entries) = fb.var_dict_entries.get(&rhs_var).cloned() {
            let entry = fb.var_dict_entries.entry(dst).or_default();
            for (k, v) in rhs_entries {
                if !entry.iter().any(|(ek, _)| *ek == k) {
                    entry.push((k, v));
                }
            }
        }
        return dst;
    }
    if matches!(op, "+=" | ".=") {
        fb.invalidate_container_immutability(dst);
        if is_c_or_cpp(fb.language)
            && op == "+="
            && (fb.heap_alloc_vars.contains(&dst) || fb.c_ptr_vars.contains(&dst))
            && fb.var_const_int.get(&rhs_var) != Some(&0)
        {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: TS_PTR_OFFSET,
                },
                span,
            );
        } else {
            let is_str_append = op == ".="
                || (!fb.var_const_int.contains_key(&dst)
                    && !fb.var_const_int.contains_key(&rhs_var));
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: if is_str_append { MERGE_STR_CONCAT } else { 0 },
                    dst,
                    src1: dst,
                    src2: rhs_var,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, dst, rhs_var);
        }
    } else if matches!(op, "-=" | "*=" | "/=" | "%=") {
        if is_c_or_cpp(fb.language)
            && op == "-="
            && (fb.heap_alloc_vars.contains(&dst) || fb.c_ptr_vars.contains(&dst))
            && fb.var_const_int.get(&rhs_var) != Some(&0)
        {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: TS_PTR_OFFSET,
                },
                span,
            );
        }
        if is_c_or_cpp(fb.language) && matches!(op, "/=" | "%=") {
            fb.emit(
                MapleInst {
                    op: OP_INT_CHECK,
                    aux: INT_CHECK_NONZERO,
                    dst: 28,
                    src1: rhs_var,
                    src2: 0,
                    imm: HAZ_MEM_OOB,
                },
                span,
            );
        }
        let aux = match op {
            "-=" => BIN_SUB,
            "*=" => BIN_MUL,
            "/=" => BIN_DIV,
            _ => BIN_MOD,
        };
        fb.emit(
            MapleInst {
                op: OP_CONST_BINOP,
                aux,
                dst,
                src1: dst,
                src2: rhs_var,
                imm: 0,
            },
            span,
        );
    } else {
        // C/C++ CWE-401 overwrite leak & ownership transfer:
        // - If overwriting a local `heap_alloc_vars` pointer `p` with an unrelated RHS (not referencing `p`),
        //   check if the previous allocation is still un-freed (`TS_ALLOCATED`).
        // - If aliasing `q = p` (or storing into a global `g = p`), clear `TS_ALLOCATED` on `rhs_var`
        //   so only the new owner `q` is tracked (or escaped if global).
        if is_c_or_cpp(fb.language) {
            let norm_lhs = normalize_var_name(fb.language, var_name);
            let is_global_lhs = fb.file_ctx.file_global_vars.contains(&norm_lhs)
                && !fb.var_types.contains_key(&norm_lhs)
                && !fb.param_names.iter().any(|p| p == &norm_lhs);
            if fb.heap_alloc_vars.contains(&dst)
                && rhs_var != dst
                && !rhs_text.contains(var_name)
                && !matches!(rhs_text, "NULL" | "nullptr" | "0")
            {
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CHECK,
                        dst: 29,
                        src1: dst,
                        src2: 0,
                        imm: TS_ALLOCATED,
                    },
                    span,
                );
            }
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: rhs_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, rhs_var);
            if fb.heap_alloc_vars.contains(&rhs_var) && rhs_var != dst {
                // Ownership transferred to `dst` (or escaped to global) — clear `rhs_var` AFTER copy!
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst: rhs_var,
                        src1: 0,
                        src2: 0,
                        imm: TS_ALLOCATED,
                    },
                    span,
                );
            }
            if is_global_lhs {
                fb.heap_alloc_vars.remove(&dst);
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst,
                        src1: 0,
                        src2: 0,
                        imm: TS_ALLOCATED,
                    },
                    span,
                );
            }
            // Explicitly clear `TS_FREED | TS_PTR_OFFSET` when reassigning a pointer to a fresh value
            // (`p = NULL;`, `p = malloc(...);`, `p = &x;`, `p = buf;`).
            if matches!(rhs_text, "NULL" | "nullptr" | "0")
                || rhs_text.starts_with('&')
                || rhs_text.starts_with("new ")
                || fb.stack_array_vars.contains(&rhs_var)
                || fb.var_buf_cap.contains_key(&rhs_var)
                || fb.maybe_null_vars.contains(&rhs_var)
            {
                let mut clear_ts = TS_FREED | TS_PTR_OFFSET;
                if matches!(rhs_text, "NULL" | "nullptr" | "0")
                    || rhs_text.starts_with('&')
                    || fb.stack_array_vars.contains(&rhs_var)
                {
                    clear_ts |= TS_ALLOCATED;
                }
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst,
                        src1: 0,
                        src2: 0,
                        imm: clear_ts,
                    },
                    span,
                );
            }
        } else {
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: rhs_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, rhs_var);
            // Replay dict-literal key entries onto `dst` so key-sensitive `OP_LOAD_KEY(dst, k)`
            // sees entries stored on the temporary created by `lower_dict_literal`!
            if let Some(entries) = fb.var_dict_entries.get(&rhs_var).cloned() {
                for (k, val_v) in entries {
                    fb.emit(
                        MapleInst {
                            op: OP_STORE_KEY,
                            aux: 1,
                            dst,
                            src1: 0,
                            src2: val_v,
                            imm: fnv1a_56(k.as_bytes()),
                        },
                        span,
                    );
                }
            }
        }
        // Copy-alias narrowing (Challenger 4.3): record exact `dst -> rhs` alias for simple
        // identifier copies (`copy = x`) across ALL languages including C/C++, invalidated above
        // on ANY write/mutation to either variable!
        if op == "=" && rhs_var != dst && is_simple_ident(rhs_text.trim().trim_start_matches('$')) {
            let root = fb
                .copy_alias_parent
                .get(&rhs_var)
                .copied()
                .unwrap_or(rhs_var);
            if root != dst {
                fb.copy_alias_parent.insert(dst, root);
            }
        }
    }
    dst
}

pub(super) fn lower_container_target(
    fb: &mut FnBuilder<'_>,
    obj_node: NodeRef<'_, '_>,
    depth: u32,
) -> u16 {
    let txt = node_text(obj_node).trim();
    if is_simple_ident(txt.trim_start_matches('$')) {
        fb.get_or_alloc_var(txt)
    } else {
        lower_expr(fb, obj_node, depth)
    }
}

pub(super) fn is_clean_const_var(fb: &FnBuilder<'_>, v: u16, raw_txt: &str) -> bool {
    if fb.var_source_mask.get(&v).copied().unwrap_or(0) != 0
        || fb.var_param_origin.contains_key(&v)
        || (fb.var_str_flags.get(&v).copied().unwrap_or(0) & STR_FLAG_DYNAMIC) != 0
    {
        return false;
    }
    if fb.var_const_str.contains_key(&v) || fb.var_const_int.contains_key(&v) {
        return true;
    }
    let t = raw_txt.trim();
    !t.is_empty()
        && (is_const_literal_text(t)
            || matches!(
                t.to_ascii_lowercase().as_str(),
                "true" | "false" | "null" | "none" | "nil" | "undefined"
            ))
}

pub(super) fn emit_store_key_node(
    fb: &mut FnBuilder<'_>,
    obj_var: u16,
    key_node: NodeRef<'_, '_>,
    val_var: u16,
    span: (u32, u32),
    depth: u32,
) {
    if !is_clean_const_var(fb, val_var, "") {
        fb.const_value_maps.remove(&obj_var);
    }
    if let Some(static_key) = extract_static_key_bytes(key_node) {
        let hash = fnv1a_56(static_key.as_bytes());
        fb.emit(
            MapleInst {
                op: OP_STORE_KEY,
                aux: 1,
                dst: obj_var,
                src1: 0,
                src2: val_var,
                imm: hash,
            },
            span,
        );
    } else {
        let key_var = lower_expr(fb, key_node, depth);
        fb.emit(
            MapleInst {
                op: OP_STORE_KEY,
                aux: 0,
                dst: obj_var,
                src1: key_var,
                src2: val_var,
                imm: 0,
            },
            span,
        );
    }
}

pub(super) fn emit_load_key_node(
    fb: &mut FnBuilder<'_>,
    obj_var: u16,
    key_node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let dst = fb.alloc_tmp();
    if let Some(static_key) = extract_static_key_bytes(key_node) {
        let hash = fnv1a_56(static_key.as_bytes());
        fb.emit(
            MapleInst {
                op: OP_LOAD_KEY,
                aux: 1,
                dst,
                src1: obj_var,
                src2: 0,
                imm: hash,
            },
            span,
        );
    } else {
        let key_var = lower_expr(fb, key_node, depth);
        fb.emit(
            MapleInst {
                op: OP_LOAD_KEY,
                aux: 0,
                dst,
                src1: obj_var,
                src2: key_var,
                imm: 0,
            },
            span,
        );
    }
    dst
}

/// Detects `PHP_SAPI === 'cli'` / `php_sapi_name() === 'cli'` (returns `Some(true)`)
/// or `PHP_SAPI !== 'cli'` / `php_sapi_name() !== 'cli'` (returns `Some(false)`).
fn detect_php_sapi_cli_condition(cond: NodeRef<'_, '_>) -> Option<bool> {
    let u = unwrap_transparent_expr(cond);
    let kids: Vec<_> = u
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    if kids.len() != 3 {
        return None;
    }
    let op = node_text(kids[1]).trim();
    if !matches!(op, "==" | "===" | "!=" | "!==") {
        return None;
    }
    let l = node_text(kids[0]).trim();
    let r = node_text(kids[2]).trim();
    let is_sapi = |s: &str| {
        let sl = s.trim_start_matches('\\').to_ascii_lowercase();
        sl == "php_sapi" || sl == "php_sapi_name()"
    };
    let is_cli_lit =
        |s: &str| is_quoted_string_literal_text(s) && unquote_string(s).eq_ignore_ascii_case("cli");
    if (is_sapi(l) && is_cli_lit(r)) || (is_cli_lit(l) && is_sapi(r)) {
        return Some(matches!(op, "==" | "==="));
    }
    None
}

/// Clears `BIT_HTTP_*` on all currently-known HTTP-tainted variables on the `PHP_SAPI === 'cli'`
/// branch while preserving CLI `$argv`, env vars, and file inputs (`BIT_CLI_ARG | BIT_ENV_VAR | BIT_FILE_INPUT`).
fn emit_php_cli_clear_http_taint(fb: &mut FnBuilder<'_>, span: (u32, u32)) {
    let http_bits = maple_abi::BIT_HTTP_PARAM
        | maple_abi::BIT_HTTP_BODY
        | maple_abi::BIT_HTTP_HEADER
        | maple_abi::BIT_HTTP_COOKIE;
    let non_http_sources = maple_abi::ALL_SOURCE_BITS & !http_bits;
    let http_vars: Vec<(u16, u64)> = fb
        .var_source_mask
        .iter()
        .filter(|(_, m)| (**m & http_bits) != 0)
        .map(|(&v, &m)| (v, m))
        .collect();
    for (v, m) in http_vars {
        // SOUNDNESS (Red-Team 11): If `v` also carries ANY non-HTTP source (e.g. `BIT_CLI_ARG`,
        // `BIT_ENV_VAR`, `BIT_FILE_INPUT`), clear ONLY `http_bits` — NEVER `ALL_INJECTION_HAZ`!
        let clear = if (m & non_http_sources) != 0 {
            http_bits
        } else {
            http_bits | ALL_INJECTION_HAZ
        };
        fb.emit(
            MapleInst {
                op: OP_GUARD_SANITIZE,
                aux: 0,
                dst: v,
                src1: v,
                src2: 0,
                imm: clear,
            },
            span,
        );
    }
}
