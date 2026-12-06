//! Shared CST decomposition, string/format parsing, type normalization, and class-field prescan utilities.

use super::*;

// -----------------------------------------------------------------------------
// CST Decomposition & Utility Helpers
// -----------------------------------------------------------------------------

pub(super) struct CallParts<'t, 'g> {
    pub(super) callee_raw: String,
    pub(super) args: Vec<NodeRef<'t, 'g>>,
    /// Compound receiver expression (call, `new`, subscript, parenthesized, or chained member
    /// access) that must be lowered BEFORE evaluating the outer call!
    pub(super) receiver_node: Option<NodeRef<'t, 'g>>,
    /// Direct callable expression being invoked without a member separator (`make_reader(x)()`,
    /// `(lambda: raw)()`).
    pub(super) callee_expr_node: Option<NodeRef<'t, 'g>>,
    /// Comma-separated token slices for Rust `macro_token_group` invocations (e.g. `format!(...)`).
    pub(super) macro_arg_slices: Vec<Vec<NodeRef<'t, 'g>>>,
    /// Trailing Rust turbofish generic type argument (`parse::<f64>()` -> `Some("f64")`).
    pub(super) turbofish_type: Option<String>,
}

/// Strips a trailing Rust turbofish `::<TypeArgs>` from `callee` (e.g.
/// `serde_json::from_slice::<serde_json::Value>` -> `("serde_json::from_slice", Some("serde_json::Value"))`,
/// `data.parse::<f64>` -> `("data.parse", Some("f64"))`).
fn strip_rust_turbofish(raw: &str) -> (&str, Option<String>) {
    let trimmed = raw.trim();
    if !trimmed.ends_with('>') {
        return (trimmed, None);
    }
    let bytes = trimmed.as_bytes();
    let mut depth = 0i32;
    let mut open_idx = None;
    for i in (0..bytes.len()).rev() {
        match bytes[i] {
            b'>' => depth += 1,
            b'<' => {
                depth -= 1;
                if depth == 0 {
                    open_idx = Some(i);
                    break;
                }
            }
            _ => {}
        }
    }
    let Some(open) = open_idx else {
        return (trimmed, None);
    };
    let prefix = trimmed[..open].trim_end();
    let Some(base) = prefix.strip_suffix("::") else {
        return (trimmed, None);
    };
    let base = base.trim_end();
    if base.is_empty() {
        return (trimmed, None);
    }
    let inner = trimmed[open + 1..bytes.len() - 1].trim().to_string();
    (base, Some(inner))
}

pub(super) fn decompose_call<'t, 'g>(mut node: NodeRef<'t, 'g>) -> Option<CallParts<'t, 'g>> {
    // Unwrap Rust postfix `.await` (`[inner, ".", "await"]`) and `?` (`[inner, "?"]`)
    for _ in 0..8 {
        let k: Vec<_> = node
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if k.len() == 3
            && node_text(k[1]).trim() == "."
            && (k[2].kind() == "keyword_await" || node_text(k[2]).trim() == "await")
        {
            node = k[0];
            continue;
        }
        if k.len() == 2 && node_text(k[1]).trim() == "?" {
            node = k[0];
            continue;
        }
        break;
    }

    let kind = node.kind();
    let kids: Vec<_> = node.children().collect();
    if kids.len() < 2 {
        return None;
    }

    // Standard `call_expression` / `statement_call_expression` (TS, Go, C/C++)
    if matches!(kind, "call_expression" | "statement_call_expression") {
        let last = *kids.last().unwrap();
        let (callee_slice, args) = if kids.len() >= 3
            && node_text(last).trim() == ")"
            && let Some(open_idx) = kids.iter().rposition(|k| node_text(*k).trim() == "(")
            && open_idx > 0
        {
            // C++ `call_expression -> [postfix, "(", args?, ")"]`
            let mut a = Vec::new();
            for &mid in &kids[open_idx + 1..kids.len() - 1] {
                a.extend(collect_arg_nodes(mid));
            }
            (&kids[..open_idx], a)
        } else {
            (&kids[..1], collect_arg_nodes(last))
        };
        let callee_raw: String = callee_slice.iter().map(|k| node_text(*k)).collect();
        let callee_raw = callee_raw.trim().to_string();
        let receiver_node = extract_compound_receiver(callee_slice);
        let callee_expr_node = if receiver_node.is_none() {
            extract_direct_callee_expr(callee_slice)
        } else {
            None
        };
        return (!callee_raw.is_empty()).then_some(CallParts {
            callee_raw,
            args,
            receiver_node,
            callee_expr_node,
            macro_arg_slices: Vec::new(),
            turbofish_type: None,
        });
    }

    // Rust `primary_expression` / `statement_primary_expression` macro invocation:
    // `[path, "!", macro_token_group]` (e.g. `format!("SELECT ... {}", x)`)
    if matches!(
        kind,
        "primary_expression" | "statement_primary_expression" | "macro_invocation"
    ) && kids.len() >= 3
        && node_text(kids[1]).trim() == "!"
    {
        let path_txt = node_text(kids[0]).trim();
        if !path_txt.is_empty() {
            let callee_raw = format!("{path_txt}!");
            let group = *kids.last().unwrap();
            let macro_arg_slices = collect_rust_macro_arg_slices(group);
            let args = if macro_arg_slices.is_empty() {
                collect_arg_nodes(group)
            } else {
                Vec::new()
            };
            return Some(CallParts {
                callee_raw,
                args,
                receiver_node: None,
                callee_expr_node: None,
                macro_arg_slices,
                turbofish_type: None,
            });
        }
    }

    // Rust `macro_invocation` (fallback form)
    if kind == "macro_invocation" {
        let raw = node_text(node).trim();
        let open = raw.find('(')?;
        let callee_raw = raw[..open].trim().to_string();
        let args_node = kids.last().copied()?;
        let args = collect_arg_nodes(args_node);
        return Some(CallParts {
            callee_raw,
            args,
            receiver_node: None,
            callee_expr_node: None,
            macro_arg_slices: Vec::new(),
            turbofish_type: None,
        });
    }

    // Java/C#/TS/PHP `new Foo(a, b)` and C# object initializers `new Foo { Prop = val }`
    if matches!(
        kind,
        "object_creation_expression" | "new_expression" | "class_instance_creation_expression"
    ) || (matches!(kind, "primary_expression" | "statement_primary_expression")
        && node_text(kids[0]).trim() == "new")
    {
        let raw = node_text(node).trim();
        let open_opt = raw.find('(').or_else(|| raw.find('{'));
        let open = open_opt?;
        let callee_raw = raw[..open]
            .trim()
            .trim_start_matches("new ")
            .trim()
            .to_string();
        let mut args = Vec::new();
        if let Some(args_node) = kids
            .iter()
            .copied()
            .find(|k| matches!(k.kind(), "arguments" | "argument_list"))
        {
            args.extend(collect_arg_nodes(args_node));
        } else if raw.contains('(')
            && !kids
                .last()
                .is_some_and(|k| node_text(*k).trim().starts_with('{'))
        {
            args.extend(collect_arg_nodes(*kids.last().unwrap()));
        }
        // Collect RHS expressions from C# object initializer `{ Prop = val, ... }`
        if let Some(init_node) = kids
            .iter()
            .copied()
            .find(|k| k.kind().contains("initializer") || node_text(*k).trim().starts_with('{'))
        {
            let mut istack = vec![init_node];
            while let Some(cur) = istack.pop() {
                let ck: Vec<_> = cur
                    .children()
                    .filter(|c| !node_text(*c).trim().is_empty())
                    .collect();
                if ck.len() >= 3 && node_text(ck[1]).trim() == "=" {
                    args.push(ck[2]);
                    continue;
                }
                push_children_rev(&mut istack, cur);
            }
        }
        return (!callee_raw.is_empty()).then_some(CallParts {
            callee_raw,
            args,
            receiver_node: None,
            callee_expr_node: None,
            macro_arg_slices: Vec::new(),
            turbofish_type: None,
        });
    }

    // Postfix calls (Python, Java, C#, Rust, PHP, C/C++):
    // Form A: `[callee..., "(", args?, ")"]`
    // Form B: `[callee..., arguments_node]`
    if matches!(
        kind,
        "postfix"
            | "stmt_postfix"
            | "call_postfix"
            | "soft_stmt_postfix"
            | "postfix_expression"
            | "expr_postfix"
            | "non_qual_postfix"
            | "s_postfix"
            | "s_nq_postfix"
            | "statement_postfix_expression"
            | "condition_postfix_expression"
    ) {
        let last = *kids.last().unwrap();
        if matches!(
            last.kind(),
            "arguments" | "argument_list" | "call_arguments"
        ) {
            let mut callee_slice = &kids[..kids.len() - 1];
            let mut turbofish_type: Option<String> = None;
            // Strip Rust turbofish `["::", type_arguments]` (e.g. `.collect::<String>()`)
            if callee_slice.len() >= 5
                && node_text(callee_slice[callee_slice.len() - 2]).trim() == "::"
                && node_text(callee_slice[callee_slice.len() - 1])
                    .trim()
                    .starts_with('<')
            {
                let tf_txt = node_text(callee_slice[callee_slice.len() - 1]).trim();
                turbofish_type = Some(
                    tf_txt
                        .trim_start_matches('<')
                        .trim_end_matches('>')
                        .trim()
                        .to_string(),
                );
                callee_slice = &callee_slice[..callee_slice.len() - 2];
            }
            let callee_raw_full: String = callee_slice.iter().map(|k| node_text(*k)).collect();
            let (callee_stripped, extra_tf) = strip_rust_turbofish(&callee_raw_full);
            if turbofish_type.is_none() {
                turbofish_type = extra_tf;
            }
            let callee_trimmed = callee_stripped.trim();
            let callee_raw = callee_trimmed
                .strip_prefix("new ")
                .map(str::trim)
                .unwrap_or(callee_trimmed)
                .to_string();
            if !callee_raw.is_empty() {
                let receiver_node = extract_compound_receiver(callee_slice);
                let callee_expr_node = if receiver_node.is_none() {
                    extract_direct_callee_expr(callee_slice)
                } else {
                    None
                };
                return Some(CallParts {
                    callee_raw,
                    args: collect_arg_nodes(last),
                    receiver_node,
                    callee_expr_node,
                    macro_arg_slices: Vec::new(),
                    turbofish_type,
                });
            }
        }
        if kids.len() >= 3
            && node_text(last).trim() == ")"
            && let Some(open_idx) = kids.iter().rposition(|k| node_text(*k).trim() == "(")
            && open_idx > 0
        {
            let callee_slice = &kids[..open_idx];
            let callee_raw_full: String = callee_slice.iter().map(|k| node_text(*k)).collect();
            let (callee_stripped, turbofish_type) = strip_rust_turbofish(&callee_raw_full);
            let callee_trimmed = callee_stripped.trim();
            let callee_raw = callee_trimmed
                .strip_prefix("new ")
                .map(str::trim)
                .unwrap_or(callee_trimmed)
                .to_string();
            if !callee_raw.is_empty() {
                let mut args = Vec::new();
                for &mid in &kids[open_idx + 1..kids.len() - 1] {
                    args.extend(collect_arg_nodes(mid));
                }
                let receiver_node = extract_compound_receiver(callee_slice);
                let callee_expr_node = if receiver_node.is_none() {
                    extract_direct_callee_expr(callee_slice)
                } else {
                    None
                };
                return Some(CallParts {
                    callee_raw,
                    args,
                    receiver_node,
                    callee_expr_node,
                    macro_arg_slices: Vec::new(),
                    turbofish_type,
                });
            }
        }
    }

    None
}

fn extract_direct_callee_expr<'t, 'g>(callee_slice: &[NodeRef<'t, 'g>]) -> Option<NodeRef<'t, 'g>> {
    if callee_slice.len() != 1 {
        return None;
    }
    let u = unwrap_transparent_expr(callee_slice[0]);
    if decompose_call(u).is_some()
        || matches!(
            u.kind(),
            "arrow_function"
                | "lambda_expression"
                | "lambda"
                | "closure_expression"
                | "condition_closure_expression"
                | "function_literal"
                | "func_literal"
        )
    {
        return Some(callee_slice[0]);
    }
    None
}

/// Extracts the compound receiver expression node from a call's callee slice (e.g., `new Random()`
/// in `new Random().nextFloat()`, `cur.execute(sql)` in `cur.execute(sql).fetchall()`,
/// `Command::new("sh").arg("-c")` in `...arg(cmd)`).
fn extract_compound_receiver<'t, 'g>(callee_slice: &[NodeRef<'t, 'g>]) -> Option<NodeRef<'t, 'g>> {
    // Case 1: Flat multi-child callee `[recv_node, ".", method_ident]` (e.g. Java `s_nq_postfix`,
    //         `non_qual_postfix`, Python `postfix`).
    if callee_slice.len() >= 3
        && let Some(sep_idx) = callee_slice
            .iter()
            .rposition(|k| matches!(node_text(*k).trim(), "." | "?." | "->" | "?->" | "::"))
        && sep_idx == 1
    {
        let recv = callee_slice[0];
        if is_compound_receiver_node(recv) {
            return Some(recv);
        }
        return None;
    }

    // Case 2: Single wrapped callee node (e.g. TS `member_expression` / Rust `postfix_expression`
    //         `[recv_postfix, ".", ident]`, Go `selector_expression`).
    if callee_slice.len() == 1 {
        let mut cur = callee_slice[0];
        for _ in 0..16 {
            let kids: Vec<_> = cur
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if kids.len() == 1 {
                cur = kids[0];
                continue;
            }
            let eff_kids = if kids.len() >= 5
                && node_text(kids[kids.len() - 2]).trim() == "::"
                && node_text(kids[kids.len() - 1]).trim().starts_with('<')
            {
                &kids[..kids.len() - 2]
            } else {
                &kids[..]
            };
            if eff_kids.len() >= 3
                && let Some(sep_idx) = eff_kids
                    .iter()
                    .rposition(|k| matches!(node_text(*k).trim(), "." | "?." | "->" | "?->" | "::"))
                && sep_idx == 1
            {
                let recv = eff_kids[0];
                if is_compound_receiver_node(recv) {
                    return Some(recv);
                }
            }
            break;
        }
    }

    None
}

fn is_compound_receiver_node(node: NodeRef<'_, '_>) -> bool {
    let unwrapped = unwrap_transparent_expr(node);
    let kind = unwrapped.kind();
    if matches!(
        kind,
        "call_expression"
            | "statement_call_expression"
            | "object_creation_expression"
            | "new_expression"
            | "class_instance_creation_expression"
            | "arrow_function"
            | "lambda_expression"
            | "closure_expression"
            | "condition_closure_expression"
            | "function_literal"
            | "func_literal"
            | "struct_expression"
            | "string"
            | "string_literal"
            | "formatted_string"
            | "template_string"
            | "additive_expression"
            | "binary_expression"
            | "conditional_expression"
            | "ternary_expression"
            | "cast_expression"
            | "parenthesized_expression"
    ) {
        return true;
    }
    if node_text(node).trim_start().starts_with('(')
        || decompose_call(unwrapped).is_some()
        || decompose_subscript(unwrapped).is_some()
    {
        return true;
    }
    let txt = node_text(unwrapped).trim();
    txt.contains('(') || txt.contains('[')
}

fn collect_rust_macro_arg_slices<'t, 'g>(group: NodeRef<'t, 'g>) -> Vec<Vec<NodeRef<'t, 'g>>> {
    let mut tokens: Vec<NodeRef<'t, 'g>> = Vec::new();
    let mut stack = vec![group];
    while let Some(cur) = stack.pop() {
        let k = cur.kind();
        if k == "macro_token_tree" {
            tokens.push(cur);
            continue;
        }
        let t = node_text(cur).trim();
        if matches!(t, "(" | ")" | "[" | "]" | "{" | "}" | "") && cur.children().next().is_none() {
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    let mut out = Vec::new();
    let mut cur_slice = Vec::new();
    for tok in tokens {
        if node_text(tok).trim() == "," {
            if !cur_slice.is_empty() {
                out.push(std::mem::take(&mut cur_slice));
            }
        } else {
            cur_slice.push(tok);
        }
    }
    if !cur_slice.is_empty() {
        out.push(cur_slice);
    }
    out
}

pub(super) fn lower_macro_arg_slice(
    fb: &mut FnBuilder<'_>,
    slice: &[NodeRef<'_, '_>],
    span: (u32, u32),
    depth: u32,
) -> u16 {
    if slice.is_empty() {
        return fb.emit_unknown_clean(span);
    }
    // Handle `key => val` macro map entries (e.g. `context! { key => val }`):
    // lower ONLY the value slice after `=>`!
    let eff_slice = if let Some(arrow_pos) = slice.iter().position(|n| node_text(*n).trim() == "=>")
        && arrow_pos + 1 < slice.len()
    {
        &slice[arrow_pos + 1..]
    } else {
        slice
    };
    if eff_slice.len() == 1 {
        return lower_expr(fb, eff_slice[0], depth + 1);
    }
    // Fast-path `&x` / `&mut x` simple borrow in macros
    let non_borrow: Vec<NodeRef<'_, '_>> = eff_slice
        .iter()
        .copied()
        .filter(|n| !matches!(node_text(*n).trim(), "&" | "mut" | "ref"))
        .collect();
    if non_borrow.len() == 1 {
        return lower_expr(fb, non_borrow[0], depth + 1);
    }
    let joined: String = eff_slice.iter().map(|n| node_text(*n).trim()).collect();
    if let Some((obj_t, field_n)) = decompose_field_lhs(&joined) {
        let obj_v = fb.get_or_alloc_var(&obj_t);
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_LOAD_KEY,
                aux: 1,
                dst,
                src1: obj_v,
                src2: 0,
                imm: fnv1a_56(field_n.as_bytes()),
            },
            span,
        );
        return dst;
    }
    // For complex Rust expressions inside macros (`format!("/var/app/{}", Path::new(&data).file_name()...)`,
    // `write!(&mut s, "{}", expr)`, etc.), re-parse the exact slice with Ironoak's Rust parser and
    // lower the real CST so sanitizers, combinators, and turbofish work identically inside macros!
    if fb.language == "rust" && depth < 64 {
        let expr_src: String = if !fb.source.is_empty() {
            let start = eff_slice[0].byte_range().start;
            let end = eff_slice[eff_slice.len() - 1].byte_range().end;
            if start < end
                && end <= fb.source.len()
                && fb.source.is_char_boundary(start)
                && fb.source.is_char_boundary(end)
            {
                fb.source[start..end].to_string()
            } else {
                eff_slice
                    .iter()
                    .map(|n| node_text(*n))
                    .collect::<Vec<_>>()
                    .join(" ")
            }
        } else {
            eff_slice
                .iter()
                .map(|n| node_text(*n))
                .collect::<Vec<_>>()
                .join(" ")
        };
        if let Some(parsed_v) = lower_reparsed_rust_macro_expr(fb, &expr_src, depth + 1) {
            return parsed_v;
        }
    }
    let mut acc: Option<u16> = None;
    for &tok in eff_slice {
        let tt = node_text(tok).trim();
        if matches!(
            tt,
            "&" | "mut" | "." | "::" | "(" | ")" | "*" | "ref" | "=>"
        ) {
            continue;
        }
        let v = lower_expr(fb, tok, depth + 1);
        acc = Some(match acc {
            None => v,
            Some(prev) => {
                let tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: tmp,
                        src1: prev,
                        src2: v,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(tmp, prev, v);
                tmp
            }
        });
    }
    acc.unwrap_or_else(|| fb.emit_unknown_clean(span))
}

/// Re-parses a complex Rust expression slice inside a macro token group (`format!`, `write!`, etc.)
/// using a thread-local Ironoak Rust `Parser` and lowers the resulting expression CST directly.
fn lower_reparsed_rust_macro_expr(
    fb: &mut FnBuilder<'_>,
    expr_src: &str,
    depth: u32,
) -> Option<u16> {
    use std::cell::RefCell;
    thread_local! {
        static RUST_MACRO_PARSER: RefCell<Option<ironoak::Parser>> = const { RefCell::new(None) };
    }
    let wrapped = format!("fn __m() {{ {expr_src} }}");
    let tree = RUST_MACRO_PARSER.with(|cell| {
        if let Ok(mut guard) = cell.try_borrow_mut() {
            let parser =
                guard.get_or_insert_with(|| ironoak::Parser::new(ironoak::Language::rust()));
            parser.parse(&wrapped).ok()
        } else {
            let mut parser = ironoak::Parser::new(ironoak::Language::rust());
            parser.parse(&wrapped).ok()
        }
    })?;
    let root = tree.root();
    if root.has_error() {
        return None;
    }
    let block = find_first(root, |n| n.kind() == "block")?;
    let (stmts, tail) = flatten_rust_block_items(block);
    if !stmts.is_empty() {
        return None;
    }
    let expr_node = tail?;
    Some(lower_expr(fb, expr_node, depth + 1))
}

/// Extracts the constant regex pattern string inside a Rust `Regex::new("...")` / `Regex::new(r"...")`
/// call (including inside `LazyLock::new(|| Regex::new(pat).unwrap())` / `Lazy::new(...)`).
pub(super) fn extract_rust_regex_new_pattern(node: NodeRef<'_, '_>) -> Option<String> {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if let Some(parts) = decompose_call(cur) {
            let cl = parts.callee_raw.to_ascii_lowercase();
            if (cl.ends_with("regex::new") || cl.ends_with("regexbuilder::new"))
                && let Some(&a0) = parts.args.first()
            {
                let raw = node_text(a0).trim();
                if is_quoted_string_literal_text(raw) {
                    return Some(unquote_regex_literal_for_lang("rust", raw));
                }
            }
        }
        push_children_rev(&mut stack, cur);
    }
    None
}

/// Returns true if a Rust `Command::new(bin)` executable literal names a command shell interpreter.
pub(super) fn is_rust_shell_binary(bin: &str) -> bool {
    let leaf = bin
        .trim()
        .rsplit(['/', '\\'])
        .next()
        .unwrap_or(bin)
        .to_ascii_lowercase();
    let base = leaf.strip_suffix(".exe").unwrap_or(&leaf);
    matches!(
        base,
        "sh" | "bash"
            | "zsh"
            | "dash"
            | "ksh"
            | "ash"
            | "csh"
            | "tcsh"
            | "fish"
            | "cmd"
            | "powershell"
            | "pwsh"
    )
}

/// Returns true ONLY if `ty` is an exact Rust stdlib `Path` / `PathBuf` type (ignoring leading
/// `&`, `&mut`, lifetimes, and whitespace) — NEVER `String`, `&str`, `Field`, or arbitrary types.
pub(super) fn is_exact_rust_path_type(ty: &str) -> bool {
    let mut t = ty.trim();
    loop {
        if let Some(rest) = t.strip_prefix('&') {
            t = rest.trim_start();
            if t.starts_with('\'') {
                t = t
                    .split_once(char::is_whitespace)
                    .map(|(_, r)| r.trim_start())
                    .unwrap_or("");
            }
            if let Some(m) = t.strip_prefix("mut")
                && m.starts_with(char::is_whitespace)
            {
                t = m.trim_start();
            }
            continue;
        }
        break;
    }
    matches!(
        t,
        "Path"
            | "PathBuf"
            | "std::path::Path"
            | "std::path::PathBuf"
            | "path::Path"
            | "path::PathBuf"
    )
}

pub(super) fn collect_arg_nodes<'t, 'g>(container: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    let mut out = Vec::new();
    let mut stack = vec![container];
    while let Some(cur) = stack.pop() {
        let k = cur.kind();
        let t = node_text(cur).trim();
        if matches!(t, "(" | ")" | "[" | "]" | "{" | "}" | "," | "") {
            continue;
        }
        if matches!(
            k,
            "argument"
                | "call_argument"
                | "expression"
                | "assignment_expression"
                | "var_init"
                | "list_item"
                | "array_entry"
        ) {
            out.push(cur);
            continue;
        }
        if matches!(k, "tuple" | "tuple_expression") && cur.byte_range() == container.byte_range() {
            push_children_rev(&mut stack, cur);
            continue;
        }
        if matches!(
            k,
            "arguments"
                | "arguments_inner"
                | "argument_list"
                | "argument_items"
                | "argument_expression_list"
                | "call_arguments"
                | "expression_list"
                | "token_tree"
                | "list"
                | "array_initializer"
                | "array_init_vals"
                | "array_literal"
                | "array_entries"
                | "initializer_list"
                | "initializer_items"
                | "initializer_item"
                | "initializer_value"
                | "initializer_value_list"
                | "initializer_clause"
                | "tuple_expression_tail"
                | "tuple_expression_elements"
                | "tuple_items"
                | "tuple_suffix"
                | "set_items"
                | "items"
                | "sep_list"
        ) || is_list_spine(k)
        {
            push_children_rev(&mut stack, cur);
            continue;
        }
        // If this is a direct expression child inside `(...)` without an `argument` wrapper:
        out.push(cur);
    }
    out
}

pub(super) fn decompose_subscript<'t, 'g>(
    node: NodeRef<'t, 'g>,
) -> Option<(NodeRef<'t, 'g>, NodeRef<'t, 'g>)> {
    let mut cur = node;
    for _ in 0..48 {
        let kids: Vec<_> = cur
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if kids.len() == 1 {
            cur = kids[0];
            continue;
        }
        // Form A: `[obj, "[", key, "]"]`
        if kids.len() == 4 && node_text(kids[1]).trim() == "[" && node_text(kids[3]).trim() == "]" {
            return Some((kids[0], kids[2]));
        }
        // Form B: `[obj, index_or_subscript_node]` where child starts with `[` and ends with `]`
        if kids.len() == 2 {
            let kt = node_text(kids[1]).trim();
            if kt.starts_with('[') && kt.ends_with(']') {
                let inner_kids: Vec<_> = kids[1]
                    .children()
                    .filter(|c| !node_text(*c).trim().is_empty())
                    .collect();
                if let Some(key) = inner_kids
                    .into_iter()
                    .find(|c| !matches!(node_text(*c).trim(), "[" | "]"))
                {
                    return Some((kids[0], key));
                }
            }
        }
        // Form C: `[..., "[", key, "]"]` (e.g. `obj.field["k"]`)
        if kids.len() >= 4
            && node_text(*kids.last().unwrap()).trim() == "]"
            && node_text(kids[kids.len() - 3]).trim() == "["
        {
            return Some((kids[0], kids[kids.len() - 2]));
        }
        break;
    }
    None
}

pub(super) fn decompose_field_lhs(text: &str) -> Option<(String, String)> {
    let t = text.trim();
    if t.contains('(') || t.contains('[') || t.contains(' ') {
        return None;
    }
    for sep in ["->", "?.", "."] {
        if let Some((obj, field)) = t.rsplit_once(sep) {
            let o = obj.trim();
            let f = field.trim();
            if !o.is_empty() && is_simple_ident(f) && is_simple_ident(o.trim_start_matches('$')) {
                return Some((o.to_string(), f.to_string()));
            }
        }
    }
    None
}

pub(super) fn extract_static_key_bytes(node: NodeRef<'_, '_>) -> Option<String> {
    let t = node_text(node).trim();
    if t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"'))
            || (t.starts_with('\'') && t.ends_with('\''))
            || (t.starts_with('`') && t.ends_with('`')))
    {
        return Some(unquote_string(t));
    }
    if t.parse::<i64>().is_ok() {
        return Some(t.to_string());
    }
    // Ruby symbol `:key`
    if let Some(sym) = t.strip_prefix(':')
        && is_simple_ident(sym)
    {
        return Some(sym.to_string());
    }
    None
}

pub(super) fn extract_braced_interpolations_parts(
    s: &str,
    open: &str,
    close: &str,
) -> Vec<RawInterpPart> {
    let mut parts = Vec::new();
    let mut cur_const = String::new();
    let mut rest = s;
    while let Some(start) = rest.find(open) {
        cur_const.push_str(&rest[..start]);
        let after = &rest[start + open.len()..];
        if let Some(end) = after.find(close) {
            let expr = after[..end].trim();
            let base = expr
                .split(['.', '[', '(', ' ', '!', ':'])
                .next()
                .unwrap_or("")
                .trim();
            if !base.is_empty() && is_simple_ident(base) {
                if !cur_const.is_empty() {
                    parts.push(RawInterpPart::Const(std::mem::take(&mut cur_const)));
                }
                parts.push(RawInterpPart::Expr(base.to_string()));
            } else {
                cur_const.push_str(&rest[start..start + open.len() + end + close.len()]);
            }
            rest = &after[end + close.len()..];
        } else {
            cur_const.push_str(open);
            rest = after;
        }
    }
    cur_const.push_str(rest);
    if !cur_const.is_empty() {
        parts.push(RawInterpPart::Const(cur_const));
    }
    parts
}

pub(super) fn extract_php_interpolations_parts(s: &str) -> Vec<RawInterpPart> {
    let mut parts = Vec::new();
    let mut cur_const = String::new();
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        // Handle `{$var}` / `{$_GET['x']}` / `{$arr[k]}` braced PHP interpolations cleanly
        if bytes[i] == b'{'
            && i + 1 < bytes.len()
            && bytes[i + 1] == b'$'
            && let Some(rel_close) = s[i + 2..].find('}')
        {
            let expr = s[i + 2..i + 2 + rel_close].trim();
            if !expr.is_empty() {
                if !cur_const.is_empty() {
                    parts.push(RawInterpPart::Const(std::mem::take(&mut cur_const)));
                }
                parts.push(RawInterpPart::Expr(expr.to_string()));
                i = i + 2 + rel_close + 1;
                continue;
            }
        }
        if bytes[i] == b'$'
            && i + 1 < bytes.len()
            && (bytes[i + 1].is_ascii_alphabetic() || bytes[i + 1] == b'_')
        {
            let start = i + 1;
            let mut j = start;
            while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                j += 1;
            }
            // Capture optional bracket index e.g. `$_GET['id']`
            if j < bytes.len()
                && bytes[j] == b'['
                && let Some(rel_rb) = s[j + 1..].find(']')
            {
                j = j + 1 + rel_rb + 1;
            }
            if !cur_const.is_empty() {
                parts.push(RawInterpPart::Const(std::mem::take(&mut cur_const)));
            }
            parts.push(RawInterpPart::Expr(s[start..j].to_string()));
            i = j;
        } else if let Some(ch) = s[i..].chars().next() {
            cur_const.push(ch);
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    if !cur_const.is_empty() {
        parts.push(RawInterpPart::Const(cur_const));
    }
    parts
}

pub(super) fn parse_int_or_bool_literal(kind: &str, txt: &str) -> Option<i64> {
    if matches!(txt, "true" | "True") {
        return Some(1);
    }
    if matches!(txt, "false" | "False") {
        return Some(0);
    }
    if matches!(
        kind,
        "integer" | "int" | "number" | "number_literal" | "numeric_lit" | "expr_number"
    ) || (!txt.is_empty() && txt.bytes().all(|b| b.is_ascii_digit() || b == b'_'))
    {
        let cleaned = txt.replace('_', "");
        let cleaned = cleaned.trim_end_matches(['u', 'U', 'l', 'L']);
        if let Some(hex) = cleaned
            .strip_prefix("0x")
            .or_else(|| cleaned.strip_prefix("0X"))
        {
            return i64::from_str_radix(hex, 16).ok();
        }
        return cleaned.parse::<i64>().ok();
    }
    None
}

pub(super) fn is_binary_op(language: &str, op: &str) -> bool {
    matches!(
        op,
        "+" | "-"
            | "*"
            | "/"
            | "%"
            | "=="
            | "==="
            | "!="
            | "!=="
            | "<"
            | "<="
            | ">"
            | ">="
            | "&&"
            | "||"
            | "and"
            | "or"
            | "&"
            | "|"
            | "^"
            | "<<"
            | ">>"
            | "??"
    ) || (op == "." && matches!(language, "php" | "php_only"))
}

pub(super) fn map_binary_op(op: &str) -> Option<u8> {
    match op {
        "+" => Some(BIN_ADD),
        "-" => Some(BIN_SUB),
        "*" => Some(BIN_MUL),
        "/" => Some(BIN_DIV),
        "%" => Some(BIN_MOD),
        "==" | "===" => Some(BIN_EQ),
        "!=" | "!==" => Some(BIN_NE),
        "<" => Some(BIN_LT),
        "<=" => Some(BIN_LE),
        ">" => Some(BIN_GT),
        ">=" => Some(BIN_GE),
        "&&" | "and" | "&" => Some(BIN_AND),
        "||" | "or" | "|" => Some(BIN_OR),
        "^" => Some(BIN_XOR),
        _ => None,
    }
}

pub(crate) fn split_callee(callee: &str) -> (Option<String>, String) {
    let (trimmed, _) = strip_rust_turbofish(callee);
    let bytes = trimmed.as_bytes();
    let mut depth = 0i32;
    let mut in_quote: Option<u8> = None;
    let mut best: Option<(usize, usize)> = None;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = in_quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                in_quote = None;
            }
            i += 1;
            continue;
        }
        if depth == 0
            && i + 2 < bytes.len()
            && b == b'?'
            && bytes[i + 1] == b'-'
            && bytes[i + 2] == b'>'
        {
            best = Some((i, 3));
            i += 3;
            continue;
        }
        if depth == 0
            && i + 1 < bytes.len()
            && matches!(
                (b, bytes[i + 1]),
                (b':', b':') | (b'-', b'>') | (b'?', b'.')
            )
        {
            // Skip Rust turbofish `::<TypeArgs>` — NOT a member/path separator!
            if b == b':' && bytes[i + 1] == b':' {
                let mut k = i + 2;
                while k < bytes.len() && bytes[k].is_ascii_whitespace() {
                    k += 1;
                }
                if k < bytes.len() && bytes[k] == b'<' {
                    i += 2;
                    continue;
                }
            }
            best = Some((i, 2));
            i += 2;
            continue;
        }
        match b {
            b'"' | b'\'' | b'`' => in_quote = Some(b),
            b'(' | b'[' | b'<' => depth += 1,
            b')' | b']' | b'>' => depth = (depth - 1).max(0),
            b'.' | b'\\' if depth == 0 => best = Some((i, 1)),
            _ => {}
        }
        i += 1;
    }
    if let Some((pos, sep_len)) = best {
        let recv = trimmed[..pos].trim();
        let leaf = trimmed[pos + sep_len..].trim();
        if !leaf.is_empty() {
            return (
                (!recv.is_empty()).then(|| recv.to_string()),
                leaf.to_string(),
            );
        }
    }
    (None, trimmed.to_string())
}

pub(super) fn normalize_var_name(language: &str, raw: &str) -> String {
    let t = raw.trim();
    if matches!(language, "php" | "php_only" | "bash") {
        t.trim_start_matches('$').to_string()
    } else if language == "rust" {
        t.strip_prefix("mut ")
            .map(str::trim)
            .unwrap_or(t)
            .to_string()
    } else {
        t.to_string()
    }
}

pub(super) fn is_simple_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

pub(super) fn is_const_literal_text(s: &str) -> bool {
    let t = s.trim();
    (t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"')) || (t.starts_with('\'') && t.ends_with('\''))))
        || t.parse::<i64>().is_ok()
        || matches!(
            t,
            "true" | "false" | "True" | "False" | "null" | "None" | "nil"
        )
}

pub(super) fn node_text<'t>(node: NodeRef<'t, '_>) -> &'t str {
    std::str::from_utf8(node.text()).unwrap_or("")
}

pub(super) fn node_span(node: NodeRef<'_, '_>) -> (u32, u32) {
    let r = node.byte_range();
    (r.start as u32, r.end as u32)
}

pub(super) fn push_children_rev<'t, 'g>(stack: &mut Vec<NodeRef<'t, 'g>>, node: NodeRef<'t, 'g>) {
    let mut kids: Vec<_> = node.children().collect();
    kids.reverse();
    stack.extend(kids);
}

pub(super) fn child_of_kind<'t, 'g>(node: NodeRef<'t, 'g>, kind: &str) -> Option<NodeRef<'t, 'g>> {
    node.children().find(|c| c.kind() == kind)
}

pub(super) fn find_first<'t, 'g>(
    node: NodeRef<'t, 'g>,
    pred: impl Fn(NodeRef<'t, 'g>) -> bool,
) -> Option<NodeRef<'t, 'g>> {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if pred(cur) {
            return Some(cur);
        }
        push_children_rev(&mut stack, cur);
    }
    None
}

pub(super) fn collect_identifiers_vec(node: NodeRef<'_, '_>) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let kind = cur.kind();
        if is_string_kind(kind) {
            continue;
        }
        if is_ident_kind(kind) {
            let t = node_text(cur).trim();
            if !t.is_empty() && !out.iter().any(|s| s == t) {
                out.push(t.to_string());
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    out
}

pub(super) fn is_ident_node(node: NodeRef<'_, '_>) -> bool {
    is_ident_kind(node.kind())
}

pub(super) fn is_ident_kind(kind: &str) -> bool {
    matches!(
        kind,
        "identifier"
            | "ident"
            | "ordinary_identifier"
            | "identifier_token"
            | "expr_identifier"
            | "variable_name"
            | "preprocessor_identifier"
            | "dot_identifier"
            | "keyword_raw"
            | "keyword_default"
            | "keyword_union"
    )
}

pub(super) fn is_string_kind(kind: &str) -> bool {
    matches!(
        kind,
        "string"
            | "formatted_string"
            | "raw_string"
            | "byte_string"
            | "bytes_string"
            | "string_literal"
            | "double_quoted_string"
            | "single_quoted_string"
            | "template_string"
            | "quoted_template"
            | "expr_string"
            | "raw_string_literal"
            | "multiline_string_literal"
            | "single_string"
            | "char"
            | "char_literal"
            | "character_literal"
    )
}

pub(super) fn is_literal_kind(kind: &str) -> bool {
    is_string_kind(kind)
        || matches!(
            kind,
            "integer"
                | "int"
                | "float"
                | "number"
                | "number_literal"
                | "numeric_lit"
                | "expr_number"
                | "boolean"
                | "bool_lit"
                | "expr_boolean"
                | "true"
                | "false"
                | "keyword_true"
                | "keyword_false"
                | "True"
                | "False"
                | "null"
                | "None"
                | "nil"
        )
}

pub(super) fn first_non_empty_child_text<'t>(node: NodeRef<'t, '_>) -> &'t str {
    node.children()
        .map(node_text)
        .map(str::trim)
        .find(|s| !s.is_empty())
        .unwrap_or("")
}

pub(super) fn is_if_node(node: NodeRef<'_, '_>) -> bool {
    let kind = node.kind();
    if matches!(
        kind,
        "if_statement"
            | "if_expression"
            | "open_if_statement"
            | "matched_if_only"
            | "unmatched_if_statement"
            | "selection_statement"
    ) {
        return true;
    }
    matches!(
        kind,
        "open_statement"
            | "matched_statement"
            | "matched_if_statement"
            | "closed_statement"
            | "simple_statement"
    ) && first_non_empty_child_text(node) == "if"
}

pub(super) fn is_switch_node(node: NodeRef<'_, '_>) -> bool {
    let kind = node.kind();
    if matches!(
        kind,
        "switch_statement"
            | "unmatched_switch_statement"
            | "switch_expression"
            | "match_statement"
            | "match_expression"
            | "case_expression"
    ) {
        return true;
    }
    matches!(
        kind,
        "open_statement" | "matched_statement" | "closed_statement" | "simple_statement"
    ) && matches!(first_non_empty_child_text(node), "switch" | "match")
}

pub(super) fn is_loop_node(node: NodeRef<'_, '_>) -> bool {
    let kind = node.kind();
    if matches!(
        kind,
        "while_statement"
            | "while_expression"
            | "for_statement"
            | "for_expression"
            | "unmatched_for_statement"
            | "foreach_statement"
            | "iteration_statement"
            | "do_statement"
            | "do_while_statement"
            | "loop_expression"
    ) {
        return true;
    }
    if kind == "statement_node"
        && node
            .children()
            .next()
            .is_some_and(|c| c.kind() == "foreach_head")
    {
        return true;
    }
    matches!(
        kind,
        "open_statement" | "matched_statement" | "closed_statement" | "simple_statement"
    ) && matches!(
        first_non_empty_child_text(node),
        "while" | "for" | "do" | "foreach"
    )
}

pub(super) fn is_try_node(node: NodeRef<'_, '_>) -> bool {
    let kind = node.kind();
    if matches!(kind, "try_statement" | "try_expression") {
        return true;
    }
    matches!(
        kind,
        "open_statement" | "matched_statement" | "closed_statement" | "simple_statement"
    ) && first_non_empty_child_text(node) == "try"
}

pub(super) fn is_return_node(node: NodeRef<'_, '_>) -> bool {
    let kind = node.kind();
    if matches!(
        kind,
        "return_statement" | "return_stmt" | "return_expression" | "block_tail_return_expression"
    ) {
        return true;
    }
    if kind == "jump_statement" && node_text(node).trim_start().starts_with("return") {
        return true;
    }
    if matches!(
        kind,
        "simple_statement"
            | "statement"
            | "statement_node"
            | "non_if_statement"
            | "matched_statement"
            | "closed_statement"
            | "open_statement"
    ) {
        return first_non_empty_child_text(node) == "return";
    }
    false
}

pub(super) fn is_block_container(kind: &str) -> bool {
    matches!(
        kind,
        "block"
            | "statement_block"
            | "compound_statement"
            | "suite"
            | "strict_suite"
            | "brace_group"
            | "method_body"
            | "member_body"
            | "block_expression"
            | "unsafe_block_expression"
    )
}

pub(super) fn is_stmt_wrapper_kind(kind: &str) -> bool {
    is_block_container(kind)
        || matches!(
            kind,
            "statements"
                | "statement_list"
                | "statement_sequence"
                | "statements_body"
                | "statements_open"
                | "statements_sep"
                | "statement"
                | "nonempty_statement"
                | "matched_statement"
                | "matched_if_statement"
                | "unconditional_matched_statement"
                | "unmatched_statement"
                | "control_statement"
                | "non_control_statement"
                | "non_if_statement"
                | "block_items"
                | "block_item_list"
                | "simple_statement"
                | "small_statements"
                | "closed_statement"
                | "open_statement"
                | "statement_node"
                | "block_tail"
                | "block_continuation"
                | "bare_match_continuation"
                | "try_resources"
                | "resources"
        )
}

pub(super) fn is_php_echo_node(node: NodeRef<'_, '_>) -> bool {
    let kind = node.kind();
    matches!(kind, "echo_statement" | "short_echo_statement")
        || (matches!(kind, "statement" | "statement_node" | "non_if_statement")
            && first_non_empty_child_text(node) == "echo")
}

pub(super) fn is_py_import_wrapper(node: NodeRef<'_, '_>) -> bool {
    if matches!(node.kind(), "import_statement" | "import_from_statement") {
        return true;
    }
    if node.kind() != "simple_statement" {
        return false;
    }
    let trimmed = node_text(node).trim();
    trimmed.starts_with("import ") || trimmed.starts_with("from ")
}

pub(super) fn flatten_stmt_wrappers<'t, 'g>(root: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if is_stmt_wrapper_kind(cur.kind())
            && !is_return_node(cur)
            && !is_terminating_jump_node(cur)
            && !is_if_node(cur)
            && !is_switch_node(cur)
            && !is_loop_node(cur)
            && !is_try_node(cur)
            && !is_php_echo_node(cur)
            && !is_py_assignment_wrapper(cur)
            && !is_py_import_wrapper(cur)
        {
            push_children_rev(&mut stack, cur);
        } else {
            out.push(cur);
        }
    }
    out
}

pub(super) fn is_list_spine(kind: &str) -> bool {
    matches!(
        kind,
        "items"
            | "statements"
            | "stmt_list"
            | "statement_list"
            | "statement_sequence"
            | "statements_body"
            | "statements_open"
            | "statements_sep"
            | "top_items"
            | "top_level_items"
            | "type_declarations"
            | "class_members"
            | "class_members_body"
            | "class_body"
            | "declaration_list"
            | "namespace_members"
            | "members"
            | "body_items"
            | "block_items"
            | "body_tail"
            | "small_statements"
            | "block_continuation"
            | "bare_match_continuation"
            | "block_item_list"
    )
}

pub(super) fn flatten_spine<'t, 'g>(root: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if is_list_spine(cur.kind()) {
            push_children_rev(&mut stack, cur);
        } else {
            out.push(cur);
        }
    }
    out
}

pub(super) fn is_punct_or_keyword_leaf(node: NodeRef<'_, '_>) -> bool {
    if node.children().next().is_some() {
        return false;
    }
    let t = node_text(node).trim();
    t.is_empty()
        || matches!(
            t,
            "{" | "}" | ";" | ":" | "," | "(" | ")" | "pass" | "break" | "continue"
        )
}

pub(super) fn unquote_string(raw: &str) -> String {
    let orig = raw.trim();
    // C# verbatim raw string (`@"..."`, `$@"..."`, `@$"..."`)
    if let Some(after_at) = orig
        .strip_prefix("@\"")
        .or_else(|| orig.strip_prefix("$@\""))
        .or_else(|| orig.strip_prefix("@$\""))
        && let Some(inner) = after_at.strip_suffix('"')
    {
        return inner.to_string();
    }
    // Rust raw string (`r#"..."#`, `br#"..."#`, `r##"..."##`)
    if let Some(after_r) = orig.strip_prefix("br").or_else(|| orig.strip_prefix('r')) {
        let hashes = after_r.bytes().take_while(|&b| b == b'#').count();
        if hashes > 0 {
            let prefix = format!("{}\"", "#".repeat(hashes));
            let suffix = format!("\"{}", "#".repeat(hashes));
            if let Some(inner) = after_r
                .strip_prefix(&prefix)
                .and_then(|t| t.strip_suffix(&suffix))
            {
                return inner.to_string();
            }
        }
    }
    // Swift extended raw string (`#"..."#`, `##"..."##`, `#"""..."""#`)
    if orig.starts_with('#') {
        let hashes = orig.bytes().take_while(|&b| b == b'#').count();
        let triple_prefix = format!("{}\"\"\"", "#".repeat(hashes));
        let triple_suffix = format!("\"\"\"{}", "#".repeat(hashes));
        if let Some(inner) = orig
            .strip_prefix(&triple_prefix)
            .and_then(|t| t.strip_suffix(&triple_suffix))
        {
            return inner.to_string();
        }
        let prefix = format!("{}\"", "#".repeat(hashes));
        let suffix = format!("\"{}", "#".repeat(hashes));
        if let Some(inner) = orig
            .strip_prefix(&prefix)
            .and_then(|t| t.strip_suffix(&suffix))
        {
            return inner.to_string();
        }
    }
    let after_prefix = orig.trim_start_matches(['b', 'B', 'r', 'R', 'f', 'F', 'u', 'U']);
    if let Some(inner) = after_prefix
        .strip_prefix("\"\"\"")
        .and_then(|t| t.strip_suffix("\"\"\""))
    {
        return inner.to_string();
    }
    if let Some(inner) = after_prefix
        .strip_prefix("'''")
        .and_then(|t| t.strip_suffix("'''"))
    {
        return inner.to_string();
    }
    for q in ['"', '\'', '`'] {
        if let Some(inner) = after_prefix.strip_prefix(q).and_then(|t| t.strip_suffix(q)) {
            return inner.to_string();
        }
    }
    orig.to_string()
}

/// Detects whether a quoted string or regex literal is raw (does not interpret `\X` escapes):
/// Python `r"..."`/`r'...'`/`rb"..."`/`r"""..."""`, Rust `r"..."`/`r#"..."#`, Go backtick `` `...` ``,
/// C# `@"..."`, Kotlin/C# triple-quoted `"""..."""` (ONLY Kotlin & C# — Python/Java/Swift bare
/// `"""..."""` IS escaped!), Swift `#"..."#`/`#"""..."""#`, JS/TS/Ruby `/.../` regex literal.
fn is_raw_string_or_regex_literal(language: &str, raw: &str) -> bool {
    let s = raw.trim();
    if s.starts_with('`') && s.ends_with('`') {
        return true;
    }
    if matches!(language, "kotlin" | "csharp")
        && s.starts_with("\"\"\"")
        && s.ends_with("\"\"\"")
        && s.len() >= 6
    {
        return true;
    }
    if s.starts_with('#') && s.ends_with('#') && s.contains('"') {
        return true;
    }
    if s.starts_with('/') && s.len() >= 2 && s[1..].contains('/') {
        return true;
    }
    if s.starts_with("@\"") || s.starts_with("$@\"") || s.starts_with("@$\"") {
        return true;
    }
    let prefix_end = s.find(|c: char| !c.is_ascii_alphabetic()).unwrap_or(0);
    if prefix_end > 0 {
        let prefix = &s[..prefix_end];
        let rest = &s[prefix_end..];
        if (prefix.contains('r') || prefix.contains('R'))
            && (rest.starts_with('"') || rest.starts_with('\'') || rest.starts_with('#'))
        {
            return true;
        }
    }
    false
}

/// Unquotes a string literal and unescapes non-raw string escapes via
/// `charset::unescape_string_literal` using language-exact raw-literal rules so regex compilation
/// receives the true runtime pattern.
pub(super) fn unquote_regex_literal_for_lang(language: &str, raw: &str) -> String {
    let is_raw = is_raw_string_or_regex_literal(language, raw);
    let mut inner = unquote_string(raw);
    // JLS §3.10.6: Java text blocks (`"""\n..."""`) discard horizontal whitespace and the single
    // mandatory line terminator immediately following the opening `"""`.
    if language == "java" && raw.trim().starts_with("\"\"\"") {
        let trimmed = inner.trim_start_matches([' ', '\t']);
        if let Some(rest) = trimmed
            .strip_prefix("\r\n")
            .or_else(|| trimmed.strip_prefix('\n'))
        {
            inner = rest.to_string();
        }
    }
    charset::unescape_string_literal(&inner, is_raw)
}

pub(super) fn truncate_text(s: &str, max: usize) -> String {
    if s.len() <= max {
        s.to_string()
    } else {
        let mut end = max;
        while end > 0 && !s.is_char_boundary(end) {
            end -= 1;
        }
        format!("{}...", &s[..end])
    }
}

// -----------------------------------------------------------------------------
// General PL Type Tracking, Literal Guards & Secondary Sink Template Classifiers
// -----------------------------------------------------------------------------

pub(super) fn unwrap_transparent_expr<'t, 'g>(mut node: NodeRef<'t, 'g>) -> NodeRef<'t, 'g> {
    for _ in 0..64 {
        let kind = node.kind();
        if is_literal_kind(kind)
            || is_ident_kind(kind)
            || matches!(
                kind,
                "arrow_function"
                    | "lambda_expression"
                    | "closure_expression"
                    | "condition_closure_expression"
                    | "function_literal"
                    | "func_literal"
            )
        {
            break;
        }
        let kids: Vec<_> = node
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if kids.len() == 1 {
            node = kids[0];
            continue;
        }
        if kids.len() == 3 && node_text(kids[0]).trim() == "(" && node_text(kids[2]).trim() == ")" {
            node = kids[1];
            continue;
        }
        if kids.len() == 3
            && node_text(kids[1]).trim() == "."
            && (kids[2].kind() == "keyword_await" || node_text(kids[2]).trim() == "await")
        {
            node = kids[0];
            continue;
        }
        if kids.len() == 2 && node_text(kids[1]).trim() == "?" {
            node = kids[0];
            continue;
        }
        if kids.len() == 2
            && node_text(kids[0]).trim() == "@"
            && matches!(
                kind,
                "unary_expression" | "assignment_unary_expression" | "error_suppression_expression"
            )
        {
            node = kids[1];
            continue;
        }
        if kind == "cast_expression"
            && kids.len() == 7
            && matches!(
                node_text(kids[0]).trim(),
                "static_cast" | "reinterpret_cast" | "const_cast" | "dynamic_cast"
            )
            && node_text(kids[4]).trim() == "("
            && node_text(kids[6]).trim() == ")"
        {
            node = kids[5];
            continue;
        }
        if kids.len() == 3
            && matches!(node_text(kids[1]).trim(), "as" | "satisfies")
            && !matches!(
                kind,
                "import_specifier"
                    | "export_specifier"
                    | "aliased_import"
                    | "with_item"
                    | "except_clause"
                    | "import_as_name"
            )
        {
            node = kids[0];
            continue;
        }
        break;
    }
    node
}

pub(super) fn collect_cpp_init_args<'t, 'g>(init_node: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    let mut out = Vec::new();
    let mut stack: Vec<NodeRef<'t, 'g>> = Vec::new();
    let kids: Vec<_> = init_node
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    for ch in kids.into_iter().rev() {
        let t = node_text(ch).trim();
        if matches!(t, "{" | "}" | "(" | ")" | ",") {
            continue;
        }
        stack.push(ch);
    }
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if matches!(
            ck,
            "initializer_list" | "expression_list" | "argument_list" | "initializer_clause_list"
        ) {
            let sub: Vec<_> = cur
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            for ch in sub.into_iter().rev() {
                let t = node_text(ch).trim();
                if matches!(t, "{" | "}" | "(" | ")" | ",") {
                    continue;
                }
                stack.push(ch);
            }
        } else {
            out.push(cur);
        }
    }
    out
}

/// Classifies a C++ `static_cast<T>(expr)` target type `T`.
/// Returns `Some(charset)` ONLY for non-char scalar numeric types (NEVER `char`/`unsigned char`/
/// `signed char`/`wchar_t`/`char8_t`/`char16_t`/`char32_t`/pointers `*`/references `&`/arrays).
pub(super) fn classify_cpp_scalar_numeric_cast(raw_ty: &str) -> Option<MapleCharSet128> {
    let t = raw_ty.trim();
    if t.is_empty()
        || t.contains(['*', '&', '[', ']', '<', '>', '(', ')', ':']) && !t.starts_with("std::")
    {
        return None;
    }
    if t.contains(['*', '&', '[', ']', '<', '>', '(', ')']) {
        return None;
    }
    let tokens: Vec<String> = t
        .split_whitespace()
        .map(|tok| tok.strip_prefix("std::").unwrap_or(tok).to_string())
        .filter(|tok| !matches!(tok.as_str(), "const" | "volatile"))
        .collect();
    if tokens.is_empty() {
        return None;
    }
    if tokens.iter().any(|tok| {
        matches!(
            tok.as_str(),
            "char" | "wchar_t" | "char8_t" | "char16_t" | "char32_t" | "int8_t" | "uint8_t"
        )
    }) {
        return None;
    }
    let norm = tokens.join(" ");
    match norm.as_str() {
        "bool" => Some(MapleCharSet128::from_bytes(b"01truefals")),
        "float" | "double" | "long double" => {
            Some(MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.eE")))
        }
        "short"
        | "short int"
        | "signed short"
        | "signed short int"
        | "unsigned short"
        | "unsigned short int"
        | "int"
        | "signed"
        | "signed int"
        | "unsigned"
        | "unsigned int"
        | "long"
        | "long int"
        | "signed long"
        | "signed long int"
        | "unsigned long"
        | "unsigned long int"
        | "long long"
        | "long long int"
        | "signed long long"
        | "signed long long int"
        | "unsigned long long"
        | "unsigned long long int"
        | "int16_t"
        | "int32_t"
        | "int64_t"
        | "uint16_t"
        | "uint32_t"
        | "uint64_t"
        | "size_t"
        | "ssize_t"
        | "ptrdiff_t"
        | "intptr_t"
        | "uintptr_t"
        | "intmax_t"
        | "uintmax_t" => Some(MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-"))),
        _ => None,
    }
}

pub(super) fn is_php_known_array_expr(fb: &FnBuilder<'_>, var: u16, expr_text: &str) -> bool {
    if fb.var_list_items.contains_key(&var) || fb.var_dict_entries.contains_key(&var) {
        return true;
    }
    let t = expr_text.trim();
    if t.starts_with('[') || t.to_ascii_lowercase().starts_with("array(") {
        return true;
    }
    if matches!(
        t,
        "$_GET"
            | "$_POST"
            | "$_REQUEST"
            | "$_COOKIE"
            | "$_SERVER"
            | "$_FILES"
            | "$_ENV"
            | "$GLOBALS"
            | "$argv"
    ) {
        return true;
    }
    fb.lookup_var_type(Some(t))
        .is_some_and(|ty| ty.eq_ignore_ascii_case("array"))
}

fn is_php_numeric_literal_text(t: &str) -> bool {
    let s = t.trim().trim_start_matches(['+', '-']);
    if s.is_empty() || s.starts_with(['\'', '"', '$']) {
        return false;
    }
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        return !hex.is_empty() && hex.bytes().all(|b| b.is_ascii_hexdigit() || b == b'_');
    }
    let clean: String = s.chars().filter(|&c| c != '_').collect();
    clean.bytes().any(|b| b.is_ascii_digit()) && clean.parse::<f64>().is_ok()
}

/// Returns true iff a PHP `preg_replace` replacement string contains a PCRE backreference
/// (`\0`..`\9`, `$0`..`$9`, `${0}`..`${99}`), which re-injects matched subject bytes.
pub(super) fn php_preg_replacement_has_backref(repl: &str) -> bool {
    let bytes = repl.as_bytes();
    let mut i = 0;
    while i + 1 < bytes.len() {
        if bytes[i] == b'\\' {
            if bytes[i + 1].is_ascii_digit() {
                return true;
            }
            if bytes[i + 1] == b'\\' && i + 2 < bytes.len() && bytes[i + 2].is_ascii_digit() {
                return true;
            }
            i += 2;
            continue;
        }
        if bytes[i] == b'$' {
            if bytes[i + 1].is_ascii_digit() {
                return true;
            }
            if bytes[i + 1] == b'{' && i + 2 < bytes.len() && bytes[i + 2].is_ascii_digit() {
                return true;
            }
        }
        i += 1;
    }
    false
}

pub(super) fn is_pascal_case_ident(s: &str) -> bool {
    !s.is_empty()
        && s.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
        && s.as_bytes().iter().any(u8::is_ascii_lowercase)
}

/// Returns true iff `val` contains a real HTML opening or closing tag (e.g. `<div>`, `<a href=`,
/// `</span>`, `<!DOCTYPE html>`), rejecting CLI placeholders (`<rdb-file-name>`) and generics (`Array<T>`).
pub(crate) fn contains_real_html_tag(val: &str) -> bool {
    const HTML_TAGS: &[&str] = &[
        "a",
        "abbr",
        "address",
        "area",
        "article",
        "aside",
        "audio",
        "b",
        "base",
        "bdi",
        "bdo",
        "blockquote",
        "body",
        "br",
        "button",
        "canvas",
        "caption",
        "cite",
        "code",
        "col",
        "colgroup",
        "data",
        "datalist",
        "dd",
        "del",
        "details",
        "dfn",
        "dialog",
        "div",
        "dl",
        "dt",
        "em",
        "embed",
        "fieldset",
        "figcaption",
        "figure",
        "footer",
        "form",
        "h1",
        "h2",
        "h3",
        "h4",
        "h5",
        "h6",
        "head",
        "header",
        "hgroup",
        "hr",
        "html",
        "i",
        "iframe",
        "img",
        "input",
        "ins",
        "kbd",
        "label",
        "legend",
        "li",
        "link",
        "main",
        "map",
        "mark",
        "menu",
        "meta",
        "meter",
        "nav",
        "noscript",
        "object",
        "ol",
        "optgroup",
        "option",
        "output",
        "p",
        "param",
        "picture",
        "pre",
        "progress",
        "q",
        "rp",
        "rt",
        "ruby",
        "s",
        "samp",
        "script",
        "search",
        "section",
        "select",
        "slot",
        "small",
        "source",
        "span",
        "strong",
        "style",
        "sub",
        "summary",
        "sup",
        "svg",
        "table",
        "tbody",
        "td",
        "template",
        "textarea",
        "tfoot",
        "th",
        "thead",
        "time",
        "title",
        "tr",
        "track",
        "u",
        "ul",
        "var",
        "video",
        "wbr",
        "!doctype",
    ];
    let bytes = val.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'<' {
            let mut j = i + 1;
            if j < bytes.len() && bytes[j] == b'/' {
                j += 1;
            }
            let start = j;
            if j < bytes.len() && bytes[j] == b'!' {
                j += 1;
            }
            while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'-') {
                j += 1;
            }
            if j > start {
                let tag_end_ok = j == bytes.len()
                    || matches!(bytes[j], b'>' | b'/' | b' ' | b'\t' | b'\r' | b'\n');
                if tag_end_ok {
                    let tag_lower = val[start..j].to_ascii_lowercase();
                    if HTML_TAGS.contains(&tag_lower.as_str()) {
                        return true;
                    }
                }
            }
            i = j;
        } else {
            i += 1;
        }
    }
    false
}

/// Classifies a RAW parameter type annotation for Typed Scalar Primitive Narrowing (Challenger 4.1).
/// Inspects RAW `ptype` BEFORE stripping `*`/`[]`/`&`/`|` (rejecting ALL pointers, arrays, slices,
/// generics, unions, variadics), NEVER narrows `char`/`Character`/`wchar_t`/`rune`/`byte`/`u8`/`i8`,
/// and returns `(charset, is_numeric_scalar)` (`true` ONLY for int/float, NOT bool/UUID).
pub(super) fn classify_typed_scalar_param_charset(
    lang: &str,
    raw_ptype: &str,
    param_name: &str,
) -> Option<(MapleCharSet128, bool)> {
    let mut s = raw_ptype.trim();
    if s.is_empty() {
        return None;
    }
    // Strip leading Java/Kotlin/C# annotations/attributes (`@RequestParam(...)`, `[FromQuery]`)
    loop {
        s = s.trim();
        if s.starts_with('@') {
            let mut idx = 1;
            let b = s.as_bytes();
            while idx < b.len() && (b[idx].is_ascii_alphanumeric() || matches!(b[idx], b'_' | b'.'))
            {
                idx += 1;
            }
            if idx < b.len() && b[idx] == b'(' {
                let mut depth = 0usize;
                while idx < b.len() {
                    if b[idx] == b'(' {
                        depth += 1;
                    } else if b[idx] == b')' {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            idx += 1;
                            break;
                        }
                    }
                    idx += 1;
                }
            }
            s = &s[idx..];
            continue;
        }
        if s.starts_with('[')
            && lang == "csharp"
            && let Some(close) = s.find(']')
        {
            s = &s[close + 1..];
            continue;
        }
        break;
    }
    // Strip default value (`= 0`)
    if let Some((before_eq, _)) = s.split_once('=') {
        s = before_eq.trim();
    }
    // For `name: Type` (Kotlin/Swift/Rust), take the part after `:`
    if matches!(lang, "kotlin" | "swift" | "rust")
        && let Some((_, after_colon)) = s.split_once(':')
    {
        s = after_colon.trim();
    }
    // Remove trailing parameter name if `ptype` holds full declaration (`final int count`, `id int64`)
    if !param_name.is_empty() {
        let stripped_trailing =
            s.strip_suffix(param_name)
                .filter(|prev| {
                    prev.is_empty()
                        || prev.as_bytes().last().is_some_and(|b| {
                            b.is_ascii_whitespace() || matches!(b, b'*' | b'&' | b']')
                        })
                })
                .map(str::trim);
        if let Some(st) = stripped_trailing {
            if !st.is_empty() {
                s = st;
            }
        } else if lang == "go" {
            // Go `id int64` -> strip leading param name(s)
            if let Some(rest) = s.strip_prefix(param_name)
                && rest.starts_with(char::is_whitespace)
            {
                s = rest.trim();
            }
        }
    }
    // CRITICAL CHALLENGER 4.1 SOUNDNESS CHECK on RAW type BEFORE stripping punctuation:
    // Reject ALL pointers (`*`), arrays/slices (`[`, `]`), refs/intersections (`&`), unions (`|`),
    // generics (`<`, `>`), variadics (`...`), tuples (`,`, `(`, `)`).
    if s.contains(['*', '[', ']', '&', '|', '<', '>', ',', '(', ')']) || s.contains("...") {
        return None;
    }
    // Strip leading/trailing nullable marker (`?int`, `Int?`, `int?`, `Int!`) and normalize
    // flat-lowerer spaced dotted type paths (`java . util . UUID` -> `java.util.UUID`).
    let clean_nullable_owned = s
        .trim_start_matches('?')
        .trim_end_matches(['?', '!'])
        .trim()
        .replace(" . ", ".")
        .replace(" .", ".")
        .replace(". ", ".");
    let clean_nullable = clean_nullable_owned.as_str();
    let tokens: Vec<String> = clean_nullable
        .split_whitespace()
        .map(|tok| {
            let t = tok
                .strip_prefix("std::")
                .or_else(|| tok.strip_prefix("java.lang."))
                .or_else(|| tok.strip_prefix("java.math."))
                .or_else(|| tok.strip_prefix("java.util."))
                .or_else(|| tok.strip_prefix("System."))
                .unwrap_or(tok);
            t.trim_start_matches('\\').to_string()
        })
        .filter(|tok| {
            !matches!(
                tok.as_str(),
                "public"
                    | "private"
                    | "protected"
                    | "readonly"
                    | "final"
                    | "const"
                    | "volatile"
                    | "mut"
                    | "var"
                    | "val"
                    | "in"
                    | "out"
                    | "ref"
                    | "inout"
                    | "override"
            )
        })
        .collect();
    if tokens.is_empty() {
        return None;
    }
    // NEVER narrow `char`/`Character`/`wchar_t`/`rune`/`byte`/`u8`/`i8`!
    if tokens.iter().any(|t| {
        matches!(
            t.as_str(),
            "char"
                | "Char"
                | "Character"
                | "wchar_t"
                | "char8_t"
                | "char16_t"
                | "char32_t"
                | "rune"
                | "byte"
                | "Byte"
                | "sbyte"
                | "SByte"
                | "int8_t"
                | "uint8_t"
                | "i8"
                | "u8"
                | "Int8"
                | "UInt8"
        )
    }) {
        return None;
    }
    let norm = tokens.join(" ");
    match norm.as_str() {
        // Exact boolean charset (NOT numeric scalar for PHP `+`!)
        "bool" | "boolean" | "Boolean" | "Bool" => {
            Some((MapleCharSet128::from_bytes(b"01truefalsTRUEFALS"), false))
        }
        // Exact float/decimal charset
        "float" | "double" | "long double" | "float32" | "float64" | "f32" | "f64" | "decimal"
        | "Float" | "Double" | "Decimal" | "BigDecimal" | "CGFloat" | "Float32" | "Float64" => {
            Some((
                MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.eE")),
                true,
            ))
        }
        // Exact UUID / Guid charset (SOUNDNESS Red-Team 10: restrict bare `UUID`/`Guid` to
        // `java`/`csharp` or stdlib-qualified `java.util.UUID`/`System.Guid`/`Foundation.UUID`!)
        "UUID" if lang == "java" || clean_nullable.contains("java.util.UUID") => Some((
            MapleCharSet128::hex().union(MapleCharSet128::from_bytes(b"-")),
            false,
        )),
        "Foundation.UUID" if lang == "swift" => Some((
            MapleCharSet128::hex().union(MapleCharSet128::from_bytes(b"-")),
            false,
        )),
        "Guid" if lang == "csharp" || clean_nullable.contains("System.Guid") => Some((
            MapleCharSet128::hex().union(MapleCharSet128::from_bytes(b"-")),
            false,
        )),
        // Exact integer charset
        "int"
        | "integer"
        | "Integer"
        | "Int"
        | "short"
        | "Short"
        | "short int"
        | "signed short"
        | "signed short int"
        | "unsigned short"
        | "unsigned short int"
        | "signed"
        | "signed int"
        | "unsigned"
        | "unsigned int"
        | "long"
        | "Long"
        | "long int"
        | "signed long"
        | "signed long int"
        | "unsigned long"
        | "unsigned long int"
        | "long long"
        | "long long int"
        | "signed long long"
        | "signed long long int"
        | "unsigned long long"
        | "unsigned long long int"
        | "uint"
        | "UInt"
        | "ushort"
        | "UShort"
        | "ulong"
        | "ULong"
        | "int16"
        | "int32"
        | "int64"
        | "uint16"
        | "uint32"
        | "uint64"
        | "uintptr"
        | "Int16"
        | "Int32"
        | "Int64"
        | "UInt16"
        | "UInt32"
        | "UInt64"
        | "i16"
        | "i32"
        | "i64"
        | "i128"
        | "isize"
        | "u16"
        | "u32"
        | "u64"
        | "u128"
        | "usize"
        | "int16_t"
        | "int32_t"
        | "int64_t"
        | "uint16_t"
        | "uint32_t"
        | "uint64_t"
        | "size_t"
        | "ssize_t"
        | "ptrdiff_t"
        | "intptr_t"
        | "uintptr_t"
        | "intmax_t"
        | "uintmax_t"
        | "BigInteger"
        | "BigInt" => Some((
            MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-")),
            true,
        )),
        _ => None,
    }
}

/// Returns true iff a single-parameter JS/TS function `(ctx)` accesses Koa HTTP properties on `ctx`
/// (`ctx.request.*`, `ctx.query`, `ctx.params`, `ctx.body =`, `ctx.cookies`, `ctx.redirect(`),
/// gating Koa single-param entrypoint promotion strictly on genuine HTTP context usage.
pub(super) fn is_koa_ctx_handler(param_name: &str, body_text: &str) -> bool {
    let p = param_name.trim();
    if p.is_empty() || !is_simple_ident(p) {
        return false;
    }
    let has_member_access = |prop: &str, allow_call: bool| -> bool {
        let needle = format!("{p}.{prop}");
        let mut start = 0;
        while let Some(rel) = body_text[start..].find(&needle) {
            let pos = start + rel;
            let before_ok = pos == 0
                || !body_text.as_bytes()[pos - 1].is_ascii_alphanumeric()
                    && body_text.as_bytes()[pos - 1] != b'_';
            let after = pos + needle.len();
            let next_b = body_text.as_bytes().get(after).copied();
            let after_ok = if allow_call {
                next_b == Some(b'(')
            } else {
                matches!(
                    next_b,
                    None | Some(
                        b'.' | b'['
                            | b' '
                            | b'\t'
                            | b'\r'
                            | b'\n'
                            | b';'
                            | b','
                            | b')'
                            | b'}'
                            | b'='
                    )
                )
            };
            if before_ok && after_ok {
                return true;
            }
            start = pos + 1;
        }
        false
    };
    // SOUNDNESS (Red-Team 11): ALWAYS enforce word boundaries before `{p}` (never match `data.body`
    // or `data.request.url` when parameter name is `a`!).
    if has_member_access("request", false)
        || has_member_access("query", false)
        || has_member_access("params", false)
        || has_member_access("cookies", false)
        || has_member_access("redirect", true)
    {
        return true;
    }
    // Check `ctx.body =` (assignment, NOT `==` / `===`), with strict word boundary before `{p}`
    let body_needle = format!("{p}.body");
    let mut start = 0;
    while let Some(rel) = body_text[start..].find(&body_needle) {
        let pos = start + rel;
        let before_ok = pos == 0
            || (!body_text.as_bytes()[pos - 1].is_ascii_alphanumeric()
                && body_text.as_bytes()[pos - 1] != b'_');
        let after = pos + body_needle.len();
        let rest = body_text[after..].trim_start();
        if before_ok && rest.starts_with('=') && !rest.starts_with("==") {
            return true;
        }
        start = pos + 1;
    }
    false
}

/// Returns true iff a PHP constructor parameter type/modifier prefix contains a PHP 8
/// Constructor Property Promotion visibility or readonly keyword.
pub(super) fn is_php_promoted_param_type(ptype: &str) -> bool {
    ptype.split_whitespace().any(|tok| {
        matches!(
            tok.to_ascii_lowercase().as_str(),
            "public" | "protected" | "private" | "readonly"
        )
    })
}

/// Extracts a static Ruby hash key from `:sym`, `"str"`, `'str'`, or bare identifier `key`.
pub(super) fn extract_ruby_static_key_from_text(raw: &str) -> Option<String> {
    let t = raw.trim();
    if t.is_empty() {
        return None;
    }
    if is_quoted_string_literal_text(t) {
        return Some(unquote_string(t));
    }
    if let Some(sym) = t.strip_prefix(':') {
        let s = sym.trim();
        if is_simple_ident(s) {
            return Some(s.to_string());
        }
    }
    if is_simple_ident(t) {
        return Some(t.to_string());
    }
    None
}

pub(super) fn is_php_proven_numeric_scalar(fb: &FnBuilder<'_>, var: u16, expr_text: &str) -> bool {
    if is_php_known_array_expr(fb, var, expr_text) {
        return false;
    }
    if fb.var_const_int.contains_key(&var) || fb.var_numeric_scalar.contains(&var) {
        return true;
    }
    if is_php_numeric_literal_text(expr_text) {
        return true;
    }
    fb.lookup_var_type(Some(expr_text.trim()))
        .is_some_and(|ty| {
            matches!(
                ty.to_ascii_lowercase().as_str(),
                "int" | "integer" | "float" | "double" | "bool" | "boolean"
            )
        })
}

pub(super) fn normalize_type_name(raw: &str) -> Option<String> {
    let trimmed = raw
        .trim()
        .trim_start_matches('&')
        .trim_start_matches("mut ")
        .trim_start_matches('*')
        .trim_end_matches('?')
        .trim_end_matches('!')
        .trim_end_matches("[]")
        .trim();
    if trimmed.is_empty() {
        return None;
    }
    // Strip generics (`List<String>` -> `List`, `JdbcTemplate<...>` -> `JdbcTemplate`)
    let no_gen = trimmed.split('<').next().unwrap_or(trimmed).trim();
    if matches!(no_gen, "pathlib.Path" | "re.Pattern") {
        return Some(no_gen.to_string());
    }
    let leaf = no_gen
        .rsplit(['.', ':', ' '])
        .find(|s| !s.is_empty())
        .unwrap_or(no_gen)
        .trim();
    if leaf.is_empty()
        || matches!(
            leaf,
            "var"
                | "val"
                | "let"
                | "const"
                | "final"
                | "private"
                | "public"
                | "protected"
                | "static"
                | "auto"
                | "any"
                | "void"
                | "int"
                | "long"
                | "float"
                | "double"
                | "bool"
                | "boolean"
                | "string"
                | "String"
                | "str"
                | "i32"
                | "u32"
                | "usize"
        )
    {
        return None;
    }
    is_simple_ident(leaf).then(|| leaf.to_string())
}

pub(super) fn extract_param_type_name(param_name: &str, raw_param_text: &str) -> Option<String> {
    let t = raw_param_text.trim();
    if t.is_empty() {
        return None;
    }
    // Colon-typed languages (`name: Type` in TS, Python, Rust, Kotlin, Swift)
    if let Some((_, after_colon)) = t.split_once(':') {
        return normalize_type_name(after_colon.split('=').next().unwrap_or(after_colon));
    }
    // Prefix-typed languages (`InitialDirContext idc`, `final HttpServletRequest req`, `r *http.Request`)
    let parts: Vec<&str> = t
        .split_whitespace()
        .filter(|tok| !tok.starts_with('@') && !tok.starts_with('['))
        .collect();
    if parts.len() >= 2 {
        if parts[0] == param_name {
            // Go `r *http.Request`
            return normalize_type_name(parts[1]);
        }
        if *parts.last().unwrap() == param_name {
            return normalize_type_name(parts[parts.len() - 2]);
        }
    }
    normalize_type_name(t)
}

#[inline]
pub(super) fn is_sql_command_ctor(method_lower: &str) -> bool {
    matches!(
        method_lower,
        "sqlcommand"
            | "oledbcommand"
            | "odbccommand"
            | "npgsqlcommand"
            | "mysqlcommand"
            | "sqlitecommand"
    )
}

/// Strips balanced generic angle-bracket arguments (`ILogger<MyClass, Extra>` -> `ILogger`)
/// so whitespace inside generic parameter lists never splits the type token.
fn strip_generic_angle_brackets(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut depth = 0u32;
    for ch in raw.chars() {
        match ch {
            '<' => depth = depth.saturating_add(1),
            '>' => depth = depth.saturating_sub(1),
            _ if depth == 0 => out.push(ch),
            _ => {}
        }
    }
    out
}

/// Returns true if a parameter's declared type is a trusted infrastructure, DB handle,
/// HTTP response sink, logger, or cancellation/context object rather than user data.
pub(super) fn is_trusted_infra_param_type(param_name: &str, raw_param_text: &str) -> bool {
    let t = raw_param_text.trim();
    if t.is_empty() {
        return false;
    }
    let before_default = t.split('=').next().unwrap_or(t).trim();
    let ty_raw: String = if let Some((_, after_colon)) = before_default.split_once(':') {
        strip_generic_angle_brackets(after_colon)
    } else {
        let stripped = strip_generic_angle_brackets(before_default);
        let parts: Vec<&str> = stripped
            .split_whitespace()
            .filter(|tok| !tok.starts_with('@') && !tok.starts_with('['))
            .collect();
        if parts.len() >= 2 {
            if parts[0] == param_name {
                parts[1].to_string()
            } else if *parts.last().unwrap() == param_name {
                parts[parts.len() - 2].to_string()
            } else {
                return false;
            }
        } else if parts.len() == 1 && parts[0] != param_name {
            parts[0].to_string()
        } else {
            return false;
        }
    };

    let mut s = ty_raw.trim();
    loop {
        let next = s
            .trim()
            .trim_start_matches('&')
            .trim_start_matches("mut ")
            .trim_start_matches('*')
            .trim_end_matches('?')
            .trim_end_matches('!')
            .trim_end_matches('*')
            .trim_end_matches('&')
            .trim_end_matches("[]")
            .trim();
        if next == s {
            break;
        }
        s = next;
    }
    if s.is_empty() {
        return false;
    }
    let full_lower = s.to_ascii_lowercase();
    if full_lower == "context.context" {
        return true;
    }
    // Preserve web framework HTTP request context handles (`gin.Context`, `echo.Context`, `fiber.Ctx`).
    if full_lower.contains("gin.context")
        || full_lower.contains("echo.context")
        || full_lower.contains("fiber.ctx")
    {
        return false;
    }
    let leaf = full_lower
        .rsplit(['.', ':', '\\', ' '])
        .find(|seg| !seg.is_empty())
        .unwrap_or(full_lower.as_str())
        .trim_matches(|c| matches!(c, '*' | '&' | '?' | '!'));
    matches!(
        leaf,
        "sqlconnection"
            | "oledbconnection"
            | "npgsqlconnection"
            | "mysqlconnection"
            | "sqliteconnection"
            | "idbconnection"
            | "dbconnection"
            | "dbcontext"
            | "connection"
            | "datasource"
            | "entitymanager"
            | "sessionfactory"
            | "sqlsession"
            | "transaction"
            | "idbtransaction"
            | "httpresponse"
            | "httpservletresponse"
            | "responsewriter"
            | "httpresponsemessage"
            | "logger"
            | "ilogger"
            | "cancellationtoken"
            | "context"
            | "printwriter"
            | "servletoutputstream"
            | "outputstream"
    )
}

pub(super) fn record_typed_decl_into(node: NodeRef<'_, '_>, out: &mut HashMap<String, String>) {
    let ty_node = child_of_kind(node, "unann_type")
        .or_else(|| child_of_kind(node, "type"))
        .or_else(|| child_of_kind(node, "non_tuple_type"))
        .or_else(|| child_of_kind(node, "type_specifier"))
        .or_else(|| child_of_kind(node, "primitive_type"));
    let Some(ty_node) = ty_node else {
        return;
    };
    let Some(clean_ty) = normalize_type_name(node_text(ty_node)) else {
        return;
    };
    if node.kind() == "resource" {
        let kids: Vec<_> = node
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        let eq_pos = kids
            .iter()
            .position(|k| node_text(*k).trim() == "=")
            .unwrap_or(kids.len());
        if let Some(id) = kids[..eq_pos]
            .iter()
            .rev()
            .copied()
            .find(|c| matches!(c.kind(), "ident" | "identifier"))
            .or_else(|| {
                kids[..eq_pos]
                    .iter()
                    .rev()
                    .find_map(|c| find_first(*c, is_ident_node))
            })
        {
            let vname = node_text(id).trim();
            if !vname.is_empty() {
                out.insert(vname.to_string(), clean_ty);
            }
        }
        return;
    }
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if matches!(ck, "var_decl" | "variable_declarator" | "init_declarator") {
            if let Some(id) = find_first(cur, is_ident_node) {
                let vname = node_text(id).trim();
                if !vname.is_empty() {
                    out.insert(vname.to_string(), clean_ty.clone());
                }
            }
            continue;
        }
        if cur.byte_range() == ty_node.byte_range() {
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
}

/// Records C/C++ local declaration metadata (pointer types, unsigned types, and uninitialized
/// scalar/pointer local variables for CWE-761, CWE-835, CWE-253, and CWE-457).
pub(super) fn record_c_local_decl_metadata(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>) {
    let full_txt = node_text(node).trim();
    // Skip `static`, `extern`, `typedef`, `struct`/`union`/`enum` aggregates, and function prototypes.
    if full_txt.starts_with("typedef ")
        || full_txt.starts_with("extern ")
        || full_txt.starts_with("static ")
        || full_txt.contains("struct ")
        || full_txt.contains("union ")
        || full_txt.contains("enum ")
    {
        return;
    }
    let is_unsigned = full_txt.starts_with("unsigned ")
        || full_txt.contains(" unsigned ")
        || full_txt.starts_with("size_t ")
        || full_txt.starts_with("uint8_t ")
        || full_txt.starts_with("uint16_t ")
        || full_txt.starts_with("uint32_t ")
        || full_txt.starts_with("uint64_t ")
        || full_txt.starts_with("uintptr_t ");
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if matches!(ck, "init_declarator" | "unresolved_init_declarator") {
            let dtxt = node_text(cur).trim();
            // C++ `std::regex re("^[a-z]+$");` / `std::regex re("[a-z]+", std::regex::icase);`
            // direct-initialization regex tracking (rejecting `multiline` & dynamic flags!)
            if fb.language == "cpp"
                && !dtxt.contains('=')
                && (full_txt.contains("std::regex") || full_txt.starts_with("regex "))
                && let Some((lhs_name, paren_rest)) = dtxt.split_once('(')
            {
                let vname = lhs_name.trim();
                if is_simple_ident(vname)
                    && let Some((pat, flags_ok)) =
                        extract_inline_cpp_regex_arg(fb.language, &format!("({paren_rest}"))
                {
                    let v = fb.get_or_alloc_var(vname);
                    if flags_ok {
                        if let Some(cs) = charset::compile_anchored_regex_charset_for_lang(
                            &pat,
                            fb.language,
                            true,
                            true,
                        ) {
                            fb.var_regex_charset.insert(v, cs);
                        }
                        if let Some(fcs) = charset::compile_anchored_regex_charset_for_lang(
                            &pat,
                            fb.language,
                            false,
                            false,
                        ) {
                            fb.var_regex_fullmatch_charset.insert(v, fcs);
                        }
                    }
                    if is_redos_pattern(&pat) {
                        fb.redos_regex_vars.insert(v);
                    }
                }
                continue;
            }
            // Skip function prototype declarations like `int helper(int x);`
            if !dtxt.contains('=') && dtxt.contains('(') {
                continue;
            }
            let has_init = dtxt.contains('=');
            let is_array = dtxt.contains('[');
            let is_ptr = dtxt.starts_with('*')
                || dtxt.split('=').next().is_some_and(|lhs| lhs.contains('*'));
            let decl_part = if let Some((lhs, _)) = dtxt.split_once('=') {
                lhs
            } else {
                dtxt
            };
            let id_opt = cur
                .children()
                .next()
                .and_then(|c| find_first(c, is_ident_node))
                .or_else(|| find_first(cur, is_ident_node));
            if let Some(id_node) = id_opt {
                let vname = node_text(id_node).trim();
                if is_simple_ident(vname) && decl_part.contains(vname) {
                    let v = fb.get_or_alloc_var(vname);
                    if is_ptr {
                        fb.c_ptr_vars.insert(v);
                    }
                    if is_unsigned && !is_ptr && !is_array {
                        fb.c_unsigned_vars.insert(v);
                    }
                    if !has_init && !is_array {
                        fb.c_uninit_vars.insert(v);
                    }
                }
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
}

pub(super) fn record_ts_field_member(node: NodeRef<'_, '_>, out: &mut HashMap<String, String>) {
    let mut fname = None;
    let mut ftype = None;
    for ch in node.children() {
        let ck = ch.kind();
        if ck.contains("decorator") || ck.contains("modifier") {
            continue;
        }
        if fname.is_none() && matches!(ck, "identifier" | "identifier_name" | "identifier_token") {
            if let Some(id) = find_first(ch, is_ident_node) {
                fname = Some(node_text(id).trim().to_string());
            }
        } else if ck == "type" || ck == "optional_type" {
            let raw_ty = node_text(ch).trim().trim_start_matches(':').trim();
            ftype = normalize_type_name(raw_ty);
        }
    }
    if let (Some(n), Some(ty)) = (fname, ftype) {
        out.insert(n, ty);
    }
}

pub(super) fn infer_type_from_rhs_text(rhs: &str) -> Option<String> {
    let mut t = rhs.trim();
    if let Some(rest) = t.strip_prefix("await ") {
        t = rest.trim();
    }
    if t.starts_with('(') && t.ends_with(')') && t.len() >= 2 {
        t = t[1..t.len() - 1].trim();
    }
    if t.is_empty() {
        return None;
    }
    // `new Foo(...)`
    if let Some(rest) = t.strip_prefix("new ") {
        let head = rest.split(['(', '<', '{', ' ']).next().unwrap_or("");
        return normalize_type_name(head);
    }
    // `Command::new(...)`, `std::process::Command::new(...)`, Ruby `Wrapper.new(...)`
    if let Some(before) = t.split("::new(").next()
        && t.contains("::new(")
    {
        return normalize_type_name(before);
    }
    if let Some(before) = t.split(".new(").next()
        && t.contains(".new(")
    {
        return normalize_type_name(before);
    }
    if let Some(before) = t.strip_suffix(".new")
        && before
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_uppercase())
    {
        return normalize_type_name(before);
    }
    let lower = t.to_ascii_lowercase();
    if lower.contains("newxpath(") {
        return Some("XPath".to_string());
    }
    if lower.contains("getwriter(") {
        return Some("PrintWriter".to_string());
    }
    if lower.contains("getsession(") {
        return Some("HttpSession".to_string());
    }
    if lower.contains("configparser(") {
        return Some("ConfigParser".to_string());
    }
    if lower.contains("newdocumentbuilder(") {
        return Some("DocumentBuilder".to_string());
    }
    if lower.contains("newsaxparser(") {
        return Some("SAXParser".to_string());
    }
    // Constructor call starting with uppercase identifier: `Process()`, `ProcessBuilder(...)`, `JdbcTemplate(...)`
    if let Some(open) = t.find('(') {
        let callee = t[..open].trim();
        let leaf = callee.rsplit(['.', ':']).next().unwrap_or(callee).trim();
        if leaf.chars().next().is_some_and(|c| c.is_ascii_uppercase()) && is_simple_ident(leaf) {
            return normalize_type_name(leaf);
        }
    }
    None
}

/// Lexically exact check that `s` is a SINGLE self-contained quoted string literal (rejecting
/// concatenated expressions like `"/var/uploads" + user + "/"` or `#"/var"# + u + #"/"#` and
/// overlapping degenerate delimiters like `#"#`).
pub(crate) fn is_quoted_string_literal_text(s: &str) -> bool {
    let t = s.trim();
    // 1. C# verbatim raw string (`@"..."`, `$@"..."`, `@$"..."`): interior `""` is an escaped quote;
    //    any lone `"` before the closing delimiter rejects the literal.
    for prefix in ["@\"", "$@\"", "@$\""] {
        if let Some(rest) = t.strip_prefix(prefix) {
            if rest.is_empty() || !rest.ends_with('"') {
                return false;
            }
            let inner = &rest.as_bytes()[..rest.len() - 1];
            let mut i = 0;
            while i < inner.len() {
                if inner[i] == b'"' {
                    if inner.get(i + 1) == Some(&b'"') {
                        i += 2;
                        continue;
                    }
                    return false;
                }
                i += 1;
            }
            return true;
        }
    }
    // 2. Rust raw string (`r#"..."#`, `br#"..."#`, `rb#"..."#`, `r##"..."##`):
    //    require non-overlapping prefix/suffix and no premature closing delimiter in interior.
    if let Some(after_r) = t
        .strip_prefix("br")
        .or_else(|| t.strip_prefix("rb"))
        .or_else(|| t.strip_prefix('r'))
    {
        let hashes = after_r.bytes().take_while(|&b| b == b'#').count();
        if hashes > 0 {
            let prefix = format!("{}\"", "#".repeat(hashes));
            let suffix = format!("\"{}", "#".repeat(hashes));
            return after_r.len() >= prefix.len() + suffix.len()
                && after_r.starts_with(&prefix)
                && after_r.ends_with(&suffix)
                && !after_r[prefix.len()..after_r.len() - suffix.len()].contains(&suffix);
        }
    }
    // 3. Swift extended raw string (`#"""..."""#`, `#"..."#`, `##"..."##`):
    //    require non-overlapping prefix/suffix and no premature closing delimiter in interior.
    if t.starts_with('#') {
        let hashes = t.bytes().take_while(|&b| b == b'#').count();
        let triple_prefix = format!("{}\"\"\"", "#".repeat(hashes));
        let triple_suffix = format!("\"\"\"{}", "#".repeat(hashes));
        if t.len() >= triple_prefix.len() + triple_suffix.len()
            && t.starts_with(&triple_prefix)
            && t.ends_with(&triple_suffix)
        {
            return !t[triple_prefix.len()..t.len() - triple_suffix.len()].contains(&triple_suffix);
        }
        let prefix = format!("{}\"", "#".repeat(hashes));
        let suffix = format!("\"{}", "#".repeat(hashes));
        return t.len() >= prefix.len() + suffix.len()
            && t.starts_with(&prefix)
            && t.ends_with(&suffix)
            && !t[prefix.len()..t.len() - suffix.len()].contains(&suffix);
    }
    // 4. Optional Python/Rust single-letter prefix (`b`/`r`/`u`) followed by triple or single quotes.
    let prefix_len = t
        .bytes()
        .take_while(|b| matches!(b, b'b' | b'B' | b'r' | b'R' | b'u' | b'U'))
        .count();
    let prefix = &t[..prefix_len];
    let is_raw_prefix = prefix.contains(['r', 'R']);
    let body = &t[prefix_len..];

    // 4a. Triple-quoted strings (`"""..."""` / `'''...'''`): require len >= 6 and no premature
    //     unescaped closing triple-quote in interior.
    for (delim, q) in [("\"\"\"", b'"'), ("'''", b'\'')] {
        if body.starts_with(delim) {
            if body.len() < 6 || !body.ends_with(delim) {
                return false;
            }
            let inner = &body.as_bytes()[3..body.len() - 3];
            let mut i = 0;
            while i < inner.len() {
                if !is_raw_prefix && inner[i] == b'\\' {
                    if i + 1 < inner.len() {
                        i += 2;
                        continue;
                    }
                    return false;
                }
                if i + 2 < inner.len() && inner[i] == q && inner[i + 1] == q && inner[i + 2] == q {
                    return false;
                }
                i += 1;
            }
            return true;
        }
    }

    // 4b. Standard `"..."`, `'...'`, or backtick `` `...` `` (no `${` template interpolation):
    //     walk interior skipping `\.` escapes (when not backtick) and reject any premature unescaped quote!
    if body.len() < 2 {
        return false;
    }
    let b = body.as_bytes();
    let q = b[0];
    if !matches!(q, b'"' | b'\'' | b'`') || b[b.len() - 1] != q {
        return false;
    }
    if q == b'`' {
        if body.contains("${") {
            return false;
        }
        let inner = &b[1..b.len() - 1];
        let mut i = 0;
        while i < inner.len() {
            if inner[i] == b'\\' && inner.get(i + 1) == Some(&b'`') {
                i += 2;
                continue;
            }
            if inner[i] == b'`' {
                return false;
            }
            i += 1;
        }
        return true;
    }
    let inner = &b[1..b.len() - 1];
    let mut i = 0;
    while i < inner.len() {
        if inner[i] == b'\\' {
            if i + 1 < inner.len() {
                i += 2;
                continue;
            }
            return false;
        }
        if inner[i] == q {
            return false;
        }
        i += 1;
    }
    true
}

/// Returns true if an unresolved method call returns a boolean predicate or numeric/size scalar
/// and therefore must NOT propagate receiver taint via sound-by-default receiver-chain copying.
pub(super) fn is_excluded_receiver_chain_method(method_raw: &str, method_lower: &str) -> bool {
    if method_lower.is_empty() || method_lower.ends_with('?') {
        return true;
    }
    let camel_prefix = |p: &str| {
        method_raw.len() > p.len()
            && method_lower.starts_with(p)
            && method_raw.as_bytes()[p.len()].is_ascii_uppercase()
    };
    // Boolean predicates
    if method_lower.starts_with("is_")
        || method_lower.starts_with("has_")
        || method_lower.starts_with("can_")
        || method_lower.starts_with("should_")
        || camel_prefix("is")
        || camel_prefix("has")
        || camel_prefix("can")
        || camel_prefix("should")
        || method_lower.starts_with("starts")
        || method_lower.starts_with("ends")
        || method_lower.starts_with("contains")
        || method_lower.starts_with("equals")
        || method_lower.starts_with("matches")
        || method_lower.starts_with("valid")
        || method_lower.starts_with("check")
        || matches!(method_lower, "empty" | "exists" | "test" | "eq" | "ne")
    {
        return true;
    }
    // Numeric / size / index reducers
    method_lower.starts_with("index")
        || method_lower.starts_with("lastindex")
        || method_lower.starts_with("compare")
        || method_lower.starts_with("codepoint")
        || method_lower.ends_with("_len")
        || method_lower.ends_with("length")
        || method_lower.ends_with("_size")
        || method_lower.ends_with("_count")
        || matches!(
            method_lower,
            "len"
                | "length"
                | "size"
                | "count"
                | "hashcode"
                | "cmp"
                | "ord"
                | "charcodeat"
                | "pos"
                | "find"
                | "search"
                | "min"
                | "max"
                | "capacity"
        )
}

pub(super) fn is_bool_or_zero_one_literal(s: &str) -> bool {
    let t = s.trim();
    matches!(t, "true" | "false" | "True" | "False" | "0" | "1")
}

pub(super) fn is_slice_node(key_node: NodeRef<'_, '_>) -> bool {
    if key_node.kind() == "slice_expression"
        || find_first(key_node, |n| n.kind() == "slice_expression").is_some()
    {
        return true;
    }
    let t = node_text(key_node).trim();
    // Ignore quoted strings (`"a:b"`) and Ruby symbols (`:key`), detect `a:b`, `:b`, `a:`, `::2`
    if t.starts_with('"') || t.starts_with('\'') || t.starts_with('`') {
        return false;
    }
    if let Some(rest) = t.strip_prefix(':')
        && is_simple_ident(rest)
    {
        return false;
    }
    t.contains(':')
}

pub(super) fn is_static_namespace_receiver(recv: &str) -> bool {
    let r = recv.trim();
    if matches!(
        r,
        "String"
            | "Strings"
            | "fmt"
            | "str"
            | "os"
            | "os.path"
            | "path"
            | "filepath"
            | "URLDecoder"
            | "URLEncoder"
            | "Base64"
            | "base64"
            | "JSON"
            | "json"
            | "urllib"
            | "urllib.parse"
            | "Path"
            | "Paths"
            | "PathBuf"
            | "std::path::Path"
            | "Files"
            | "File"
            | "Objects"
            | "Arrays"
            | "Collections"
            | "Buffer"
            | "Encoding"
            | "Convert"
            | "HttpUtility"
            | "WebUtility"
    ) {
        return true;
    }
    // Standard JVM / .NET dotted package / namespace prefixes
    if effects::is_std_package_prefix(r) {
        return true;
    }
    // Single UpperCamelCase class name (e.g. `URLDecoder`, `Base64`, `StringUtils`)
    // or package-qualified UpperCamelCase class name (e.g. `org.apache.commons.StringUtils`)
    if let Some((_, last)) = r.rsplit_once('.')
        && is_simple_ident(last)
        && last.chars().next().is_some_and(|c| c.is_ascii_uppercase())
    {
        return true;
    }
    is_simple_ident(r) && r.chars().next().is_some_and(|c| c.is_ascii_uppercase())
}

pub(super) fn extract_out_param_var(arg_text: &str) -> Option<String> {
    let mut cleaned = arg_text
        .trim()
        .trim_start_matches('&')
        .trim_start_matches('*')
        .trim_start_matches("mut ")
        .trim_start_matches('$')
        .trim();
    // Strip C/C++ buffer-base subscript `&buf[0]` -> `buf` (universal C++03/11/17 string/vector buffer idiom)
    if let Some(base) = cleaned.strip_suffix("[0]") {
        cleaned = base.trim();
    }
    if is_simple_ident(cleaned) {
        Some(cleaned.to_string())
    } else {
        None
    }
}

pub(super) fn looks_like_html_template(tpl: &str) -> bool {
    let lower = tpl.to_ascii_lowercase();
    const HTML_MARKERS: &[&str] = &[
        "<html",
        "<body",
        "<div",
        "<span",
        "<p>",
        "<p ",
        "<h1",
        "<h2",
        "<h3",
        "<h4",
        "<a ",
        "<img",
        "<script",
        "<iframe",
        "<form",
        "<input",
        "<table",
        "<ul",
        "<li",
        "<section",
        "<title",
        "<pre",
        "<strong",
        "<!doctype",
    ];
    HTML_MARKERS.iter().any(|m| lower.contains(m))
}

// -----------------------------------------------------------------------------
// Heap / Class-Field, Type Hierarchy, Callback, Buffer Out-Param & MNET Helpers
// -----------------------------------------------------------------------------

pub(super) fn merge_field_flow(
    map: &mut HashMap<(String, String), FieldFlow>,
    key: (String, String),
    flow: FieldFlow,
) {
    map.entry(key)
        .and_modify(|existing| {
            if existing.from_ctor_param.is_none() {
                existing.from_ctor_param = flow.from_ctor_param;
            }
            existing.source_mask |= flow.source_mask;
        })
        .or_insert(flow);
}

pub(super) fn is_abstract_or_stub_body(language: &str, body: NodeRef<'_, '_>) -> bool {
    let t = node_text(body).trim();
    if t.is_empty() || t == ";" || t == "{}" {
        return true;
    }
    if language == "python" {
        let stripped = t.trim_start_matches(':').trim();
        if matches!(stripped, "pass" | "...") || stripped.starts_with("raise NotImplementedError") {
            return true;
        }
    }
    t.starts_with('{') && t.ends_with('}') && t[1..t.len() - 1].trim().is_empty()
}

pub(super) fn is_non_factory_builtin_type(ty: &str) -> bool {
    matches!(
        ty,
        "String"
            | "str"
            | "Int"
            | "Integer"
            | "Long"
            | "Double"
            | "Float"
            | "Boolean"
            | "Bool"
            | "Object"
            | "Any"
            | "Void"
            | "Unit"
            | "None"
            | "True"
            | "False"
            | "Array"
            | "List"
            | "ArrayList"
            | "LinkedList"
            | "Map"
            | "HashMap"
            | "Set"
            | "HashSet"
            | "Vec"
            | "Option"
            | "Result"
            | "Error"
            | "Exception"
            | "RuntimeException"
            | "Promise"
            | "Future"
    )
}

pub(super) fn record_factory_return_from_expr(fb: &mut FnBuilder<'_>, expr: NodeRef<'_, '_>) {
    let txt = node_text(expr).trim();
    if let Some(ty) = infer_type_from_rhs_text(txt) {
        fb.record_factory_return_type(&ty);
        return;
    }
    let trimmed = txt.trim_start_matches('$');
    if is_simple_ident(trimmed)
        && let Some(ty) = fb.lookup_var_type(Some(txt))
    {
        fb.record_factory_return_type(&ty);
    }
}

pub(super) fn split_php_destruct_slots(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    let mut in_quote: Option<u8> = None;
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = in_quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                in_quote = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'\'' | b'"' => in_quote = Some(b),
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth = (depth - 1).max(0),
            b',' if depth == 0 => {
                parts.push(s[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    let tail = s[start..].trim();
    if !tail.is_empty() || parts.is_empty() {
        parts.push(tail);
    }
    parts
}

pub(super) fn extract_php_assoc_literal_entries<'t, 'g>(
    node: NodeRef<'t, 'g>,
) -> Vec<(String, NodeRef<'t, 'g>)> {
    let mut entries = Vec::new();
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let kids: Vec<_> = cur
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if let Some(sep_pos) = kids.iter().position(|k| node_text(*k).trim() == "=>")
            && sep_pos > 0
            && sep_pos + 1 < kids.len()
        {
            let key_raw = node_text(kids[sep_pos - 1]).trim();
            if is_quoted_string_literal_text(key_raw) {
                entries.push((unquote_string(key_raw), kids[sep_pos + 1]));
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    entries
}

pub(super) fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut angle: i32 = 0;
    let mut paren: i32 = 0;
    let mut bracket: i32 = 0;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '<' => angle += 1,
            '>' => angle = (angle - 1).max(0),
            '(' => paren += 1,
            ')' => paren = (paren - 1).max(0),
            '[' => bracket += 1,
            ']' => bracket = (bracket - 1).max(0),
            ',' if angle == 0 && paren == 0 && bracket == 0 => {
                let piece = s[start..idx].trim();
                if !piece.is_empty() {
                    parts.push(piece);
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        parts.push(tail);
    }
    parts
}

fn clean_parent_type_item(raw: &str) -> Option<String> {
    let mut s = raw.trim();
    for kw in [
        "public ",
        "private ",
        "protected ",
        "virtual ",
        "override ",
        "final ",
        "readonly ",
    ] {
        while let Some(rest) = s.strip_prefix(kw) {
            s = rest.trim_start();
        }
    }
    // Strip constructor args `Base(x)` or generic args `Service<String>`
    let head = s
        .split(['(', '<', '{', ' ', '\t', '\n'])
        .next()
        .unwrap_or("");
    let cleaned = normalize_type_name(head)?;
    if matches!(
        cleaned.as_str(),
        "object" | "Object" | "ABC" | "Protocol" | "Generic" | "Serializable" | "Cloneable"
    ) {
        return None;
    }
    Some(cleaned)
}

fn extract_keyword_parent_list(header: &str, keyword: &str, stop_keywords: &[&str]) -> Vec<String> {
    let mut out = Vec::new();
    let needle = format!(" {keyword} ");
    let Some(pos) = header.find(&needle) else {
        return out;
    };
    let mut rest = &header[pos + needle.len()..];
    for stop in stop_keywords {
        let stop_needle = format!(" {stop} ");
        if let Some(sp) = rest.find(&stop_needle) {
            rest = &rest[..sp];
        }
    }
    for part in split_top_level_commas(rest) {
        if let Some(p) = clean_parent_type_item(part)
            && !out.contains(&p)
        {
            out.push(p);
        }
    }
    out
}

/// Extracts `TypeHierarchy { child, parent }` edges from class/interface/struct/impl headers
/// across Java, TypeScript, JavaScript, Python, Rust, C#, C++, and PHP.
pub(super) fn extract_type_hierarchies(
    language: &str,
    child_name: &str,
    node: NodeRef<'_, '_>,
) -> Vec<TypeHierarchy> {
    let mut out = Vec::new();
    let txt = node_text(node);

    // Rust `impl<T> Trait<T> for ConcreteStruct<T> where ... {`
    if node.kind() == "impl_item" {
        let head = txt.split('{').next().unwrap_or(txt);
        let head = head.split(" where ").next().unwrap_or(head).trim();
        if let Some((left, _right)) = head.split_once(" for ") {
            let mut trait_part = left.trim().trim_start_matches("impl").trim();
            // Skip leading generic parameter list `impl<T, U> Trait for Struct`
            if trait_part.starts_with('<') {
                let mut depth = 0i32;
                let mut end_idx = None;
                for (idx, ch) in trait_part.char_indices() {
                    if ch == '<' {
                        depth += 1;
                    } else if ch == '>' {
                        depth -= 1;
                        if depth == 0 {
                            end_idx = Some(idx + 1);
                            break;
                        }
                    }
                }
                if let Some(ei) = end_idx {
                    trait_part = trait_part[ei..].trim();
                }
            }
            if let Some(parent) = clean_parent_type_item(trait_part)
                && parent != child_name
            {
                out.push(TypeHierarchy {
                    child: child_name.to_string(),
                    parent,
                });
            }
        }
        return out;
    }

    // Python `class Impl(Service, Base):`
    if language == "python" {
        let first_line = txt.lines().next().unwrap_or(txt);
        let head = first_line.split(':').next().unwrap_or(first_line);
        if let Some(open) = head.find('(')
            && let Some(close) = head.rfind(')')
            && close > open
        {
            let bases = &head[open + 1..close];
            for part in split_top_level_commas(bases) {
                if part.contains('=') {
                    continue;
                }
                if let Some(parent) = clean_parent_type_item(part)
                    && parent != child_name
                {
                    out.push(TypeHierarchy {
                        child: child_name.to_string(),
                        parent,
                    });
                }
            }
        }
        return out;
    }

    // Brace-delimited header for Java, TS, JS, PHP, C#, C++
    let header_raw = txt.split('{').next().unwrap_or(txt);
    let header = header_raw.split_whitespace().collect::<Vec<_>>().join(" ");

    if matches!(
        language,
        "java" | "typescript" | "javascript" | "php" | "php_only"
    ) {
        let padded = format!(" {header} ");
        for parent in
            extract_keyword_parent_list(&padded, "extends", &["implements", "permits", "where"])
        {
            if parent != child_name {
                out.push(TypeHierarchy {
                    child: child_name.to_string(),
                    parent,
                });
            }
        }
        for parent in
            extract_keyword_parent_list(&padded, "implements", &["extends", "permits", "where"])
        {
            if parent != child_name && !out.iter().any(|h| h.parent == parent) {
                out.push(TypeHierarchy {
                    child: child_name.to_string(),
                    parent,
                });
            }
        }
        return out;
    }

    // C# / C++ `class Impl : Base, IService`
    if matches!(language, "csharp" | "cpp" | "c") {
        let before_where = header.split(" where ").next().unwrap_or(&header);
        // Find single `:` (not `::`) after the class name
        let bytes = before_where.as_bytes();
        let mut colon_pos = None;
        let mut idx = 0usize;
        while idx < bytes.len() {
            if bytes[idx] == b':' {
                if idx + 1 < bytes.len() && bytes[idx + 1] == b':' {
                    idx += 2;
                    continue;
                }
                colon_pos = Some(idx);
                break;
            }
            idx += 1;
        }
        if let Some(cp) = colon_pos {
            let bases = &before_where[cp + 1..];
            for part in split_top_level_commas(bases) {
                if let Some(parent) = clean_parent_type_item(part)
                    && parent != child_name
                {
                    out.push(TypeHierarchy {
                        child: child_name.to_string(),
                        parent,
                    });
                }
            }
        }
    }

    out
}

/// Pre-scans constructors and setters inside a class node for `this.field = param` / `self.field = param`
/// assignments so peer methods declared BEFORE the constructor still see `class_fields` provenance.
pub(super) fn prescan_class_field_flows(
    language: &str,
    class_name: &str,
    class_node: NodeRef<'_, '_>,
    out: &mut HashMap<(String, String), FieldFlow>,
) {
    let mut stack = vec![class_node];
    while let Some(cur) = stack.pop() {
        if is_function_node(language, cur)
            || (cur.kind() == "class_member"
                && matches!(language, "typescript" | "javascript")
                && find_first(cur, |n| n.kind() == "runtime_parameters").is_some())
        {
            if let Some((fn_name, params, Some(body))) = extract_function_parts(language, cur) {
                let is_ctor = cur.kind() == "constructor_declaration"
                    || matches!(
                        fn_name.as_str(),
                        "constructor" | "__init__" | "__construct" | "initialize" | "init"
                    )
                    || (fn_name == class_name && matches!(language, "java" | "csharp" | "cpp"));
                let is_setter = fn_name.to_ascii_lowercase().starts_with("set");
                if is_ctor || is_setter {
                    let mut param_map: HashMap<String, (u8, u64)> = HashMap::new();
                    let mut p_idx = 0u8;
                    for (pname, ptype) in &params {
                        let norm = normalize_var_name(language, pname);
                        if norm.is_empty() || matches!(norm.as_str(), "self" | "cls" | "this") {
                            continue;
                        }
                        let sm = if catalog::is_request_handle_param(&norm, ptype) {
                            maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ
                        } else {
                            0
                        };
                        param_map.insert(norm.clone(), (p_idx, sm));
                        // PHP 8 Constructor Property Promotion (`__construct(private string $cmd, ...)`):
                        // NEVER forge `BIT_HTTP_PARAM` for plain non-source promoted params!
                        if is_ctor
                            && matches!(language, "php" | "php_only")
                            && is_php_promoted_param_type(ptype)
                        {
                            merge_field_flow(
                                out,
                                (class_name.to_string(), norm),
                                FieldFlow {
                                    from_ctor_param: Some(p_idx),
                                    source_mask: sm,
                                },
                            );
                        }
                        p_idx = p_idx.saturating_add(1);
                    }
                    let mut bstack = vec![body];
                    while let Some(bn) = bstack.pop() {
                        let bk = bn.kind();
                        if matches!(
                            bk,
                            "assignment"
                                | "assignment_expression"
                                | "statement_assignment"
                                | "statement_assignment_expression"
                                | "s_assign"
                                | "assigned_operand"
                                | "assignment_statement"
                        ) {
                            let bt = node_text(bn);
                            if let Some((lhs_raw, rhs_raw)) = bt.split_once('=')
                                && !rhs_raw.starts_with('=')
                                && let Some((obj_t, field_n)) = decompose_field_lhs(
                                    lhs_raw
                                        .trim()
                                        .split('[')
                                        .next()
                                        .unwrap_or(lhs_raw.trim())
                                        .trim(),
                                )
                                && matches!(obj_t.as_str(), "self" | "this" | "$this")
                            {
                                let rhs_clean = rhs_raw.trim().trim_end_matches(';').trim();
                                let rhs_norm = normalize_var_name(language, rhs_clean);
                                if let Some(&(pi, sm)) = param_map.get(&rhs_norm) {
                                    merge_field_flow(
                                        out,
                                        (class_name.to_string(), field_n),
                                        FieldFlow {
                                            from_ctor_param: Some(pi),
                                            source_mask: sm,
                                        },
                                    );
                                } else if let Some(direct_sm) = catalog::classify_source_expr(
                                    language, rhs_clean,
                                )
                                .or_else(|| {
                                    bn.children().find_map(decompose_call).and_then(|parts| {
                                        let (ro, m) = split_callee(&parts.callee_raw);
                                        catalog::classify_source_call(
                                            language,
                                            &parts.callee_raw,
                                            ro.as_deref(),
                                            &m,
                                        )
                                    })
                                }) {
                                    merge_field_flow(
                                        out,
                                        (class_name.to_string(), field_n),
                                        FieldFlow {
                                            from_ctor_param: None,
                                            source_mask: direct_sm,
                                        },
                                    );
                                }
                            }
                            continue;
                        }
                        push_children_rev(&mut bstack, bn);
                    }
                }
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
}

/// Prescans straight-line unconditional in-place class field sanitizer methods
/// (`$this->data = mysql_real_escape_string($this->data)`, `self.val = int(self.val)`, etc.)
/// strictly from method bodies (ZERO method-name heuristics).
pub(super) fn prescan_class_field_sanitizers(
    language: &str,
    root: NodeRef<'_, '_>,
    out: &mut HashMap<(String, String), FieldSanitizerEffect>,
    defined_methods_out: &mut HashSet<(String, String)>,
) {
    let mut class_nodes: Vec<(String, NodeRef<'_, '_>)> = Vec::new();
    let mut subclassed: HashSet<String> = HashSet::new();
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if matches!(
            cur.kind(),
            "class_declaration"
                | "class_definition"
                | "class_expression"
                | "struct_declaration"
                | "class_specifier"
        ) && let Some(cname) = extract_type_name(language, cur)
        {
            for h in extract_type_hierarchies(language, &cname, cur) {
                subclassed.insert(h.parent);
            }
            class_nodes.push((cname, cur));
        }
        push_children_rev(&mut stack, cur);
    }

    for (cname, cnode) in class_nodes {
        let is_subclassed = subclassed.contains(&cname);
        let mut all_fields: HashSet<String> = HashSet::new();
        let mut fstack = vec![cnode];
        while let Some(n) = fstack.pop() {
            let nk = n.kind();
            if matches!(
                nk,
                "property_declaration"
                    | "property_element"
                    | "field_declaration"
                    | "public_field_definition"
                    | "property_definition"
            ) {
                if matches!(language, "php" | "php_only") {
                    let nt = node_text(n);
                    for tok in
                        nt.split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '$')
                    {
                        if let Some(rest) = tok.strip_prefix('$')
                            && is_simple_ident(rest)
                            && rest != "this"
                        {
                            all_fields.insert(rest.to_string());
                        }
                    }
                } else {
                    // Non-PHP class field declarations (`private String a, b;`, `a: string;`,
                    // `public string Data { get; set; }`): extract every declared field identifier
                    // before any `=` initializer, `:` type annotation, or `{` accessor block.
                    let nt = node_text(n);
                    let decl_head = nt.split('=').next().unwrap_or(nt).trim();
                    let decl_head = decl_head.split(':').next().unwrap_or(decl_head).trim();
                    let decl_head = decl_head.split('{').next().unwrap_or(decl_head).trim();
                    let decl_head = decl_head.trim_end_matches(';').trim();
                    for seg in decl_head.split(',') {
                        if let Some(last_tok) = seg
                            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                            .rfind(|t| !t.is_empty())
                            && is_simple_ident(last_tok)
                            && !matches!(
                                last_tok,
                                "public"
                                    | "private"
                                    | "protected"
                                    | "static"
                                    | "final"
                                    | "readonly"
                                    | "const"
                                    | "var"
                                    | "let"
                                    | "volatile"
                                    | "transient"
                            )
                        {
                            all_fields.insert(last_tok.to_string());
                        }
                    }
                }
            }
            // Record every `this.f` / `self.f` / `$this->f` field access (read OR write) anywhere
            // in the class body so multi-field classes in ANY language always record all fields.
            let nt_trim = node_text(n).trim();
            if !nt_trim.contains('(')
                && let Some((obj_t, field_n)) =
                    decompose_field_lhs(nt_trim.split('[').next().unwrap_or(nt_trim).trim())
                && matches!(obj_t.as_str(), "self" | "this" | "$this")
            {
                all_fields.insert(field_n);
            }
            if matches!(
                nk,
                "assignment"
                    | "assignment_expression"
                    | "statement_assignment"
                    | "statement_assignment_expression"
                    | "statement_expression"
                    | "s_assign"
                    | "assigned_operand"
                    | "assignment_statement"
            ) && let Some((lhs_raw, rhs_raw)) = node_text(n).split_once('=')
                && !rhs_raw.starts_with('=')
                && let Some((obj_t, field_n)) = decompose_field_lhs(
                    lhs_raw
                        .trim()
                        .split('[')
                        .next()
                        .unwrap_or(lhs_raw.trim())
                        .trim(),
                )
                && matches!(obj_t.as_str(), "self" | "this" | "$this")
            {
                all_fields.insert(field_n);
            }
            push_children_rev(&mut fstack, n);
        }

        let mut mstack = vec![cnode];
        while let Some(mn) = mstack.pop() {
            if is_function_node(language, mn) {
                if let Some((mname, _params, Some(body))) = extract_function_parts(language, mn) {
                    defined_methods_out.insert((cname.clone(), mname.clone()));
                    let is_ctor = mn.kind() == "constructor_declaration"
                        || matches!(
                            mname.as_str(),
                            "constructor" | "__init__" | "__construct" | "initialize" | "init"
                        )
                        || mname == cname;
                    if !is_ctor
                        && !is_subclassed
                        && !all_fields.is_empty()
                        && let Some(san_map) =
                            extract_straight_line_field_sanitizers(language, body)
                        && san_map.len() == 1
                        && let Some((fname, (clear_mask, charset))) = san_map.into_iter().next()
                    {
                        let all_fields_sanitized =
                            all_fields.len() == 1 && all_fields.contains(&fname);
                        if all_fields_sanitized {
                            out.insert(
                                (cname.clone(), mname),
                                FieldSanitizerEffect {
                                    field_name: fname,
                                    clear_mask,
                                    charset,
                                    all_fields_sanitized: true,
                                },
                            );
                        }
                    }
                }
                continue;
            }
            push_children_rev(&mut mstack, mn);
        }
    }
}

/// Extracts unconditional straight-line `$this->field = <builtin_sanitizer>($this->field)` effects
/// from a method body, rejecting any method with conditional branches, loops, early returns/throws,
/// short-circuit operators (`&&`, `||`, `and`, `or`, `??`), outer concatenation/binary expressions,
/// or subsequent overwrites of the field.
fn extract_straight_line_field_sanitizers(
    language: &str,
    body: NodeRef<'_, '_>,
) -> Option<HashMap<String, (u64, Option<MapleCharSet128>)>> {
    let mut chk = vec![body];
    while let Some(cur) = chk.pop() {
        let ck = cur.kind();
        if is_if_node(cur)
            || is_switch_node(cur)
            || is_loop_node(cur)
            || is_return_node(cur)
            || is_function_node(language, cur)
            || (matches!(ck, "conditional_expression" | "ternary_expression")
                && cur.children().count() >= 3)
            || matches!(
                ck,
                "try_statement"
                    | "catch_clause"
                    | "switch_statement"
                    | "match_expression"
                    | "throw_statement"
                    | "throw_expression"
                    | "goto_statement"
                    | "yield_statement"
                    | "yield_from_expression"
            )
        {
            return None;
        }
        // Reject short-circuit boolean/null-coalescing expressions (`$c && ($this->data = ...)`,
        // `$c || ...`, `$c and ...`, `$c or ...`, `$a ?? ...`). Check `kids.len() >= 3` so single-
        // child LR(1) precedence wrappers (`logical_or_expression -> logical_and_expression`) pass!
        if matches!(
            ck,
            "logical_and_expression"
                | "logical_or_expression"
                | "boolean_operator"
                | "binary_expression"
                | "coalesce_expression"
                | "null_coalescing_expression"
                | "short_circuit_expression"
        ) {
            let kids: Vec<_> = cur
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if kids.len() >= 3
                && kids.iter().any(|k| {
                    let op = node_text(*k).trim();
                    op.eq_ignore_ascii_case("and")
                        || op.eq_ignore_ascii_case("or")
                        || matches!(op, "&&" | "||" | "??" | "?")
                })
            {
                return None;
            }
        }
        push_children_rev(&mut chk, cur);
    }

    let mut sanitized: HashMap<String, (u64, Option<MapleCharSet128>)> = HashMap::new();
    let mut stack = vec![body];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if matches!(
            ck,
            "assignment"
                | "assignment_expression"
                | "statement_assignment"
                | "statement_assignment_expression"
                | "statement_expression"
                | "s_assign"
                | "assigned_operand"
                | "assignment_statement"
        ) {
            let kids: Vec<_> = cur
                .children()
                .filter(|c| {
                    let t = node_text(*c).trim();
                    !t.is_empty() && t != ";"
                })
                .collect();
            // Require a direct simple assignment `LHS = RHS` (reject compound `.=` / `+=` and
            // inspect ONLY the unwrapped root RHS expression node — never descending into binary
            // concatenations like `intval($this->data) . $_GET['evil']`!).
            if kids.len() == 3
                && node_text(kids[1]).trim() == "="
                && let Some((obj_t, field_n)) = decompose_field_lhs(node_text(kids[0]).trim())
                && matches!(obj_t.as_str(), "self" | "this" | "$this")
            {
                let expected_arg = format!("{obj_t}->{field_n}");
                let expected_dot = format!("{obj_t}.{field_n}");
                let rhs_unwrapped = unwrap_transparent_expr(kids[2]);
                let mut effect: Option<(u64, Option<MapleCharSet128>)> = None;
                if let Some(parts) = decompose_call(rhs_unwrapped) {
                    let arg_texts: Vec<String> = parts
                        .args
                        .iter()
                        .map(|a| node_text(*a).trim().to_string())
                        .collect();
                    let callee_lower = parts.callee_raw.to_ascii_lowercase();
                    let (_, method_name) = split_callee(&parts.callee_raw);
                    let method_lower = method_name.to_ascii_lowercase();

                    let is_self_field_arg = |idx: usize| -> bool {
                        arg_texts.get(idx).is_some_and(|a| {
                            let t = a.trim();
                            t == expected_arg || t == expected_dot
                        })
                    };

                    if matches!(language, "php" | "php_only")
                        && callee_lower.trim_start_matches('\\') == "preg_replace"
                        && arg_texts.len() == 3
                        && is_self_field_arg(2)
                        && is_quoted_string_literal_text(&arg_texts[0])
                        && is_quoted_string_literal_text(&arg_texts[1])
                    {
                        let pat_lit = unquote_string(&arg_texts[0]);
                        let repl_lit = unquote_string(&arg_texts[1]);
                        if !php_preg_replacement_has_backref(&repl_lit)
                            && let Some(cs) =
                                charset::charset_for_regex_strip_for_lang(&pat_lit, language, false)
                            && MapleCharSet128::from_bytes(&charset::unescape_literal_bytes(
                                &repl_lit,
                            ))
                            .difference(cs)
                            .is_empty()
                        {
                            let clear = charset::hazards_cleared_by_charset(cs);
                            effect = Some((clear, Some(cs)));
                        }
                    } else if let Some(clear) = catalog::classify_sanitizer(
                        language,
                        &parts.callee_raw,
                        &method_name,
                        &arg_texts,
                    ) {
                        let php_second = matches!(language, "php" | "php_only")
                            && arg_texts.len() >= 2
                            && matches!(
                                method_lower.as_str(),
                                "mysqli_real_escape_string"
                                    | "pg_escape_string"
                                    | "pg_escape_literal"
                                    | "pg_escape_identifier"
                            );
                        let input_idx = usize::from(php_second);
                        if is_self_field_arg(input_idx) {
                            let cs = if matches!(language, "php" | "php_only")
                                && matches!(
                                    method_lower.as_str(),
                                    "htmlspecialchars" | "htmlentities"
                                ) {
                                Some(charset::charset_for_php_html_escape(&arg_texts))
                            } else if method_lower == "filter_var" {
                                let fup = arg_texts
                                    .get(1)
                                    .map(|s| s.to_ascii_uppercase())
                                    .unwrap_or_default();
                                if fup.contains("FILTER_SANITIZE_MAGIC_QUOTES")
                                    || fup.contains("FILTER_SANITIZE_ADD_SLASHES")
                                {
                                    Some(MapleCharSet128::after_sql_escape())
                                } else if fup.contains("FILTER_VALIDATE_IP")
                                    || fup.contains("FILTER_VALIDATE_MAC")
                                {
                                    Some(
                                        MapleCharSet128::hex()
                                            .union(MapleCharSet128::from_bytes(b".:-")),
                                    )
                                } else if fup.contains("FILTER_SANITIZE_NUMBER_")
                                    || fup.contains("FILTER_VALIDATE_INT")
                                    || fup.contains("FILTER_VALIDATE_FLOAT")
                                    || fup.contains("FILTER_VALIDATE_BOOL")
                                {
                                    Some(
                                        MapleCharSet128::digits()
                                            .union(MapleCharSet128::from_bytes(b"+-.eE")),
                                    )
                                } else {
                                    None
                                }
                            } else {
                                charset::charset_for_builtin_sanitizer(&callee_lower)
                            };
                            effect = Some((clear, cs));
                        }
                    }
                }
                if let Some(eff) = effect {
                    sanitized.insert(field_n, eff);
                } else {
                    sanitized.remove(&field_n);
                }
                continue;
            }
            // Compound assignment (`$this->data .= $_GET['x']`) or non-direct field write
            // invalidates any earlier sanitization on that field!
            if kids.len() >= 3
                && node_text(kids[1]).trim().ends_with('=')
                && let Some((obj_t, field_n)) = decompose_field_lhs(node_text(kids[0]).trim())
                && matches!(obj_t.as_str(), "self" | "this" | "$this")
            {
                sanitized.remove(&field_n);
                continue;
            }
        }
        push_children_rev(&mut stack, cur);
    }

    (!sanitized.is_empty()).then_some(sanitized)
}

/// Splits a printf/Go/Rust/Python format string into ordered `StrPart::Const` chunks and
/// `StrPart::Var(arg_var)` holes, returning `(parts, used_arg_prefix_len)`.
pub(super) fn split_format_parts(fmt_str: &str, val_args: &[u16]) -> (Vec<StrPart>, usize) {
    let bytes = fmt_str.as_bytes();
    let mut parts: Vec<StrPart> = Vec::new();
    let mut cur_const = String::new();
    let mut i = 0usize;
    let mut arg_idx = 0usize;
    let mut used_max = 0usize;

    let push_arg =
        |parts: &mut Vec<StrPart>, cur_const: &mut String, used_max: &mut usize, idx: usize| {
            if let Some(&av) = val_args.get(idx) {
                if !cur_const.is_empty() {
                    parts.push(StrPart::Const(std::mem::take(cur_const)));
                }
                parts.push(StrPart::Var(av));
                *used_max = (*used_max).max(idx + 1);
            }
        };

    while i < bytes.len() {
        if bytes[i] == b'%' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'%' {
                cur_const.push('%');
                i += 2;
                continue;
            }
            let mut j = i + 1;
            while j < bytes.len() && matches!(bytes[j], b'-' | b'+' | b' ' | b'#' | b'0') {
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'*' {
                j += 1;
            } else {
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    j += 1;
                }
            }
            if j < bytes.len() && bytes[j] == b'.' {
                j += 1;
                if j < bytes.len() && bytes[j] == b'*' {
                    j += 1;
                } else {
                    while j < bytes.len() && bytes[j].is_ascii_digit() {
                        j += 1;
                    }
                }
            }
            while j < bytes.len() && matches!(bytes[j], b'l' | b'h' | b'z' | b't' | b'j') {
                j += 1;
            }
            if j < bytes.len()
                && matches!(
                    bytes[j],
                    b's' | b'v'
                        | b'q'
                        | b'd'
                        | b'i'
                        | b'u'
                        | b'x'
                        | b'X'
                        | b'o'
                        | b'f'
                        | b'F'
                        | b'e'
                        | b'E'
                        | b'g'
                        | b'G'
                        | b'c'
                        | b'p'
                        | b'T'
                )
            {
                let cur = arg_idx;
                arg_idx += 1;
                push_arg(&mut parts, &mut cur_const, &mut used_max, cur);
                i = j + 1;
                continue;
            }
        }
        if bytes[i] == b'{' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'{' {
                cur_const.push('{');
                i += 2;
                continue;
            }
            if bytes[i + 1] == b'}' {
                let cur = arg_idx;
                arg_idx += 1;
                push_arg(&mut parts, &mut cur_const, &mut used_max, cur);
                i += 2;
                continue;
            }
            if let Some(close_off) = fmt_str[i + 1..].find('}') {
                let inner = &fmt_str[i + 1..i + 1 + close_off];
                let head = inner.split([':', '!']).next().unwrap_or(inner);
                if head.is_empty() && inner.starts_with([':', '!']) {
                    let cur = arg_idx;
                    arg_idx += 1;
                    push_arg(&mut parts, &mut cur_const, &mut used_max, cur);
                    i += close_off + 2;
                    continue;
                }
                if !head.is_empty()
                    && head.chars().all(|c| c.is_ascii_digit())
                    && let Ok(pos) = head.parse::<usize>()
                {
                    push_arg(&mut parts, &mut cur_const, &mut used_max, pos);
                    i += close_off + 2;
                    continue;
                }
            }
        }
        if bytes[i] == b'}' && i + 1 < bytes.len() && bytes[i + 1] == b'}' {
            cur_const.push('}');
            i += 2;
            continue;
        }
        if let Some(ch) = fmt_str[i..].chars().next() {
            cur_const.push(ch);
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    if !cur_const.is_empty() {
        parts.push(StrPart::Const(cur_const));
    }
    (parts, used_max)
}

/// Like [`split_format_parts`], but for languages whose `%d`/`%u`/`%i`/`%o`/`%x`/`%X`/`%f`/`%F`/
/// `%e`/`%E`/`%g`/`%G`/`%b` printf conversion specifiers strictly coerce or validate numeric
/// output (PHP, Python, Java, Ruby, C/C++, C# — strictly excluding Go where `fmt.Sprintf("%d", s)`
/// emits `%!d(string=...)` verbatim!), narrows each numeric format slot via `OP_SANITIZE` +
/// `OP_CHARSET_INTERSECT` while leaving `%s`/`%v`/`%q`/`%c` and `{}` slots fully tainted.
pub(super) fn split_format_parts_with_coercion(
    fb: &mut FnBuilder<'_>,
    fmt_str: &str,
    val_args: &[u16],
    span: (u32, u32),
) -> (Vec<StrPart>, usize) {
    let allow_numeric_coercion = matches!(
        fb.language,
        "php" | "php_only" | "python" | "java" | "ruby" | "c" | "cpp" | "csharp"
    );
    if !allow_numeric_coercion {
        return split_format_parts(fmt_str, val_args);
    }

    let bytes = fmt_str.as_bytes();
    let mut parts: Vec<StrPart> = Vec::new();
    let mut cur_const = String::new();
    let mut i = 0usize;
    let mut arg_idx = 0usize;
    let mut used_max = 0usize;

    let push_slot = |fb: &mut FnBuilder<'_>,
                     parts: &mut Vec<StrPart>,
                     cur_const: &mut String,
                     used_max: &mut usize,
                     idx: usize,
                     numeric_cs: Option<MapleCharSet128>| {
        if let Some(&av) = val_args.get(idx) {
            if !cur_const.is_empty() {
                parts.push(StrPart::Const(std::mem::take(cur_const)));
            }
            let slot_var = if let Some(cs) = numeric_cs {
                let san_tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: san_tmp,
                        src1: av,
                        src2: 0,
                        imm: ALL_INJECTION_HAZ,
                    },
                    span,
                );
                let mask_idx = fb.intern_charset_mask(cs);
                let narrowed = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_CHARSET_INTERSECT,
                        aux: 0,
                        dst: narrowed,
                        src1: san_tmp,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
                fb.var_sanitize_mask.insert(narrowed, ALL_INJECTION_HAZ);
                narrowed
            } else {
                av
            };
            parts.push(StrPart::Var(slot_var));
            *used_max = (*used_max).max(idx + 1);
        }
    };

    while i < bytes.len() {
        if bytes[i] == b'%' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'%' {
                cur_const.push('%');
                i += 2;
                continue;
            }
            let mut j = i + 1;
            let mut explicit_pos: Option<usize> = None;
            let pos_start = j;
            while j < bytes.len() && bytes[j].is_ascii_digit() {
                j += 1;
            }
            if j > pos_start && j < bytes.len() && bytes[j] == b'$' {
                if let Ok(n) = fmt_str[pos_start..j].parse::<usize>()
                    && n >= 1
                {
                    explicit_pos = Some(n - 1);
                }
                j += 1;
            } else {
                j = pos_start;
            }
            while j < bytes.len() && matches!(bytes[j], b'-' | b'+' | b' ' | b'#' | b'0') {
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'\'' && j + 1 < bytes.len() {
                j += 2;
            }
            let mut star_count = 0usize;
            if j < bytes.len() && bytes[j] == b'*' {
                star_count += 1;
                j += 1;
            } else {
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    j += 1;
                }
            }
            if j < bytes.len() && bytes[j] == b'.' {
                j += 1;
                if j < bytes.len() && bytes[j] == b'*' {
                    star_count += 1;
                    j += 1;
                } else {
                    while j < bytes.len() && bytes[j].is_ascii_digit() {
                        j += 1;
                    }
                }
            }
            while j < bytes.len() && matches!(bytes[j], b'l' | b'h' | b'z' | b't' | b'j') {
                j += 1;
            }
            if j < bytes.len()
                && matches!(
                    bytes[j],
                    b's' | b'v'
                        | b'q'
                        | b'd'
                        | b'i'
                        | b'u'
                        | b'b'
                        | b'x'
                        | b'X'
                        | b'o'
                        | b'f'
                        | b'F'
                        | b'e'
                        | b'E'
                        | b'g'
                        | b'G'
                        | b'c'
                        | b'p'
                        | b'T'
                )
            {
                let spec = bytes[j];
                let num_cs = match spec {
                    b'u' | b'o' | b'b' => Some(MapleCharSet128::digits()),
                    b'd' | b'i' => {
                        Some(MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+- ")))
                    }
                    b'x' | b'X' => {
                        Some(MapleCharSet128::hex().union(MapleCharSet128::from_bytes(b"+-xX ")))
                    }
                    b'f' | b'F' | b'e' | b'E' | b'g' | b'G' => Some(
                        MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.eE ")),
                    ),
                    _ => None,
                };
                if explicit_pos.is_none() {
                    arg_idx += star_count;
                }
                let cur = explicit_pos.unwrap_or_else(|| {
                    let c = arg_idx;
                    arg_idx += 1;
                    c
                });
                push_slot(fb, &mut parts, &mut cur_const, &mut used_max, cur, num_cs);
                i = j + 1;
                continue;
            }
        }
        if bytes[i] == b'{' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'{' {
                cur_const.push('{');
                i += 2;
                continue;
            }
            if bytes[i + 1] == b'}' {
                let cur = arg_idx;
                arg_idx += 1;
                push_slot(fb, &mut parts, &mut cur_const, &mut used_max, cur, None);
                i += 2;
                continue;
            }
            if let Some(close_off) = fmt_str[i + 1..].find('}') {
                let inner = &fmt_str[i + 1..i + 1 + close_off];
                let head = inner.split([':', '!']).next().unwrap_or(inner);
                if head.is_empty() && inner.starts_with([':', '!']) {
                    let cur = arg_idx;
                    arg_idx += 1;
                    push_slot(fb, &mut parts, &mut cur_const, &mut used_max, cur, None);
                    i += close_off + 2;
                    continue;
                }
                if !head.is_empty()
                    && head.chars().all(|c| c.is_ascii_digit())
                    && let Ok(pos) = head.parse::<usize>()
                {
                    push_slot(fb, &mut parts, &mut cur_const, &mut used_max, pos, None);
                    i += close_off + 2;
                    continue;
                }
            }
        }
        if bytes[i] == b'}' && i + 1 < bytes.len() && bytes[i + 1] == b'}' {
            cur_const.push('}');
            i += 2;
            continue;
        }
        if let Some(ch) = fmt_str[i..].chars().next() {
            cur_const.push(ch);
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    if !cur_const.is_empty() {
        parts.push(StrPart::Const(cur_const));
    }
    (parts, used_max)
}
