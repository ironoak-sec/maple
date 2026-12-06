//! Expression, literal, string-interpolation, destructuring, comprehension, and inline lambda lowering.

use super::*;

// -----------------------------------------------------------------------------
// Expression Lowering (Literals, BinOps, Calls, Subscripts, Interpolation)
// -----------------------------------------------------------------------------

pub(super) fn lower_expr(fb: &mut FnBuilder<'_>, mut node: NodeRef<'_, '_>, depth: u32) -> u16 {
    if depth > 128 {
        return fb.emit_unknown_clean(node_span(node));
    }

    // Iteratively unwrap transparent single-child wrappers (ignoring empty epsilon nodes),
    // `(expr)`, C/Java/C# casts `(Type) expr`, and Rust/TS `expr as Type`.
    for _ in 0..64 {
        let kind = node.kind();
        if is_literal_kind(kind) || is_ident_kind(kind) {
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
        // PHP unary `@` error-control operator (`@file_get_contents`, `@eval`, `@system`,
        // `@unserialize`, `@include`, `@$_GET['x']`, `@preg_match`)
        if matches!(fb.language, "php" | "php_only")
            && kids.len() == 2
            && node_text(kids[0]).trim() == "@"
        {
            node = kids[1];
            continue;
        }
        // Go `type_conversion_expression` (`string(rawBytes)`, `[]byte(s)`, `int(x)`)
        if fb.language == "go"
            && kind == "type_conversion_expression"
            && kids.len() >= 4
            && node_text(kids[1]).trim() == "("
        {
            let conv_ty = node_text(kids[0]).trim();
            if matches!(
                conv_ty,
                "int"
                    | "int8"
                    | "int16"
                    | "int32"
                    | "int64"
                    | "uint"
                    | "uint8"
                    | "uint16"
                    | "uint32"
                    | "uint64"
                    | "uintptr"
                    | "float32"
                    | "float64"
                    | "bool"
            ) {
                let span = node_span(node);
                let inner_var = lower_expr(fb, kids[2], depth + 1);
                let san_var = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: san_var,
                        src1: inner_var,
                        src2: 0,
                        imm: ALL_INJECTION_HAZ,
                    },
                    span,
                );
                let prev = fb.var_sanitize_mask.get(&inner_var).copied().unwrap_or(0);
                fb.var_sanitize_mask
                    .insert(san_var, prev | ALL_INJECTION_HAZ);
                let num_cs = MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.eE"));
                let mask_idx = fb.intern_charset_mask(num_cs);
                let dst = fb.alloc_tmp();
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
                if let Some(&p) = fb.var_param_origin.get(&inner_var) {
                    fb.var_param_origin.insert(dst, p);
                }
                fb.var_sanitize_mask.insert(dst, prev | ALL_INJECTION_HAZ);
                return dst;
            }
            node = kids[2];
            continue;
        }
        // Python keyword argument `key=val` inside call argument list -> unwrap to `val`
        if fb.language == "python"
            && kind == "argument"
            && kids.len() == 3
            && node_text(kids[1]).trim() == "="
        {
            node = kids[2];
            continue;
        }
        // Java / C / C# / PHP cast `(Type) expr` (e.g. `(String) map.get("keyB")`, `(int)$data`, `(string)$data`)
        if kids.len() == 4
            && node_text(kids[0]).trim() == "("
            && node_text(kids[2]).trim() == ")"
            && matches!(
                kind,
                "unary_not_pm"
                    | "cast_expression"
                    | "unary_expression"
                    | "s_unary_npm"
                    | "unary"
                    | "open_unary"
            )
        {
            if matches!(fb.language, "php" | "php_only") {
                let cast_ty = node_text(kids[1]).trim().to_ascii_lowercase();
                if matches!(
                    cast_ty.as_str(),
                    "int" | "integer" | "float" | "double" | "real" | "bool" | "boolean"
                ) {
                    let span = node_span(node);
                    let inner_var = lower_expr(fb, kids[3], depth + 1);
                    let san_var = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_SANITIZE,
                            aux: 0,
                            dst: san_var,
                            src1: inner_var,
                            src2: 0,
                            imm: ALL_INJECTION_HAZ,
                        },
                        span,
                    );
                    if let Some(&p) = fb.var_param_origin.get(&inner_var) {
                        fb.var_param_origin.insert(san_var, p);
                    }
                    let prev = fb.var_sanitize_mask.get(&inner_var).copied().unwrap_or(0);
                    fb.var_sanitize_mask
                        .insert(san_var, prev | ALL_INJECTION_HAZ);
                    let num_cs =
                        MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-."));
                    let mask_idx = fb.intern_charset_mask(num_cs);
                    let dst = fb.alloc_tmp();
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
                    if let Some(&p) = fb.var_param_origin.get(&san_var) {
                        fb.var_param_origin.insert(dst, p);
                    }
                    fb.var_sanitize_mask.insert(dst, prev | ALL_INJECTION_HAZ);
                    fb.var_numeric_scalar.insert(dst);
                    return dst;
                }
            }
            if let Some(p0_ty) =
                effects::functional_interface_param0_type(fb.language, node_text(kids[1]))
            {
                let prev = fb.next_lambda_param0_type.replace(p0_ty.to_string());
                let res = lower_expr(fb, kids[3], depth + 1);
                fb.next_lambda_param0_type = prev;
                return res;
            }
            node = kids[3];
            continue;
        }
        // C++ named casts (`static_cast<T>(expr)`, `reinterpret_cast<T>(expr)`,
        // `const_cast<T>(expr)`, `dynamic_cast<T>(expr)`): 7 children `[cast, "<", T, ">", "(", expr, ")"]`.
        // SOUNDNESS: NEVER sanitize char/wchar_t/pointer/ref casts; ONLY non-char scalar numeric
        // casts narrow injection charset, and NEVER clear `HAZ_MEM_OOB`!
        if fb.language == "cpp"
            && kind == "cast_expression"
            && kids.len() == 7
            && matches!(
                node_text(kids[0]).trim(),
                "static_cast" | "reinterpret_cast" | "const_cast" | "dynamic_cast"
            )
            && node_text(kids[1]).trim() == "<"
            && node_text(kids[3]).trim() == ">"
            && node_text(kids[4]).trim() == "("
            && node_text(kids[6]).trim() == ")"
        {
            let cast_kw = node_text(kids[0]).trim();
            if cast_kw == "static_cast"
                && let Some(num_cs) = classify_cpp_scalar_numeric_cast(node_text(kids[2]))
            {
                let span = node_span(node);
                let inner_var = lower_expr(fb, kids[5], depth + 1);
                let clear_mask = charset::hazards_cleared_by_charset(num_cs);
                let san_var = if clear_mask != 0 {
                    let sv = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_SANITIZE,
                            aux: 0,
                            dst: sv,
                            src1: inner_var,
                            src2: 0,
                            imm: clear_mask,
                        },
                        span,
                    );
                    sv
                } else {
                    inner_var
                };
                let prev = fb.var_sanitize_mask.get(&inner_var).copied().unwrap_or(0);
                fb.var_sanitize_mask.insert(san_var, prev | clear_mask);
                let mask_idx = fb.intern_charset_mask(num_cs);
                let dst = fb.alloc_tmp();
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
                if let Some(&p) = fb.var_param_origin.get(&inner_var) {
                    fb.var_param_origin.insert(dst, p);
                }
                fb.var_sanitize_mask.insert(dst, prev | clear_mask);
                return dst;
            }
            node = kids[5];
            continue;
        }
        // PHP / C-style 2-child `cast_expression` (`["(int)", expr]`)
        if matches!(fb.language, "php" | "php_only") && kind == "cast_expression" && kids.len() == 2
        {
            let cast_ty = node_text(kids[0])
                .trim()
                .trim_matches(['(', ')'])
                .trim()
                .to_ascii_lowercase();
            if matches!(
                cast_ty.as_str(),
                "int" | "integer" | "float" | "double" | "real" | "bool" | "boolean"
            ) {
                let span = node_span(node);
                let inner_var = lower_expr(fb, kids[1], depth + 1);
                let san_var = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: san_var,
                        src1: inner_var,
                        src2: 0,
                        imm: ALL_INJECTION_HAZ,
                    },
                    span,
                );
                let prev = fb.var_sanitize_mask.get(&inner_var).copied().unwrap_or(0);
                fb.var_sanitize_mask
                    .insert(san_var, prev | ALL_INJECTION_HAZ);
                let num_cs = MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.eE"));
                let mask_idx = fb.intern_charset_mask(num_cs);
                let dst = fb.alloc_tmp();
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
                if let Some(&p) = fb.var_param_origin.get(&inner_var) {
                    fb.var_param_origin.insert(dst, p);
                }
                fb.var_sanitize_mask.insert(dst, prev | ALL_INJECTION_HAZ);
                fb.var_numeric_scalar.insert(dst);
                return dst;
            }
            node = kids[1];
            continue;
        }
        // Rust / TypeScript / C# / Kotlin / Swift `expr as Type` (and TS `expr satisfies Type`).
        // SOUNDNESS: TypeScript `as` / `satisfies` is an erased compile-time assertion (ZERO runtime
        // check), so ALWAYS unwrap transparently without narrowing `as number`!
        if kids.len() == 3
            && matches!(node_text(kids[1]).trim(), "as" | "satisfies")
            && matches!(
                fb.language,
                "typescript" | "javascript" | "rust" | "csharp" | "kotlin" | "swift"
            )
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
        // Rust postfix `.await` (`[inner, ".", "await"]`) and try operator `?` (`[inner, "?"]`)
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
        break;
    }

    let kind = node.kind();
    let txt = node_text(node).trim();
    let span = node_span(node);

    // 0. Ternary / Conditional expression (`cond ? a : b`, Python `a if cond else b`)
    if let Some(res) = try_lower_ternary_expr(fb, node, span, depth) {
        return res;
    }

    // 0-assign. Condition-embedded & value-producing assignment expressions:
    // C/C++/JS/Java/PHP `((ln = listNext(&li)) != NULL)`, `((p = malloc(n)) != NULL)`,
    // and Python walrus `(x := expr)`.
    if matches!(
        kind,
        "assignment_expression"
            | "statement_assignment_expression"
            | "parenthesized_assignment_expression"
            | "assigned_operand"
            | "s_assign"
            | "named_expression"
            | "stmt_named_expr"
    ) {
        let kids: Vec<_> = node
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if kids.len() == 3 {
            let op_text = node_text(kids[1]).trim();
            if op_text == ":="
                || (op_text.ends_with('=')
                    && !matches!(op_text, "==" | "===" | "!=" | "!==" | "<=" | ">="))
            {
                return lower_assign_pair(fb, kids[0], op_text, kids[2], span, depth);
            }
        }
    }

    // 0a. Rust value-returning `if_expression` and `match_expression` / `bare_match_expression`
    if kind == "if_expression" || (fb.language == "rust" && kind == "if_statement") {
        return lower_if_expr(fb, node, span, depth);
    }
    if matches!(kind, "match_expression" | "bare_match_expression") {
        return lower_match_expr(fb, node, span, depth);
    }

    // 0b. Java `new Type[] { elem1, elem2 }` array creation with initializer -> tracked ordered list
    if matches!(
        kind,
        "array_creation_expression" | "new_expression" | "object_creation_expression"
    ) && let Some(arr_init) = find_first(node, |n| n.kind() == "array_initializer")
    {
        return lower_list_literal(fb, arr_init, span, depth);
    }

    // 0c. C/C++ `sizeof(...)`, C++ `delete` / `delete[]`, C++ `new T[N]`, and `NULL` / `nullptr`
    if is_c_or_cpp(fb.language) {
        if kind == "sizeof_expression" {
            if let Some(cap) = try_eval_c_sizeof_buf_cap(fb, node) {
                return fb.emit_const_int(cap, span);
            }
            return fb.emit_unknown_clean(span);
        }
        if fb.language == "cpp" && kind == "delete_expression" {
            if let Some(target) = node
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .last()
            {
                let ptr_var = lower_expr(fb, target, depth + 1);
                emit_c_free(fb, ptr_var, span);
            }
            return fb.emit_unknown_clean(span);
        }
        if fb.language == "cpp" && kind == "new_expression" {
            let dst = fb.emit_unknown_clean(span);
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: TS_ALLOCATED,
                },
                span,
            );
            fb.heap_alloc_vars.insert(dst);
            if let Some(lb) = txt.find('[')
                && let Some(rb) = txt[lb + 1..].find(']').map(|o| lb + 1 + o)
                && let Some(cap) = eval_c_const_int_expr(fb, &txt[lb + 1..rb])
                && cap > 0
            {
                let cap_var = fb.emit_const_int(cap, span);
                fb.var_buf_cap.insert(dst, (cap_var, cap));
                fb.var_buf_byte_cap.insert(dst, (cap_var, cap));
            }
            return dst;
        }
        if matches!(txt, "NULL" | "nullptr")
            && !(txt == "nullptr" && fb.var_ids.contains_key("nullptr"))
        {
            let dst = fb.emit_const_int(0, span);
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: TS_MAYBE_NULL,
                },
                span,
            );
            fb.maybe_null_vars.insert(dst);
            return dst;
        }
        if txt.starts_with("sizeof") && txt[6..].trim_start().starts_with('(') && txt.ends_with(')')
        {
            if let Some(cap) = try_eval_c_sizeof_buf_cap(fb, node) {
                return fb.emit_const_int(cap, span);
            }
            // Do not flag uninitialized variables inside `sizeof(x)` (compile-time operator).
            let dst = fb.emit_unknown_clean(span);
            fb.c_unsigned_vars.insert(dst);
            return dst;
        }
    }

    // 0b. PHP / tagless PHP (`php_only`) backtick shell command & `include`/`require` expressions
    if matches!(fb.language, "php" | "php_only") {
        if kind == "shell_command_expression"
            || (txt.len() >= 2 && txt.starts_with('`') && txt.ends_with('`'))
        {
            let inner = &txt[1..txt.len() - 1];
            let raw_parts = extract_php_interpolations_parts(inner);
            if raw_parts
                .iter()
                .any(|p| matches!(p, RawInterpPart::Expr(_)))
            {
                let parts: Vec<StrPart> = raw_parts
                    .into_iter()
                    .map(|p| match p {
                        RawInterpPart::Const(s) => StrPart::Const(s),
                        RawInterpPart::Expr(ename) => {
                            StrPart::Var(lower_php_interp_var(fb, &ename, span))
                        }
                    })
                    .collect();
                let acc = emit_interleaved_str_parts(fb, &parts, span);
                fb.var_const_str.remove(&acc);
                emit_sink_inst(fb, 2, HAZ_CMDI, Some("bash"), acc, span);
                return acc;
            }
            // Static backtick command (e.g. `` $data = `cat /tmp/foo`; ``) reads external output -> OP_SOURCE!
            let dst = fb.alloc_tmp();
            let mask = maple_abi::BIT_FILE_INPUT | ALL_INJECTION_HAZ;
            fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: mask,
                },
                span,
            );
            fb.var_source_mask.insert(dst, mask);
            return dst;
        }
        if kind == "include_expression" {
            let arg_node = node.children().find(|c| {
                let t = node_text(*c).trim();
                !t.is_empty()
                    && !matches!(
                        t.to_ascii_lowercase().as_str(),
                        "include" | "include_once" | "require" | "require_once"
                    )
            });
            if let Some(arg) = arg_node {
                let av = lower_expr(fb, arg, depth + 1);
                emit_sink_inst(fb, 4, HAZ_PATH, None, av, span);
                emit_sink_inst(fb, 10, HAZ_CODEI, None, av, span);
                if let Some(&content_var) = fb.php_file_content_var.get(&av) {
                    emit_sink_inst(fb, 10, HAZ_CODEI, None, content_var, span);
                }
                return av;
            }
            return fb.emit_unknown_clean(span);
        }
    }

    // 1. Source expression check FIRST (e.g., `request.args["id"]`, `$_GET['q']`, `req.query.name`, `process.env.X`)
    //    Never short-circuit binary/arithmetic/ternary compound expressions (`$_GET['id'] + 0`,
    //    `$_GET['a'] ?? 'def'`) so operators lower each operand accurately!
    let is_compound_op_node = {
        let mut non_empty = node.children().filter(|c| !node_text(*c).trim().is_empty());
        let first = non_empty.next();
        let second = non_empty.next();
        let third = non_empty.next();
        (first.is_some()
            && third.is_some()
            && second.is_some_and(|op| {
                let ot = node_text(op).trim();
                is_binary_op(fb.language, ot) || matches!(ot, "?" | "??" | "?:")
            }))
            || matches!(
                kind,
                "conditional_expression" | "ternary_expression" | "coalesce_expression"
            )
    };
    if !is_compound_op_node
        && let Some(mask) = catalog::classify_source_expr(fb.language, txt)
        && decompose_call(node).is_none()
    {
        let mask = c_augment_source_mask(fb.language, mask);
        // For C/C++ `argv[i]` when `argv` is already seeded as a CLI source parameter, fall through
        // to step 6 (`OP_LOAD_KEY`) so dominating bounds/format guards on `argv[i]` persist!
        let use_seeded_argv = is_c_or_cpp(fb.language)
            && decompose_subscript(node)
                .is_some_and(|(obj_node, _)| node_text(obj_node).trim() == "argv")
            && fb
                .var_ids
                .get("argv")
                .is_some_and(|v| fb.var_source_mask.contains_key(v));
        if !use_seeded_argv {
            // Dominating `PHP_SAPI === 'cli'` branch: suppress `BIT_HTTP_*` sources while preserving
            // CLI `$argv` (`BIT_CLI_ARG`)!
            let eff_mask = if fb.in_php_cli_branch && matches!(fb.language, "php" | "php_only") {
                let http_bits = maple_abi::BIT_HTTP_PARAM
                    | maple_abi::BIT_HTTP_BODY
                    | maple_abi::BIT_HTTP_HEADER
                    | maple_abi::BIT_HTTP_COOKIE;
                let non_http = mask & !http_bits;
                if (non_http & maple_abi::ALL_SOURCE_BITS) == 0 {
                    return fb.emit_unknown_clean(span);
                }
                non_http
            } else {
                mask
            };
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: eff_mask,
                },
                span,
            );
            fb.var_source_mask.insert(dst, eff_mask);
            return dst;
        }
    }

    // 2. Integer / Boolean literals
    if let Some(n) = parse_int_or_bool_literal(kind, txt) {
        return fb.emit_const_int(n, span);
    }

    // 3. String / Template / Python implicit adjacent string concatenation literals
    if is_string_kind(kind)
        || kind == "adjacent_text_strings"
        || (node.children().next().is_none()
            && txt.len() >= 2
            && ((txt.starts_with('"') && txt.ends_with('"'))
                || (txt.starts_with('\'') && txt.ends_with('\''))
                || (txt.starts_with('`') && txt.ends_with('`'))
                || (txt.starts_with("f\"") && txt.ends_with('"'))
                || (txt.starts_with("f'") && txt.ends_with('\''))))
    {
        return lower_string_expr(fb, node, span, depth);
    }

    // 4. Inline Arrow Function / Java / Python / Rust / Go / PHP Closure Expression
    if fb.language == "rust"
        && matches!(
            kind,
            "unsafe_block_expression"
                | "block_expression"
                | "async_block_expression"
                | "block"
                | "block_initializer"
        )
    {
        let target = node
            .children()
            .find(|c| is_block_container(c.kind()))
            .unwrap_or(node);
        return lower_rust_block_value(fb, target, depth + 1)
            .unwrap_or_else(|| fb.emit_unknown_clean(span));
    }
    if matches!(
        kind,
        "arrow_function"
            | "lambda_expression"
            | "lambda"
            | "closure_expression"
            | "condition_closure_expression"
            | "function_literal"
            | "func_literal"
            | "anonymous_function"
    ) {
        let (lambda_name, _captured_vars) = lower_inline_lambda(fb, node, false, false);
        let tmp = fb.emit_unknown_clean(span);
        fb.tmp_lambda_fn.insert(tmp, lambda_name);
        return tmp;
    }

    // 5. Function / Method Call
    if let Some(parts) = decompose_call(node) {
        return lower_call_expr(fb, node, parts, span, depth);
    }

    // 6. Subscript / Map Read (`d["b"]`, `map[k]`), Concrete String Index/Slice (`s[i]`, `s[a:b]`),
    //    or Ordered List Index (`list[i]`)
    if let Some((obj_node, key_node)) = decompose_subscript(node) {
        // Polyglot static env/server subscript pre-check (`$_SERVER['DOCUMENT_ROOT']`,
        // `$_ENV['APP_ENV']`, `process.env['INIT_CWD']`, `os.environ['XDG_CACHE_HOME']`,
        // `ENV['PORT']`): classify the FULL subscript expression BEFORE recursing into the bare
        // env table object so safe server-configured keys stay clean!
        let obj_txt_trimmed = node_text(obj_node).trim();
        let is_env_table_subscript = (matches!(fb.language, "php" | "php_only")
            && matches!(obj_txt_trimmed, "$_SERVER" | "$_ENV"))
            || (matches!(fb.language, "javascript" | "typescript")
                && obj_txt_trimmed == "process.env")
            || (fb.language == "python" && obj_txt_trimmed == "os.environ")
            || (fb.language == "ruby" && obj_txt_trimmed == "ENV");
        if is_env_table_subscript {
            let full_sub = node_text(node).trim();
            if let Some(mask) = catalog::classify_source_expr(fb.language, full_sub) {
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SOURCE,
                        aux: 0,
                        dst,
                        src1: 0,
                        src2: 0,
                        imm: mask,
                    },
                    span,
                );
                fb.var_source_mask.insert(dst, mask);
                return dst;
            }
            return fb.emit_unknown_clean(span);
        }
        // Python `config[section][option]` static `.properties`/`.ini` resolution
        if fb.language == "python"
            && let Some(props) = fb.file_ctx.resource_properties
            && let Some((cfg_node, sec_node)) =
                decompose_subscript(unwrap_transparent_expr(obj_node))
        {
            let cfg_txt = node_text(cfg_node).trim();
            let cfg_norm = normalize_var_name(fb.language, cfg_txt);
            let cfg_is_parser = fb
                .var_ids
                .get(&cfg_norm)
                .is_some_and(|v| fb.config_parser_vars.contains(v))
                || fb
                    .lookup_var_type(Some(cfg_txt))
                    .is_some_and(|t| t.to_ascii_lowercase().contains("configparser"))
                || cfg_txt.to_ascii_lowercase().contains("config");
            if cfg_is_parser
                && let (Some(sec), Some(opt)) = (
                    extract_static_key_bytes(sec_node),
                    extract_static_key_bytes(key_node),
                )
                && let Some(val) = props
                    .get(&format!("{sec}.{opt}"))
                    .or_else(|| props.get(&opt))
            {
                return fb.emit_const_str(val, span);
            }
        }
        // Python `globals()[name]` / `locals()[name]` dynamic class/function resolution
        if fb.language == "python" && matches!(node_text(obj_node).trim(), "globals()" | "locals()")
        {
            let key_var = lower_expr(fb, key_node, depth + 1);
            if let Some(cname) = fb
                .var_const_str
                .get(&key_var)
                .cloned()
                .or_else(|| extract_static_key_bytes(key_node))
            {
                let dst = fb.emit_unknown_clean(span);
                fb.var_dynamic_callee.insert(dst, cname);
                return dst;
            }
        }
        let obj_var = lower_container_target(fb, obj_node, depth + 1);
        if is_c_or_cpp(fb.language) {
            let idx_var = lower_expr(fb, key_node, depth + 1);
            emit_c_deref_checks(fb, obj_var, !fb.stack_array_vars.contains(&obj_var), span);
            emit_c_subscript_bounds_check(fb, obj_var, idx_var, false, span);
            let dst = fb.alloc_tmp();
            if let Some(sk) = extract_static_key_bytes(key_node) {
                fb.emit(
                    MapleInst {
                        op: OP_LOAD_KEY,
                        aux: 1,
                        dst,
                        src1: obj_var,
                        src2: 0,
                        imm: fnv1a_56(sk.as_bytes()),
                    },
                    span,
                );
            } else {
                fb.emit(
                    MapleInst {
                        op: OP_LOAD_KEY,
                        aux: 0,
                        dst,
                        src1: obj_var,
                        src2: idx_var,
                        imm: 0,
                    },
                    span,
                );
            }
            fb.loaded_field_vars.insert(dst);
            if let Some(&p) = fb.var_param_origin.get(&obj_var) {
                fb.var_param_origin.insert(dst, p);
            }
            if let Some(&sm) = fb.var_source_mask.get(&obj_var) {
                fb.var_source_mask.insert(dst, sm);
            }
            return dst;
        }
        if is_slice_node(key_node) {
            if let Some(s) = fb.var_const_str.get(&obj_var).cloned()
                && s.len() <= 128
                && let Some(sliced) = eval_const_str_slice(&s, node_text(key_node).trim())
            {
                return fb.emit_const_str(&sliced, span);
            }
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: obj_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, obj_var);
            return dst;
        }
        // Clean constant-value map lookup (`CONST_VALUE_MAP[x]`): every entry value is a clean
        // constant literal, so looking up an attacker key `x` can ONLY return a clean value!
        if fb.const_value_maps.contains(&obj_var) {
            return fb.emit_unknown_clean(span);
        }
        // Check concrete index for small strings (`possible[1]`) or ordered lists (`list[0]`)
        if let Some(idx_val) = resolve_const_int_node(fb, key_node) {
            if let Some(s) = fb.var_const_str.get(&obj_var).cloned()
                && s.len() <= 128
                && let Some(ch_str) = eval_const_str_index(&s, idx_val)
            {
                return fb.emit_const_str(&ch_str, span);
            }
            if let Some(items) = fb.var_list_items.get(&obj_var).cloned()
                && let Some(resolved) = resolve_list_index(items.len(), idx_val)
            {
                let elem_v = items[resolved];
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst,
                        src1: elem_v,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, elem_v);
                return dst;
            }
        }
        // High-precision nullability check (`CWE-476`): subscripting a maybe-null value without null check
        // (e.g. JS `str.match(re)[1]`, Python `cursor.fetchone()[0]`) when not optional chaining `?.[`.
        if fb.maybe_null_vars.contains(&obj_var) && !txt.contains("?.[") {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_CHECK,
                    dst: 22,
                    src1: obj_var,
                    src2: 0,
                    imm: TS_MAYBE_NULL,
                },
                span,
            );
        }
        // Constant-value allowlist map/array lookup (`$allowed[$req['id']]`, `MAP[userKey]`):
        // every value in `obj_var` is a clean constant, so key taint MUST NOT propagate into result!
        if fb.const_value_maps.contains(&obj_var) {
            if let Some(sk) = extract_static_key_bytes(key_node)
                && let Some(entries) = fb.var_dict_entries.get(&obj_var)
                && let Some((_, val_v)) = entries.iter().find(|(k, _)| k == &sk)
                && let Some(cs) = fb.var_const_str.get(val_v).cloned()
            {
                return fb.emit_const_str(&cs, span);
            }
            return fb.emit_unknown_clean(span);
        }
        return emit_load_key_node(fb, obj_var, key_node, span, depth + 1);
    }

    // 7. Binary expression (arithmetic, comparisons, logical, string concat)
    if let Some(res) = try_lower_binary_expr(fb, node, span, depth) {
        return res;
    }

    // 8. Unary expression (`-x`, `!x`, `not x`, `await x`, `&x`, `*x`)
    if let Some(res) = try_lower_unary_expr(fb, node, span, depth) {
        return res;
    }

    // 9a. Rust struct construction literal (`FormData { payload: x, .. }`):
    //     allocate fresh object tmp, store each field key via `OP_STORE_KEY` + `OP_MERGE`,
    //     and record the struct type name so both `FormData { payload: x }.payload` and
    //     `let f = FormData { payload: x }; f.payload` propagate field taint cleanly!
    if fb.language == "rust" && kind == "struct_expression" {
        let obj_var = fb.emit_unknown_clean(span);
        let mut struct_leaf = String::new();
        if let Some(path_n) = child_of_kind(node, "path") {
            let ty_name = node_text(path_n).trim();
            if !ty_name.is_empty() {
                let leaf = ty_name.rsplit("::").next().unwrap_or(ty_name).trim();
                struct_leaf = leaf.to_string();
                fb.var_resolved_type.insert(obj_var, struct_leaf.clone());
            }
        }
        let mut field_bindings: Vec<(String, u16)> = Vec::new();
        let mut fstack = vec![node];
        while let Some(cur) = fstack.pop() {
            if cur.kind() == "struct_expression_field" {
                let fkids: Vec<_> = cur
                    .children()
                    .filter(|c| !node_text(*c).trim().is_empty())
                    .collect();
                if let Some(colon_pos) = fkids.iter().position(|c| node_text(*c).trim() == ":") {
                    if let Some(&fname_n) = fkids.first()
                        && let Some(&fval_n) = fkids.get(colon_pos + 1)
                    {
                        let fname = node_text(fname_n).trim();
                        let fv = lower_expr(fb, fval_n, depth + 1);
                        let raw_field_var = resolve_guarded_target(fb, fval_n)
                            .map(|(v, _, _)| v)
                            .unwrap_or(fv);
                        field_bindings.push((fname.to_string(), raw_field_var));
                        fb.emit(
                            MapleInst {
                                op: OP_STORE_KEY,
                                aux: 1,
                                dst: obj_var,
                                src1: 0,
                                src2: fv,
                                imm: fnv1a_56(fname.as_bytes()),
                            },
                            span,
                        );
                        fb.emit(
                            MapleInst {
                                op: OP_MERGE,
                                aux: 0,
                                dst: obj_var,
                                src1: obj_var,
                                src2: fv,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_merge_metadata(obj_var, obj_var, fv);
                    }
                } else if let Some(&shorthand_n) = fkids.first() {
                    // Shorthand field init: `FormData { payload }` -> key `"payload"` from var `payload`
                    let fname = node_text(shorthand_n).trim();
                    if is_simple_ident(fname) {
                        let fv = fb.get_or_alloc_var(fname);
                        field_bindings.push((fname.to_string(), fv));
                        fb.emit(
                            MapleInst {
                                op: OP_STORE_KEY,
                                aux: 1,
                                dst: obj_var,
                                src1: 0,
                                src2: fv,
                                imm: fnv1a_56(fname.as_bytes()),
                            },
                            span,
                        );
                        fb.emit(
                            MapleInst {
                                op: OP_MERGE,
                                aux: 0,
                                dst: obj_var,
                                src1: obj_var,
                                src2: fv,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_merge_metadata(obj_var, obj_var, fv);
                    }
                }
                continue;
            }
            push_children_rev(&mut fstack, cur);
        }
        if !struct_leaf.is_empty() && !field_bindings.is_empty() {
            fb.rust_struct_lit_bindings
                .insert(obj_var, (struct_leaf, field_bindings));
        }
        return obj_var;
    }

    // 9. Dictionary / Object / Go Map / PHP Associative Array literal (`{"a": x}`, `['a' => 'safe']`, `map[string]bool{...}`)
    if matches!(
        kind,
        "dict"
            | "dictionary"
            | "object"
            | "object_literal"
            | "noncandidate_object"
            | "candidate_object"
            | "map_literal"
    ) || (matches!(kind, "composite_literal" | "named_composite_literal")
        && txt.contains('{')
        && txt.contains(':'))
        || (txt.starts_with('{') && txt.ends_with('}') && txt.contains(':'))
        || (matches!(fb.language, "php" | "php_only")
            && txt.contains("=>")
            && ((txt.starts_with('[') && txt.ends_with(']'))
                || matches!(kind, "array_creation_expression" | "array_literal")))
    {
        return lower_dict_literal(fb, node, span, depth);
    }

    // 10. List / Array / Tuple / Python Set / Comprehension literal (`[a, b]`, `[x for x in xs]`, `(x for x in xs)`, `{a, b}`, `[]`)
    if matches!(
        kind,
        "list"
            | "array"
            | "array_literal"
            | "noncandidate_array"
            | "candidate_array"
            | "array_initializer"
            | "initializer_list"
            | "tuple"
            | "tuple_expression"
            | "tuple_items"
            | "list_literal"
            | "set"
            | "set_literal"
    ) || (txt.starts_with('[') && txt.ends_with(']') && (txt == "[]" || !txt.starts_with("[]")))
        || (fb.language == "python"
            && ((txt.starts_with('{') && txt.ends_with('}') && !txt.contains(':'))
                || find_direct_py_comprehension_clause(node).is_some()))
    {
        return lower_list_literal(fb, node, span, depth);
    }

    // 11. Simple identifier
    if is_ident_kind(kind) || is_simple_ident(txt.trim_start_matches('$')) {
        // Compile-time static directory/file anchors (`__DIR__`, `__FILE__`, `__dirname`)
        if (matches!(fb.language, "php" | "php_only") && matches!(txt, "__DIR__" | "__FILE__"))
            || (matches!(fb.language, "javascript" | "typescript")
                && matches!(txt, "__dirname" | "__filename"))
        {
            return fb.emit_const_str("/__DIR__", span);
        }
        // C/C++ `#define` object-like macro expansion when not shadowed by a local variable
        if is_c_or_cpp(fb.language)
            && !fb.var_ids.contains_key(txt)
            && let Some(mac_val) = fb.file_ctx.c_obj_macros.get(txt)
        {
            if let Some(n) = eval_c_const_int_expr(fb, mac_val) {
                return fb.emit_const_int(n, span);
            }
            if is_quoted_string_literal_text(mac_val) {
                return fb.emit_const_str(&unquote_string(mac_val), span);
            }
        }
        // Module-level ALL_CAPS string constant propagation (`ENVIRONMENT_VARIABLE = "DJANGO_SETTINGS_MODULE"`)
        // when not shadowed by a local variable/parameter in the current function.
        if !fb.var_ids.contains_key(txt)
            && let Some(const_val) = fb.file_ctx.module_const_strs.get(txt)
        {
            return fb.emit_const_str(const_val, span);
        }
        let v = fb.get_or_alloc_var(txt);
        if is_c_or_cpp(fb.language) && !fb.in_sizeof_or_addr && fb.c_uninit_vars.contains(&v) {
            fb.c_uninit_vars.remove(&v);
            fb.push_direct(
                38,
                span,
                format!("Local variable `{txt}` is read before being initialized."),
                txt,
            );
        }
        return v;
    }

    // 11b. Rust compound postfix field / tuple-index access (`FormData { payload: x }.payload`,
    //      `wrapper.0`, `get_pair().0`): lower the receiver expression first and emit `OP_LOAD_KEY`!
    if fb.language == "rust"
        && matches!(
            kind,
            "postfix_expression" | "statement_postfix_expression" | "condition_postfix_expression"
        )
    {
        let pkids: Vec<_> = node
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if pkids.len() == 3 && node_text(pkids[1]).trim() == "." {
            let field_txt = node_text(pkids[2]).trim();
            if !field_txt.is_empty() && field_txt != "await" {
                let obj_var = lower_expr(fb, pkids[0], depth + 1);
                if let Ok(tidx) = field_txt.parse::<usize>()
                    && let Some(items) = fb.var_list_items.get(&obj_var)
                    && let Some(&elem_v) = items.get(tidx)
                {
                    let dst = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_COPY,
                            aux: 0,
                            dst,
                            src1: elem_v,
                            src2: 0,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(dst, elem_v);
                    return dst;
                }
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_LOAD_KEY,
                        aux: 1,
                        dst,
                        src1: obj_var,
                        src2: 0,
                        imm: fnv1a_56(field_txt.as_bytes()),
                    },
                    span,
                );
                // Preserve shell-stdin provenance when accessing `child.stdin`!
                if field_txt == "stdin" && fb.rust_shell_child_vars.contains(&obj_var) {
                    fb.rust_shell_stdin_vars.insert(dst);
                }
                return dst;
            }
        }
    }

    // 12. Field / Member read (`obj.field`, `p->field`, `self.field`, `this.field`, `u.netloc`, `u.hostname`)
    if let Some((obj_text, field_name)) = decompose_field_lhs(txt) {
        let obj_var = fb.get_or_alloc_var(&obj_text);
        if is_c_or_cpp(fb.language) && txt.contains("->") {
            emit_c_deref_checks(fb, obj_var, true, span);
        } else if fb.maybe_null_vars.contains(&obj_var)
            && !txt.contains("?.")
            && !txt.contains("?->")
        {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_CHECK,
                    dst: 22,
                    src1: obj_var,
                    src2: 0,
                    imm: TS_MAYBE_NULL,
                },
                span,
            );
        }
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_LOAD_KEY,
                aux: 1,
                dst,
                src1: obj_var,
                src2: 0,
                imm: fnv1a_56(field_name.as_bytes()),
            },
            span,
        );
        if is_c_or_cpp(fb.language) {
            fb.loaded_field_vars.insert(dst);
        }
        // Class-field provenance: when a peer method reads `this.field` / `self.field` that was
        // populated from an actual tainted source (`ff.source_mask != 0`, e.g. `this.req = request`),
        // seed `dst` so taint flows cleanly. Never forge `BIT_HTTP_PARAM` for plain constructor params!
        if matches!(obj_text.as_str(), "self" | "this" | "$this")
            && !fb.is_constructor
            && let Some(ref cls) = fb.class_name
            && let Some(&ff) = fb.class_field_flows.get(&(cls.clone(), field_name.clone()))
            && ff.source_mask != 0
        {
            let seed_mask =
                ff.source_mask | ALL_INJECTION_HAZ | param_tag_bit(ff.from_ctor_param.unwrap_or(0));
            fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: seed_mask,
                },
                span,
            );
            fb.var_source_mask.insert(dst, seed_mask);
        }
        // Relational projection tracking (`u.netloc`, `u.hostname`, `u.scheme`, `p.parent`, etc.)
        let fl = field_name.to_ascii_lowercase();
        let is_url_host = matches!(fl.as_str(), "netloc" | "hostname" | "host" | "origin");
        let is_url_scheme = matches!(fl.as_str(), "scheme" | "protocol");
        let is_url_comp = is_url_host || is_url_scheme || matches!(fl.as_str(), "port" | "href");
        let is_path_comp = matches!(fl.as_str(), "parent" | "name" | "stem" | "suffix" | "parts");
        if fb.derived_from.contains_key(&obj_var)
            || fb.url_derived_vars.contains(&obj_var)
            || fb.path_vars.contains(&obj_var)
            || is_url_comp
            || is_path_comp
        {
            fb.record_derived_from(dst, obj_var);
            if is_url_comp || fb.url_derived_vars.contains(&obj_var) {
                fb.url_derived_vars.insert(dst);
            }
            if is_url_host {
                fb.url_host_vars.insert(dst);
            } else if is_url_scheme {
                fb.url_scheme_vars.insert(dst);
            }
            if is_path_comp || fb.path_vars.contains(&obj_var) {
                fb.path_vars.insert(dst);
            }
        }
        // Android stdlib non-root app-sandbox directory properties (`context.filesDir`, `context.cacheDir`,
        // `context.externalFilesDir`, `context.noBackupFilesDir`) when receiver is untainted.
        if matches!(
            fl.as_str(),
            "filesdir" | "cachedir" | "externalfilesdir" | "nobackupfilesdir"
        ) && fb.var_source_mask.get(&obj_var).copied().unwrap_or(0) == 0
        {
            fb.trusted_non_root_dir_vars.insert(dst);
            fb.path_vars.insert(dst);
            fb.var_resolved_type.insert(dst, "File".to_string());
        }
        return dst;
    }

    // 12b. Chained field / property read on a compound expression (`new URL(String(data)).hostname`,
    //      `urlparse(x).netloc`, `Path(x).parent`): lower the receiver expression first so
    //      `derived_from`, `url_derived_vars`, `url_host_vars`, and `path_vars` link all the way back to `data`!
    {
        let kids: Vec<_> = node
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if kids.len() == 3
            && matches!(node_text(kids[1]).trim(), "." | "?." | "->" | "?->")
            && is_simple_ident(node_text(kids[2]).trim())
        {
            let obj_var = lower_expr(fb, kids[0], depth + 1);
            let field_name = node_text(kids[2]).trim();
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_LOAD_KEY,
                    aux: 1,
                    dst,
                    src1: obj_var,
                    src2: 0,
                    imm: fnv1a_56(field_name.as_bytes()),
                },
                span,
            );
            let fl = field_name.to_ascii_lowercase();
            let is_url_host = matches!(fl.as_str(), "netloc" | "hostname" | "host" | "origin");
            let is_url_scheme = matches!(fl.as_str(), "scheme" | "protocol");
            let is_url_comp =
                is_url_host || is_url_scheme || matches!(fl.as_str(), "port" | "href");
            let is_path_comp =
                matches!(fl.as_str(), "parent" | "name" | "stem" | "suffix" | "parts");
            if fb.derived_from.contains_key(&obj_var)
                || fb.url_derived_vars.contains(&obj_var)
                || fb.path_vars.contains(&obj_var)
                || is_url_comp
                || is_path_comp
            {
                fb.record_derived_from(dst, obj_var);
                if is_url_comp || fb.url_derived_vars.contains(&obj_var) {
                    fb.url_derived_vars.insert(dst);
                }
                if is_url_host {
                    fb.url_host_vars.insert(dst);
                } else if is_url_scheme {
                    fb.url_scheme_vars.insert(dst);
                }
                if is_path_comp || fb.path_vars.contains(&obj_var) {
                    fb.path_vars.insert(dst);
                }
            }
            if matches!(
                fl.as_str(),
                "filesdir" | "cachedir" | "externalfilesdir" | "nobackupfilesdir"
            ) && fb.var_source_mask.get(&obj_var).copied().unwrap_or(0) == 0
            {
                fb.trusted_non_root_dir_vars.insert(dst);
                fb.path_vars.insert(dst);
                fb.var_resolved_type.insert(dst, "File".to_string());
            }
            return dst;
        }
    }

    // Fallback: merge all referenced identifiers inside complex expressions so taint is never dropped.
    let ids = collect_identifiers_vec(node);
    if ids.is_empty() {
        fb.emit_unknown_clean(span)
    } else {
        let mut acc = fb.get_or_alloc_var(&ids[0]);
        for id in &ids[1..] {
            let next = fb.get_or_alloc_var(id);
            let tmp = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: tmp,
                    src1: acc,
                    src2: next,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(tmp, acc, next);
            acc = tmp;
        }
        acc
    }
}

fn try_lower_ternary_expr(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> Option<u16> {
    let kids: Vec<_> = node
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    // PHP Elvis operator (`a ?: b`) parses as 4 children `[lhs, "?", ":", rhs]`.
    if kids.len() == 4 && node_text(kids[1]).trim() == "?" && node_text(kids[2]).trim() == ":" {
        let lhs = lower_expr(fb, kids[0], depth + 1);
        let rhs = lower_expr(fb, kids[3], depth + 1);
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst,
                src1: lhs,
                src2: rhs,
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(dst, lhs, rhs);
        if fb.url_derived_vars.contains(&lhs)
            && fb.var_const_str.get(&rhs).is_some_and(String::is_empty)
        {
            fb.url_derived_vars.insert(dst);
            fb.record_derived_from(dst, lhs);
            if fb.url_host_vars.contains(&lhs) {
                fb.url_host_vars.insert(dst);
            }
            if fb.url_scheme_vars.contains(&lhs) {
                fb.url_scheme_vars.insert(dst);
            }
        }
        return Some(dst);
    }
    if kids.len() != 5 {
        return None;
    }
    let (cond_node, true_node, false_node) =
        if node_text(kids[1]).trim() == "?" && node_text(kids[3]).trim() == ":" {
            (kids[0], kids[2], kids[4])
        } else if node_text(kids[1]).trim() == "if" && node_text(kids[3]).trim() == "else" {
            // Python ternary: `true_expr if cond else false_expr`
            (kids[2], kids[0], kids[4])
        } else {
            return None;
        };

    let cond_var = lower_expr(fb, cond_node, depth + 1);
    let guards = extract_guard_sanitizers(fb, cond_node);

    // Constant-fold ternary immediately when `cond_var` is a known concrete int/bool
    if let Some(&c) = fb.var_const_int.get(&cond_var) {
        return if c != 0 {
            Some(lower_expr(fb, true_node, depth + 1))
        } else {
            Some(lower_expr(fb, false_node, depth + 1))
        };
    }

    // Build real CFG diamond so `OP_BRANCH_CONST` folds runtime constants AND guards apply to
    // the validated arm without polluting the unvalidated arm!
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
    let res_var = fb.alloc_tmp();

    fb.switch_to(then_blk);
    for g in &guards {
        if g.on_true {
            emit_guard_spec(fb, g, span);
        }
    }
    let tv = lower_expr(fb, true_node, depth + 1);
    fb.emit(
        MapleInst {
            op: OP_COPY,
            aux: 0,
            dst: res_var,
            src1: tv,
            src2: 0,
            imm: 0,
        },
        span,
    );
    let then_tail = fb.cur_block;
    let then_snap = fb.snapshot_flow_state();
    fb.connect_fallthrough(then_tail, merge_blk);

    fb.restore_flow_state(&pre_snap);
    fb.switch_to(else_blk);
    for g in &guards {
        if !g.on_true {
            emit_guard_spec(fb, g, span);
        }
    }
    let fv = lower_expr(fb, false_node, depth + 1);
    fb.emit(
        MapleInst {
            op: OP_COPY,
            aux: 0,
            dst: res_var,
            src1: fv,
            src2: 0,
            imm: 0,
        },
        span,
    );
    let else_tail = fb.cur_block;
    let else_snap = fb.snapshot_flow_state();
    fb.connect_fallthrough(else_tail, merge_blk);

    fb.join_flow_states(&then_snap, &else_snap);
    fb.switch_to(merge_blk);
    // Chained & ternary derived-URL validation linkage (Challenger 4.4 / Red-Team 3):
    // ONLY propagate when ONE branch is a URL component and the OTHER branch is literally `""`
    // (empty string fallback, e.g. `parsed.getHost() == null ? "" : parsed.getHost()`).
    // Check `then_snap`/`else_snap` directly because `join_flow_states` intersects away branch-local
    // temporary constants! NEVER unwrap `isAdmin ? "safe" : cmd` or `cond ? u1.host : u2.host`!
    let tv_is_empty = then_snap
        .var_const_str
        .get(&tv)
        .is_some_and(String::is_empty);
    let fv_is_empty = else_snap
        .var_const_str
        .get(&fv)
        .is_some_and(String::is_empty);
    if fb.url_derived_vars.contains(&tv) && fv_is_empty {
        fb.url_derived_vars.insert(res_var);
        if fb.url_host_vars.contains(&tv) {
            fb.url_host_vars.insert(res_var);
        }
        if fb.url_scheme_vars.contains(&tv) {
            fb.url_scheme_vars.insert(res_var);
        }
        fb.record_derived_from(res_var, tv);
    } else if fb.url_derived_vars.contains(&fv) && tv_is_empty {
        fb.url_derived_vars.insert(res_var);
        if fb.url_host_vars.contains(&fv) {
            fb.url_host_vars.insert(res_var);
        }
        if fb.url_scheme_vars.contains(&fv) {
            fb.url_scheme_vars.insert(res_var);
        }
        fb.record_derived_from(res_var, fv);
    }
    Some(res_var)
}

/// Lowers a Rust block or expression in value position (e.g. an arm of `if_expression` or
/// `match_expression`), lowering all leading statements and returning the trailing `block_tail`
/// expression's variable if the block did not terminate.
pub(super) fn lower_rust_block_value(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    depth: u32,
) -> Option<u16> {
    if depth > 128 || fb.is_cur_terminated() {
        return None;
    }
    let kind = node.kind();
    if kind == "match_arm_return_expression" || is_return_node(node) {
        lower_return(fb, node, depth + 1);
        return None;
    }
    if is_terminating_jump_node(node) {
        lower_terminating_jump(fb, node, depth + 1);
        return None;
    }
    if kind == "match_arm_value" {
        if let Some(inner) = node.children().find(|c| !node_text(*c).trim().is_empty()) {
            return lower_rust_block_value(fb, inner, depth + 1);
        }
        return None;
    }
    if kind == "if_expression" || (fb.language == "rust" && kind == "if_statement") {
        return Some(lower_if_expr(fb, node, node_span(node), depth + 1));
    }
    if matches!(kind, "match_expression" | "bare_match_expression") {
        return Some(lower_match_expr(fb, node, node_span(node), depth + 1));
    }
    if !is_block_container(kind) {
        return Some(lower_expr(fb, node, depth + 1));
    }

    let (leading_stmts, tail_node) = flatten_rust_block_items(node);
    for child in leading_stmts {
        if fb.is_cur_terminated() {
            break;
        }
        lower_stmt(fb, child, depth + 1);
    }
    if fb.is_cur_terminated() {
        return None;
    }
    tail_node.and_then(|t| lower_rust_block_value(fb, t, depth + 1))
}

/// Lowers a Rust value-returning `if cond { a } else { b }` expression branch-sensitively,
/// copying each branch's trailing expression into a fresh merged result variable.
fn lower_if_expr(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let kids: Vec<_> = node
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    let mut cond_node = None;
    let mut then_body = None;
    let mut else_node = None;
    let mut saw_else = false;
    for &ch in &kids {
        let ct = node_text(ch).trim();
        if matches!(ct, "if" | "(" | ")" | "") {
            continue;
        }
        if ct == "else" {
            saw_else = true;
            continue;
        }
        if saw_else {
            else_node = Some(ch);
            break;
        }
        if cond_node.is_none() {
            cond_node = Some(ch);
        } else if then_body.is_none() {
            then_body = Some(ch);
        }
    }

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
    let res_var = fb.alloc_tmp();

    // True branch
    fb.switch_to(then_blk);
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
    let then_val = then_body.and_then(|tb| lower_rust_block_value(fb, tb, depth + 1));
    if let Some(tv) = then_val {
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: res_var,
                src1: tv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(res_var, tv);
    }
    let then_tail = fb.cur_block;
    let then_term = fb.is_cur_terminated();
    let then_snap = fb.snapshot_flow_state();
    fb.connect_fallthrough(then_tail, merge_blk);

    // False branch
    fb.restore_flow_state(&pre_snap);
    fb.switch_to(else_blk);
    for g in &guards {
        if !g.on_true {
            emit_guard_spec(fb, g, span);
        }
    }
    let else_val = else_node.and_then(|eb| lower_rust_block_value(fb, eb, depth + 1));
    if let Some(fv) = else_val {
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: res_var,
                src1: fv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(res_var, fv);
    }
    let else_tail = fb.cur_block;
    let else_term = fb.is_cur_terminated();
    let else_snap = fb.snapshot_flow_state();
    fb.connect_fallthrough(else_tail, merge_blk);

    if let Some(c) = cond_const {
        if c != 0 {
            fb.restore_flow_state(&then_snap);
        } else {
            fb.restore_flow_state(&else_snap);
        }
    } else if then_term && !else_term {
        fb.restore_flow_state(&else_snap);
    } else if !then_term && else_term {
        fb.restore_flow_state(&then_snap);
    } else {
        fb.join_flow_states(&then_snap, &else_snap);
    }
    fb.switch_to(merge_blk);
    res_var
}

/// Lowers a Rust value-returning `match expr { pat => val, ... }` expression into a merged
/// result variable, binding pattern variables from the scrutinee in each arm.
fn lower_match_expr(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let mut scrut_node = None;
    let mut arms = Vec::new();
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if matches!(ck, "match_arm" | "block_match_arm") {
            arms.push(cur);
            continue;
        }
        if cur.byte_range() == node.byte_range() {
            let mut to_push = Vec::new();
            for ch in cur.children() {
                let t = node_text(ch).trim();
                if matches!(t, "match" | "{" | "}" | "") {
                    continue;
                }
                if scrut_node.is_none() && !ch.kind().contains("arm") {
                    scrut_node = Some(ch);
                } else {
                    to_push.push(ch);
                }
            }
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
    if arms.is_empty() {
        return scrut_var;
    }

    let merge_blk = fb.new_block();
    let res_var = fb.alloc_tmp();
    let pre_snap = fb.snapshot_flow_state();
    let scrut_const_str = fb.var_const_str.get(&scrut_var).cloned();
    let scrut_const_int = fb.var_const_int.get(&scrut_var).copied();
    let mut matched_snap: Option<Box<FlowSnapshot>> = None;

    for arm in arms {
        let aspan = node_span(arm);
        let mut head_node = None;
        let mut val_node = None;
        let mut saw_arrow = false;
        for ch in arm.children() {
            let t = node_text(ch).trim();
            if t.is_empty() {
                continue;
            }
            if t == "=>" {
                saw_arrow = true;
                continue;
            }
            if !saw_arrow {
                head_node = Some(ch);
            } else {
                val_node = Some(ch);
            }
        }
        let head_txt = head_node.map(|h| node_text(h).trim()).unwrap_or("_");
        let is_wildcard = head_txt == "_";
        let bound_names = head_node
            .map(extract_rust_pattern_idents)
            .unwrap_or_default();

        let arm_blk = fb.new_block();
        let next_blk = fb.new_block();
        let mut arm_matches = false;

        if !is_wildcard
            && let Some(hn) = head_node
            && (is_quoted_string_literal_text(head_txt) || head_txt.parse::<i64>().is_ok())
        {
            let pat_var = lower_expr(fb, hn, depth + 1);
            arm_matches = match (&scrut_const_str, scrut_const_int) {
                (Some(ss), _) => fb.var_const_str.get(&pat_var).is_some_and(|ps| ps == ss),
                (_, Some(si)) => fb.var_const_int.get(&pat_var).is_some_and(|&pi| pi == si),
                _ => false,
            };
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
                aspan,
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
                aspan,
            );
            fb.set_branch_edges(test_blk, arm_blk, next_blk);
        } else {
            let test_blk = fb.cur_block;
            if is_wildcard {
                fb.connect_fallthrough(test_blk, arm_blk);
            } else {
                let cond_v = fb.emit_unknown_clean(aspan);
                fb.emit(
                    MapleInst {
                        op: OP_BRANCH_CONST,
                        aux: 0,
                        dst: 0,
                        src1: cond_v,
                        src2: 0,
                        imm: 0,
                    },
                    aspan,
                );
                fb.set_branch_edges(test_blk, arm_blk, next_blk);
            }
        }

        fb.restore_flow_state(&pre_snap);
        fb.switch_to(arm_blk);
        for bn in &bound_names {
            let dst = fb.get_or_alloc_var(bn);
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: scrut_var,
                    src2: 0,
                    imm: 0,
                },
                aspan,
            );
            fb.emit_copy_metadata(dst, scrut_var);
        }
        if let Some(vn) = val_node
            && let Some(av) = lower_rust_block_value(fb, vn, depth + 1)
        {
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst: res_var,
                    src1: av,
                    src2: 0,
                    imm: 0,
                },
                aspan,
            );
            fb.emit_copy_metadata(res_var, av);
        }
        if (arm_matches
            || (is_wildcard && (scrut_const_str.is_some() || scrut_const_int.is_some())))
            && matched_snap.is_none()
            && !fb.is_cur_terminated()
        {
            matched_snap = Some(fb.snapshot_flow_state());
        }
        let atail = fb.cur_block;
        fb.connect_fallthrough(atail, merge_blk);

        fb.restore_flow_state(&pre_snap);
        fb.switch_to(next_blk);
    }

    let tail = fb.cur_block;
    fb.connect_fallthrough(tail, merge_blk);
    if let Some(ms) = matched_snap {
        fb.restore_flow_state(&ms);
    } else {
        let cur_snap = fb.snapshot_flow_state();
        fb.join_flow_states(&pre_snap, &cur_snap);
    }
    fb.switch_to(merge_blk);
    res_var
}

fn try_lower_binary_expr(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> Option<u16> {
    let kids: Vec<_> = node.children().collect();
    if kids.len() < 3 {
        return None;
    }

    // Python concrete `sub in s` membership expression
    if fb.language == "python" && kids.len() == 3 && node_text(kids[1]).trim() == "in" {
        let lhs = lower_expr(fb, kids[0], depth + 1);
        let rhs = lower_expr(fb, kids[2], depth + 1);
        if let (Some(sub), Some(hay)) = (
            fb.var_const_str.get(&lhs).cloned(),
            fb.var_const_str.get(&rhs).cloned(),
        ) && sub.len() <= 128
            && hay.len() <= 128
        {
            return Some(fb.emit_const_int(i64::from(hay.contains(&sub)), span));
        }
        return None;
    }

    // Find binary operator tokens among direct children (handles both 3-child `[a, op, b]`
    // and flattened left-associative spines `[a, op1, b, op2, c]`).
    let mut ops: Vec<(usize, &str)> = Vec::new();
    for (idx, &k) in kids.iter().enumerate() {
        if idx == 0 || idx + 1 == kids.len() {
            continue;
        }
        let op = node_text(k).trim();
        if is_binary_op(fb.language, op) {
            ops.push((idx, op));
        }
    }
    if ops.is_empty() {
        return None;
    }

    // C/C++ `sizeof(arr) / sizeof(arr[0])` or `sizeof(arr) / sizeof(T)` -> known array element count!
    if is_c_or_cpp(fb.language)
        && ops.len() == 1
        && ops[0].1 == "/"
        && node_text(kids[0]).trim().starts_with("sizeof")
        && node_text(kids[ops[0].0 + 1]).trim().starts_with("sizeof")
        && let Some(cap) = try_eval_c_sizeof_buf_cap(fb, kids[0])
    {
        let dst = fb.emit_const_int(cap, span);
        fb.c_unsigned_vars.insert(dst);
        return Some(dst);
    }

    // Lower leftmost operand
    let lhs_first_txt = node_text(kids[0]).trim();
    let mut acc = lower_expr(fb, kids[0], depth + 1);
    for &(op_idx, op_str) in &ops {
        let rhs_node = kids[op_idx + 1];
        let rhs_txt = node_text(rhs_node).trim();
        let prev_cond_rhs = fb.in_conditional_rhs;
        if matches!(op_str, "&&" | "||" | "and" | "or" | "??" | "?:") {
            fb.in_conditional_rhs = true;
        }
        let rhs = lower_expr(fb, rhs_node, depth + 1);
        fb.in_conditional_rhs = prev_cond_rhs;

        // C++ iostream & stringstream insertion/extraction operators (`std::cin >> x`,
        // `ss << data`, CGI `std::cout << "Content-Type: text/html\r\n\r\n" << html`,
        // CGI `std::cout << "Location: " << url`):
        if fb.language == "cpp" && matches!(op_str, "<<" | ">>") {
            let lhs_norm = lhs_first_txt.trim();
            if op_str == ">>"
                && (matches!(lhs_norm, "std::cin" | "cin") || fb.var_is_cin_stream.contains(&acc))
            {
                if is_simple_ident(rhs_txt) {
                    let target_v = fb.get_or_alloc_var(rhs_txt);
                    let mask =
                        c_augment_source_mask("cpp", maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ);
                    fb.emit(
                        MapleInst {
                            op: OP_SOURCE,
                            aux: 0,
                            dst: target_v,
                            src1: 0,
                            src2: 0,
                            imm: mask,
                        },
                        span,
                    );
                    fb.var_source_mask.insert(target_v, mask);
                }
                let dst = fb.emit_unknown_clean(span);
                fb.var_is_cin_stream.insert(dst);
                acc = dst;
                continue;
            }
            if op_str == "<<" {
                let is_cout = matches!(lhs_norm, "std::cout" | "cout")
                    || fb.var_is_cout_stream.contains(&acc);
                if is_cout {
                    let rhs_const_opt = fb.var_const_str.get(&rhs).cloned();
                    let mut is_redirect_prefix = fb.cgi_redirect_stream_vars.contains(&acc);
                    if let Some(ref s) = rhs_const_opt {
                        let sl = s.to_ascii_lowercase();
                        if sl.contains("content-type:") && sl.contains("text/html") {
                            fb.cgi_html_stdout = true;
                        }
                        if is_cgi_redirect_header_text(&sl) {
                            is_redirect_prefix = true;
                        }
                    }
                    if fb.cgi_html_stdout && !matches!(rhs_txt, "std::endl" | "endl") {
                        emit_sink_inst(fb, 3, HAZ_XSS, None, rhs, span);
                    }
                    if (is_redirect_prefix || fb.cgi_redirect_header_vars.contains(&rhs))
                        && !matches!(rhs_txt, "std::endl" | "endl")
                        && rhs_const_opt.is_none()
                    {
                        emit_sink_inst(fb, 11, HAZ_REDIRECT, None, rhs, span);
                    }
                    let dst = fb.emit_unknown_clean(span);
                    fb.var_is_cout_stream.insert(dst);
                    if is_redirect_prefix && rhs_const_opt.is_some() {
                        fb.cgi_redirect_stream_vars.insert(dst);
                    }
                    acc = dst;
                    continue;
                }
                // `std::stringstream` / `std::ostringstream`: `ss << a << b` merges into `ss`!
                let ss_target = fb.var_sstream_target.get(&acc).copied().or_else(|| {
                    if is_simple_ident(lhs_norm)
                        && fb.lookup_var_type(Some(lhs_norm)).is_some_and(|t| {
                            let tl = t.to_ascii_lowercase();
                            tl.contains("stringstream") || tl.contains("ostringstream")
                        })
                    {
                        Some(fb.get_or_alloc_var(lhs_norm))
                    } else {
                        None
                    }
                });
                if let Some(svar) = ss_target {
                    fb.emit(
                        MapleInst {
                            op: OP_MERGE,
                            aux: MERGE_STR_CONCAT,
                            dst: svar,
                            src1: svar,
                            src2: rhs,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_merge_metadata(svar, svar, rhs);
                    let dst = fb.emit_unknown_clean(span);
                    fb.var_sstream_target.insert(dst, svar);
                    acc = dst;
                    continue;
                }
            }
        }

        // Null-coalescing `a ?? b` / Elvis `a ?: b` (PHP / JS / TS / C#) merges left & right
        // without falling back to raw child-identifier scanning (which would leak subscript key taint!).
        if matches!(op_str, "??" | "?:") {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: acc,
                    src2: rhs,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, acc, rhs);
            if fb.url_derived_vars.contains(&acc)
                && fb.var_const_str.get(&rhs).is_some_and(String::is_empty)
            {
                fb.url_derived_vars.insert(dst);
                fb.record_derived_from(dst, acc);
                if fb.url_host_vars.contains(&acc) {
                    fb.url_host_vars.insert(dst);
                }
                if fb.url_scheme_vars.contains(&acc) {
                    fb.url_scheme_vars.insert(dst);
                }
            }
            acc = dst;
            continue;
        }
        // Python `Path(base) / bar` / `pathlib.Path(base) / bar` path join operator
        let py_lhs_is_path = fb.language == "python"
            && (fb.path_vars.contains(&acc)
                || fb.path_vars.contains(&rhs)
                || fb.lookup_var_type(Some(lhs_first_txt)).is_some_and(|t| {
                    matches!(
                        t.as_str(),
                        "Path" | "pathlib.Path" | "PurePath" | "PosixPath" | "WindowsPath"
                    )
                })
                || lhs_first_txt.starts_with("Path(")
                || lhs_first_txt.starts_with("pathlib.Path(")
                || lhs_first_txt.starts_with("PurePath(")
                || lhs_first_txt.starts_with("pathlib.PurePath("));
        if fb.language == "python" && op_str == "/" && py_lhs_is_path {
            let slash = fb.emit_const_str("/", span);
            let mid = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: MERGE_STR_CONCAT,
                    dst: mid,
                    src1: acc,
                    src2: slash,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(mid, acc, slash);
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: MERGE_STR_CONCAT,
                    dst,
                    src1: mid,
                    src2: rhs,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, mid, rhs);
            fb.path_vars.insert(dst);
            fb.var_resolved_type.insert(dst, "pathlib.Path".to_string());
            if !fb.var_const_str.contains_key(&rhs) {
                fb.record_derived_from(dst, rhs);
            } else {
                fb.record_derived_from(dst, acc);
            }
            acc = dst;
            continue;
        }

        // PHP `+` binary operator: NEVER string concat (that's `.`).
        // Narrow to numeric scalar ONLY when at least one operand is proven numeric scalar AND
        // neither operand is a known array/dict/superglobal (preserving array union `[] + $_GET`!).
        if matches!(fb.language, "php" | "php_only") && op_str == "+" {
            let lhs_arr = is_php_known_array_expr(fb, acc, lhs_first_txt);
            let rhs_arr = is_php_known_array_expr(fb, rhs, rhs_txt);
            let merged = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: merged,
                    src1: acc,
                    src2: rhs,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(merged, acc, rhs);
            if !lhs_arr
                && !rhs_arr
                && (is_php_proven_numeric_scalar(fb, acc, lhs_first_txt)
                    || is_php_proven_numeric_scalar(fb, rhs, rhs_txt))
            {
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
                let dst = fb.alloc_tmp();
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
                if let Some(&p) = fb.var_param_origin.get(&merged) {
                    fb.var_param_origin.insert(dst, p);
                }
                let prev = fb.var_sanitize_mask.get(&merged).copied().unwrap_or(0);
                fb.var_sanitize_mask.insert(dst, prev | ALL_INJECTION_HAZ);
                fb.var_numeric_scalar.insert(dst);
                acc = dst;
            } else {
                // Propagate dictionary entries on array union `$a + $b` (LHS wins on key collisions in PHP)
                let mut combined = fb.var_dict_entries.get(&acc).cloned().unwrap_or_default();
                if let Some(rhs_entries) = fb.var_dict_entries.get(&rhs) {
                    for (k, v) in rhs_entries {
                        if !combined.iter().any(|(ek, _)| ek == k) {
                            combined.push((k.clone(), *v));
                        }
                    }
                }
                if !combined.is_empty() {
                    fb.var_dict_entries.insert(merged, combined);
                }
                acc = merged;
            }
            continue;
        }

        // Python / Ruby printf-style string formatting: `"SELECT * FROM t WHERE x = '%s'" % arg`
        if op_str == "%"
            && matches!(fb.language, "python" | "ruby")
            && let Some(fmt_str) = fb.var_const_str.get(&acc).cloned()
        {
            let val_args: Vec<u16> = fb
                .var_list_items
                .get(&rhs)
                .filter(|items| !items.is_empty())
                .cloned()
                .unwrap_or_else(|| vec![rhs]);
            let (parts, used_count) =
                split_format_parts_with_coercion(fb, &fmt_str, &val_args, span);
            let mut fmt_acc = emit_interleaved_str_parts(fb, &parts, span);
            for &extra_v in val_args.iter().skip(used_count) {
                let tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: tmp,
                        src1: fmt_acc,
                        src2: extra_v,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(tmp, fmt_acc, extra_v);
                fmt_acc = tmp;
            }
            fb.var_const_str.remove(&fmt_acc);
            acc = fmt_acc;
            continue;
        }

        let is_str_concat = (op_str == "+"
            && !matches!(fb.language, "php" | "php_only")
            && (fb.var_const_str.contains_key(&acc)
                || fb.var_const_str.contains_key(&rhs)
                || fb.var_str_flags.contains_key(&acc)
                || fb.var_str_flags.contains_key(&rhs)))
            || (op_str == "." && matches!(fb.language, "php" | "php_only"));

        if is_str_concat {
            // Concrete small-string concatenation (`"a" + "b"` -> `"ab"`)
            if let (Some(ls), Some(rs)) = (
                fb.var_const_str.get(&acc).cloned(),
                fb.var_const_str.get(&rhs).cloned(),
            ) && ls.len() + rs.len() <= 2048
            {
                let joined = format!("{ls}{rs}");
                acc = fb.emit_const_str(&joined, span);
                continue;
            }
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: MERGE_STR_CONCAT,
                    dst,
                    src1: acc,
                    src2: rhs,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, acc, rhs);
            if is_c_or_cpp(fb.language)
                && (fb.cgi_redirect_header_vars.contains(&acc)
                    || fb
                        .var_const_str
                        .get(&acc)
                        .is_some_and(|s| is_cgi_redirect_header_text(&s.to_ascii_lowercase())))
            {
                fb.cgi_redirect_header_vars.insert(dst);
            }
            if matches!(op_str, "+" | ".")
                && is_var_clean_non_root_base(fb, acc)
                && is_dir_sep_rhs_expr(fb, rhs, rhs_txt)
            {
                let base_param_opt = fb.typed_dir_param_vars.contains(&acc).then_some(acc);
                fb.trusted_base_prefix_with_sep_vars
                    .insert(dst, base_param_opt);
            }

            // Body-Driven Closed-Delimiter Token Synthesis (concrete & symbolic):
            //   Step 1: `open_D + escape_D(x)` -> records `var_open_delim[dst] = close_D`
            //   Step 2: `(open_D + escape_D(x)) + close_D` -> mathematically closed quoted token!
            //           Emits `OP_SANITIZE(HAZ_SQLI)` + `OP_CHARSET_INTERSECT(alnum + '_')` with ZERO
            //           function-name matching.
            let mut closed_delim_token = false;
            if let Some(expected_close) = fb.var_open_delim.get(&acc).cloned() {
                let rhs_matches_close = match &expected_close {
                    EscapedDelim::Byte(cb) => fb
                        .var_const_str
                        .get(&rhs)
                        .is_some_and(|s| s.as_bytes() == [*cb]),
                    EscapedDelim::Symbolic(sym) => rhs_txt.trim() == sym.as_str(),
                };
                if rhs_matches_close {
                    closed_delim_token = true;
                }
            }
            if closed_delim_token {
                let san = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: san,
                        src1: dst,
                        src2: 0,
                        imm: HAZ_SQLI,
                    },
                    span,
                );
                fb.emit_copy_metadata(san, dst);
                let prev_san = fb.var_sanitize_mask.get(&dst).copied().unwrap_or(0);
                fb.var_sanitize_mask.insert(san, prev_san | HAZ_SQLI);
                let ident_cs = MapleCharSet128::alnum().with_byte(b'_');
                let mask_idx = fb.intern_charset_mask(ident_cs);
                let narrowed = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_CHARSET_INTERSECT,
                        aux: 0,
                        dst: narrowed,
                        src1: san,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
                fb.emit_copy_metadata(narrowed, san);
                fb.var_open_delim.remove(&narrowed);
                fb.var_escaped_delim.remove(&narrowed);
                acc = narrowed;
                continue;
            }
            if let Some(rhs_esc) = fb.var_escaped_delim.get(&rhs).cloned() {
                let lhs_opens_delim = match &rhs_esc {
                    EscapedDelim::Byte(cb) => fb.var_const_str.get(&acc).is_some_and(|s| {
                        let expected_open = if *cb == b']' { b'[' } else { *cb };
                        s.as_bytes() == [expected_open]
                    }),
                    EscapedDelim::Symbolic(sym) => lhs_first_txt.trim() == sym.as_str(),
                };
                if lhs_opens_delim {
                    fb.var_open_delim.insert(dst, rhs_esc);
                }
            }
            acc = dst;
        } else if let Some(bin_aux) = map_binary_op(op_str) {
            if is_c_or_cpp(fb.language) {
                // CWE-253 Incorrect Check of Function Return Value (`rule_id = 34`):
                // comparing a pointer-returning call/var (`malloc`, `fopen`, `fgets`, `getenv`, ...)
                // or an unsigned/size_t value (`fread`, `strlen`, `unsigned int`) against `< 0`!
                let is_lt_zero =
                    (bin_aux == BIN_LT && rhs_txt == "0") || (bin_aux == BIN_LE && rhs_txt == "-1");
                let is_zero_gt = (bin_aux == BIN_GT && lhs_first_txt == "0")
                    || (bin_aux == BIN_GE && lhs_first_txt == "-1");
                if is_lt_zero
                    && (fb.c_ptr_return_vars.contains(&acc) || fb.c_unsigned_vars.contains(&acc))
                {
                    let detail = if fb.c_ptr_return_vars.contains(&acc) {
                        "Pointer-returning C function result compared with `< 0` instead of `== NULL`."
                    } else {
                        "Unsigned return value or variable compared with `< 0` (always false)."
                    };
                    fb.push_direct(34, span, detail.to_string(), node_text(node));
                } else if is_zero_gt
                    && (fb.c_ptr_return_vars.contains(&rhs) || fb.c_unsigned_vars.contains(&rhs))
                {
                    let detail = if fb.c_ptr_return_vars.contains(&rhs) {
                        "Pointer-returning C function result compared with `< 0` instead of `== NULL`."
                    } else {
                        "Unsigned return value or variable compared with `< 0` (always false)."
                    };
                    fb.push_direct(34, span, detail.to_string(), node_text(node));
                }

                // CWE-761 Pointer arithmetic `p + k` / `p - k` (non-zero offset on pointer)
                if matches!(bin_aux, BIN_ADD | BIN_SUB)
                    && (fb.heap_alloc_vars.contains(&acc) || fb.c_ptr_vars.contains(&acc))
                    && fb.var_const_int.get(&rhs) != Some(&0)
                {
                    let dst = fb.alloc_tmp();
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
                    // An offset pointer (`cur = base + 4`) is NOT an independent heap allocation
                    // (do not false-positive CWE-401 when `base` is freed!), and DOES carry `TS_PTR_OFFSET`.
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
                    fb.c_ptr_vars.insert(dst);
                    acc = dst;
                    continue;
                }

                if matches!(bin_aux, BIN_DIV | BIN_MOD) {
                    fb.emit(
                        MapleInst {
                            op: OP_INT_CHECK,
                            aux: INT_CHECK_NONZERO,
                            dst: 28,
                            src1: rhs,
                            src2: 0,
                            imm: HAZ_MEM_OOB,
                        },
                        span,
                    );
                    // Descending loop induction var reaching 0 (`for (i = n-1; i >= 0; --i) { 100 / i; }`)
                    if fb.loop_var_min_const.get(&rhs) == Some(&0) {
                        let zero_v = fb.emit_const_int(0, span);
                        fb.emit(
                            MapleInst {
                                op: OP_INT_CHECK,
                                aux: INT_CHECK_NONZERO,
                                dst: 28,
                                src1: zero_v,
                                src2: 0,
                                imm: HAZ_MEM_OOB,
                            },
                            span,
                        );
                    }
                }
            }
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CONST_BINOP,
                    aux: bin_aux,
                    dst,
                    src1: acc,
                    src2: rhs,
                    imm: 0,
                },
                span,
            );
            // Concrete integer / string-equality folding into `var_const_int`
            if let (Some(&li), Some(&ri)) = (fb.var_const_int.get(&acc), fb.var_const_int.get(&rhs))
                && let Some(folded) = eval_const_int_binop(bin_aux, li, ri)
            {
                fb.var_const_int.insert(dst, folded);
            } else if matches!(bin_aux, BIN_EQ | BIN_NE)
                && let (Some(ls), Some(rs)) =
                    (fb.var_const_str.get(&acc), fb.var_const_str.get(&rhs))
            {
                let eq = ls == rs;
                fb.var_const_int
                    .insert(dst, i64::from(if bin_aux == BIN_EQ { eq } else { !eq }));
            }
            // C/C++ bitmask & unsigned-modulo non-negative upper-bound proof (`atoi(data) & 7`,
            // `idx & (N - 1)`, `(unsigned)idx % N`): proves `0 <= dst <= ub` for bounds checks!
            if is_c_or_cpp(fb.language) {
                if bin_aux == BIN_AND {
                    if let Some(&mask) = fb
                        .var_const_int
                        .get(&rhs)
                        .or_else(|| fb.var_const_int.get(&acc))
                        && mask >= 0
                    {
                        fb.var_nonneg_upper_bound.insert(dst, mask);
                    }
                } else if bin_aux == BIN_MOD
                    && let Some(&modulus) = fb.var_const_int.get(&rhs)
                    && modulus > 0
                    && (fb.c_unsigned_vars.contains(&acc)
                        || fb.var_nonneg_upper_bound.contains_key(&acc))
                {
                    fb.var_nonneg_upper_bound.insert(dst, modulus - 1);
                }
            }
            // Propagate descending-loop minimum bound (`i - 1` when `min(i) == 0` -> `min = -1`)
            if is_c_or_cpp(fb.language)
                && let Some(&lmin) = fb.loop_var_min_const.get(&acc)
                && let Some(&ri) = fb.var_const_int.get(&rhs)
            {
                if bin_aux == BIN_SUB {
                    fb.loop_var_min_const.insert(dst, lmin.saturating_sub(ri));
                } else if bin_aux == BIN_ADD {
                    fb.loop_var_min_const.insert(dst, lmin.saturating_add(ri));
                }
            }
            // CWE-190 Signed 32-bit Integer Overflow check (`rule_id = 31`, `INT_CHECK_I32_RANGE`):
            // fires in hardware assembly ONLY when `dst` folds to a `CONST_INT` outside `i32::MIN..=i32::MAX`!
            if is_c_or_cpp(fb.language)
                && matches!(bin_aux, BIN_ADD | BIN_SUB | BIN_MUL)
                && !fb.c_unsigned_vars.contains(&acc)
                && !fb.c_unsigned_vars.contains(&rhs)
                && !fb.heap_alloc_vars.contains(&acc)
                && !fb.c_ptr_vars.contains(&acc)
            {
                fb.emit(
                    MapleInst {
                        op: OP_INT_CHECK,
                        aux: INT_CHECK_I32_RANGE,
                        dst: 31,
                        src1: dst,
                        src2: 0,
                        imm: HAZ_MEM_OOB,
                    },
                    span,
                );
            }
            if let Some(&p) = fb
                .var_param_origin
                .get(&acc)
                .or_else(|| fb.var_param_origin.get(&rhs))
            {
                fb.var_param_origin.insert(dst, p);
            }
            acc = dst;
        } else {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: acc,
                    src2: rhs,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, acc, rhs);
            if matches!(op_str, "||" | "or")
                && fb.url_derived_vars.contains(&acc)
                && fb.var_const_str.get(&rhs).is_some_and(String::is_empty)
            {
                fb.record_derived_from(dst, acc);
                if fb.url_host_vars.contains(&acc) {
                    fb.url_host_vars.insert(dst);
                }
                if fb.url_scheme_vars.contains(&acc) {
                    fb.url_scheme_vars.insert(dst);
                }
            }
            acc = dst;
        }
    }

    Some(acc)
}

fn eval_const_int_binop(aux: u8, l: i64, r: i64) -> Option<i64> {
    match aux {
        BIN_ADD => Some(l.wrapping_add(r)),
        BIN_SUB => Some(l.wrapping_sub(r)),
        BIN_MUL => Some(l.wrapping_mul(r)),
        BIN_DIV => (r != 0).then(|| l.wrapping_div(r)),
        BIN_MOD => (r != 0).then(|| l.wrapping_rem(r)),
        BIN_EQ => Some(i64::from(l == r)),
        BIN_NE => Some(i64::from(l != r)),
        BIN_LT => Some(i64::from(l < r)),
        BIN_LE => Some(i64::from(l <= r)),
        BIN_GT => Some(i64::from(l > r)),
        BIN_GE => Some(i64::from(l >= r)),
        BIN_AND => Some(l & r),
        BIN_OR => Some(l | r),
        BIN_XOR => Some(l ^ r),
        _ => None,
    }
}

fn try_lower_unary_expr(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> Option<u16> {
    let kids: Vec<_> = node
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    if kids.len() == 3 && node_text(kids[0]).trim() == "&" && node_text(kids[1]).trim() == "mut" {
        return Some(lower_expr(fb, kids[2], depth + 1));
    }
    if kids.len() != 2 {
        return None;
    }
    let op = node_text(kids[0]).trim();
    match op {
        "-" => {
            if let Some(n) = parse_int_or_bool_literal(kids[1].kind(), node_text(kids[1]).trim()) {
                return Some(fb.emit_const_int(n.wrapping_neg(), span));
            }
            let zero = fb.emit_const_int(0, span);
            let inner = lower_expr(fb, kids[1], depth + 1);
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CONST_BINOP,
                    aux: BIN_SUB,
                    dst,
                    src1: zero,
                    src2: inner,
                    imm: 0,
                },
                span,
            );
            Some(dst)
        }
        "&" if is_c_or_cpp(fb.language) => {
            // `&(*p)` cancels out dereference — do NOT emit null/UAF deref check on `*p`!
            // Taking address `&x` also does not read `x`'s uninitialized value.
            let prev_addr = fb.in_sizeof_or_addr;
            fb.in_sizeof_or_addr = true;
            let inner_unwrapped = unwrap_transparent_expr(kids[1]);
            let inner_kids: Vec<_> = inner_unwrapped
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            let base = if inner_kids.len() == 2 && node_text(inner_kids[0]).trim() == "*" {
                lower_expr(fb, inner_kids[1], depth + 1)
            } else {
                lower_expr(fb, kids[1], depth + 1)
            };
            fb.in_sizeof_or_addr = prev_addr;
            fb.c_uninit_vars.remove(&base);
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: base,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, base);
            fb.maybe_null_vars.remove(&dst);
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_CLEAR,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: TS_MAYBE_NULL | TS_FREED,
                },
                span,
            );
            Some(dst)
        }
        "++" | "--" if is_c_or_cpp(fb.language) => {
            let target = lower_expr(fb, kids[1], depth + 1);
            if fb.heap_alloc_vars.contains(&target) || fb.c_ptr_vars.contains(&target) {
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_SET,
                        dst: target,
                        src1: 0,
                        src2: 0,
                        imm: TS_PTR_OFFSET,
                    },
                    span,
                );
            }
            Some(target)
        }
        "*" if is_c_or_cpp(fb.language) => {
            let ptr_var = lower_expr(fb, kids[1], depth + 1);
            emit_c_deref_checks(fb, ptr_var, true, span);
            Some(ptr_var)
        }
        "+" | "await" | "try" | "try?" | "try!" | "&" | "*" | "~" => {
            Some(lower_expr(fb, kids[1], depth + 1))
        }
        "!" | "not" => {
            let inner = lower_expr(fb, kids[1], depth + 1);
            let zero = fb.emit_const_int(0, span);
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CONST_BINOP,
                    aux: BIN_EQ,
                    dst,
                    src1: inner,
                    src2: zero,
                    imm: 0,
                },
                span,
            );
            Some(dst)
        }
        _ => {
            // Postfix `p++` / `p--` in C/C++ (`[expr, "++"]` or `[expr, "--"]`)
            let post_op = node_text(kids[1]).trim();
            if is_c_or_cpp(fb.language) && matches!(post_op, "++" | "--") {
                let target = lower_expr(fb, kids[0], depth + 1);
                if fb.heap_alloc_vars.contains(&target) || fb.c_ptr_vars.contains(&target) {
                    fb.emit(
                        MapleInst {
                            op: OP_TYPESTATE,
                            aux: TS_OP_SET,
                            dst: target,
                            src1: 0,
                            src2: 0,
                            imm: TS_PTR_OFFSET,
                        },
                        span,
                    );
                }
                return Some(target);
            }
            None
        }
    }
}

/// Ordered piece of an interpolated or formatted string lowered into interleaved
/// `emit_const_str` + `OP_MERGE { aux: MERGE_STR_CONCAT }` instructions.
pub(super) enum StrPart {
    Const(String),
    Var(u16),
}

pub(super) enum RawInterpPart {
    Const(String),
    Expr(String),
}

pub(super) fn truncate_utf8_bytes(s: &str, max_bytes: usize) -> &str {
    if s.len() <= max_bytes {
        return s;
    }
    let mut end = max_bytes;
    while end > 0 && !s.is_char_boundary(end) {
        end -= 1;
    }
    &s[..end]
}

/// Emits the exact left-to-right interleaved sequence of `emit_const_str(chunk)` and
/// `OP_MERGE { aux: MERGE_STR_CONCAT, dst, src1: acc, src2: part }` for `parts`,
/// returning the resulting register ID.
pub(super) fn emit_interleaved_str_parts(
    fb: &mut FnBuilder<'_>,
    parts: &[StrPart],
    span: (u32, u32),
) -> u16 {
    // Coalesce adjacent `Const` parts.
    let mut merged: Vec<StrPart> = Vec::with_capacity(parts.len());
    for p in parts {
        match p {
            StrPart::Const(s) => {
                if s.is_empty() {
                    continue;
                }
                if let Some(StrPart::Const(prev)) = merged.last_mut() {
                    prev.push_str(s);
                } else {
                    merged.push(StrPart::Const(s.clone()));
                }
            }
            StrPart::Var(v) => {
                merged.push(StrPart::Var(*v));
            }
        }
    }

    if merged.is_empty() {
        return fb.emit_const_str("", span);
    }

    if merged.len() == 1
        && let StrPart::Var(v) = merged[0]
    {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: v,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, v);
        let prev_f = fb.var_str_flags.get(&dst).copied().unwrap_or(0);
        let dyn_flag = if fb.var_const_str.contains_key(&v) {
            0
        } else {
            STR_FLAG_DYNAMIC
        };
        fb.var_str_flags
            .insert(dst, prev_f | STR_FLAG_IS_STR | dyn_flag);
        return dst;
    }

    let mut acc_opt: Option<u16> = None;
    for p in merged {
        let piece_var = match p {
            StrPart::Const(s) => fb.emit_const_str(&s, span),
            StrPart::Var(v) => v,
        };
        acc_opt = Some(match acc_opt {
            None => piece_var,
            Some(prev) => {
                let tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: tmp,
                        src1: prev,
                        src2: piece_var,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(tmp, prev, piece_var);
                tmp
            }
        });
    }
    acc_opt.unwrap_or_else(|| fb.emit_const_str("", span))
}

fn lower_string_expr(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    // 1. Structured CST interpolated strings: Python `formatted_string` (`formatted_field_expression`),
    //    TS/JS `template_string` (`template_substitution`), Swift/Kotlin (`interpolation`).
    //    Lower the actual CST expression inside each substitution and emit left-to-right
    //    interleaved `Const` + `OP_MERGE { aux: MERGE_STR_CONCAT }`!
    let mut parts: Vec<StrPart> = Vec::new();
    let mut has_structured_interp = false;
    collect_structured_string_parts(fb, node, &mut parts, &mut has_structured_interp, depth + 1);
    if has_structured_interp && parts.iter().any(|p| matches!(p, StrPart::Var(_))) {
        let acc = emit_interleaved_str_parts(fb, &parts, span);
        fb.var_const_str.remove(&acc);
        return acc;
    }
    if node.kind() == "adjacent_text_strings" && !parts.is_empty() {
        let mut joined = String::new();
        for p in &parts {
            if let StrPart::Const(s) = p {
                joined.push_str(s);
            }
        }
        return fb.emit_const_str(&joined, span);
    }

    // 2. Fallback for leaf/unparsed interpolated strings (e.g. PHP `"SELECT $id"`, leaf f-strings)
    let raw = node_text(node).trim();
    let is_py_fstring = fb.language == "python"
        && (raw.starts_with("f\"")
            || raw.starts_with("f'")
            || raw.starts_with("F\"")
            || raw.starts_with("F'")
            || raw.starts_with("rf\"")
            || raw.starts_with("fr\""));
    let is_ts_template = raw.starts_with('`') && raw.contains("${");
    let is_php_interp =
        matches!(fb.language, "php" | "php_only") && raw.starts_with('"') && raw.contains('$');

    if is_py_fstring || is_ts_template || is_php_interp {
        let inner = unquote_string(raw);
        let raw_parts = if is_ts_template {
            extract_braced_interpolations_parts(&inner, "${", "}")
        } else if is_py_fstring {
            extract_braced_interpolations_parts(&inner, "{", "}")
        } else {
            extract_php_interpolations_parts(&inner)
        };
        if raw_parts
            .iter()
            .any(|p| matches!(p, RawInterpPart::Expr(_)))
        {
            let lowered_parts: Vec<StrPart> = raw_parts
                .into_iter()
                .map(|p| match p {
                    RawInterpPart::Const(s) => StrPart::Const(s),
                    RawInterpPart::Expr(ename) => {
                        let ev = if is_php_interp {
                            lower_php_interp_var(fb, &ename, span)
                        } else {
                            fb.get_or_alloc_var(&ename)
                        };
                        StrPart::Var(ev)
                    }
                })
                .collect();
            let acc = emit_interleaved_str_parts(fb, &lowered_parts, span);
            fb.var_const_str.remove(&acc);
            return acc;
        }
    }

    let unquoted = unquote_regex_literal_for_lang(fb.language, raw);
    fb.emit_const_str(&unquoted, span)
}

/// Lowers one PHP interpolated variable or superglobal expression (e.g. `id`, `_GET['q']`).
fn lower_php_interp_var(fb: &mut FnBuilder<'_>, ename: &str, span: (u32, u32)) -> u16 {
    let with_dollar = if ename.starts_with('$') {
        ename.to_string()
    } else {
        format!("${ename}")
    };
    if let Some(mask) = catalog::classify_source_expr(fb.language, &with_dollar) {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: mask,
            },
            span,
        );
        fb.var_source_mask.insert(dst, mask);
        return dst;
    }
    let base = ename
        .trim_start_matches('$')
        .split(['[', '-'])
        .next()
        .unwrap_or(ename);
    if base == "_SERVER" {
        // Safe server-configured `$_SERVER` keys (e.g. `DOCUMENT_ROOT`, `SCRIPT_FILENAME`)
        // returned `None` from `classify_source_expr` above — never re-seed them as HTTP params!
        return fb.emit_unknown_clean(span);
    }
    if matches!(
        base,
        "_GET" | "_POST" | "_REQUEST" | "_COOKIE" | "_SESSION" | "_FILES"
    ) {
        let dst = fb.alloc_tmp();
        let mask = maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ;
        fb.emit(
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: mask,
            },
            span,
        );
        fb.var_source_mask.insert(dst, mask);
        return dst;
    }
    fb.get_or_alloc_var(base)
}

fn collect_structured_string_parts(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    parts: &mut Vec<StrPart>,
    has_interp: &mut bool,
    depth: u32,
) {
    if depth > 64 {
        return;
    }
    let kind = node.kind();
    match kind {
        "formatted_field_expression" => {
            *has_interp = true;
            let v = lower_expr(fb, node, depth + 1);
            parts.push(StrPart::Var(v));
            return;
        }
        "template_substitution" | "interpolation" | "heredoc_interpolation" => {
            *has_interp = true;
            // Lower actual expression child inside `${ expr }`, `\( expr )`, or `{$expr}`
            let expr_child = node.children().find(|c| {
                let t = node_text(*c).trim();
                !t.is_empty() && !matches!(t, "${" | "{$" | "}" | "\\(" | "(" | ")" | "{" | "#{")
            });
            let v = match expr_child {
                Some(e) => lower_expr(fb, e, depth + 1),
                None => fb.emit_unknown_clean(node_span(node)),
            };
            parts.push(StrPart::Var(v));
            return;
        }
        "fstring_double_text"
        | "fstring_single_text"
        | "fstring_triple_double_text"
        | "fstring_triple_single_text"
        | "template_text"
        | "str_text" => {
            parts.push(StrPart::Const(node_text(node).to_string()));
            return;
        }
        "string" | "raw_string" | "byte_string" | "bytes_string" => {
            parts.push(StrPart::Const(unquote_regex_literal_for_lang(
                fb.language,
                node_text(node).trim(),
            )));
            return;
        }
        "fstring_double_start"
        | "fstring_double_end"
        | "fstring_single_start"
        | "fstring_single_end"
        | "fstring_field_open"
        | "formatted_field_tail"
        | "str_open"
        | "str_close" => {
            return;
        }
        _ => {}
    }
    for ch in node.children() {
        collect_structured_string_parts(fb, ch, parts, has_interp, depth + 1);
    }
}

/// Lowers JS/TS object and array destructuring patterns (`const { a, b: alias, c = "d" } = obj;`,
/// `const [first, , third] = arr;`) with exact per-key / per-index precision so clean sibling
/// fields/elements NEVER inherit tainted siblings' taint.
pub(super) fn lower_js_destructuring_pattern(
    fb: &mut FnBuilder<'_>,
    pat: NodeRef<'_, '_>,
    rhs_var: u16,
    span: (u32, u32),
    depth: u32,
) {
    if pat.kind() == "object_binding_pattern" {
        let rhs_has_exact_entries =
            fb.var_dict_entries.contains_key(&rhs_var) || fb.const_value_maps.contains(&rhs_var);
        let mut stack = vec![pat];
        while let Some(cur) = stack.pop() {
            let ck = cur.kind();
            if ck == "binding_property" {
                let kids: Vec<_> = cur
                    .children()
                    .filter(|c| !node_text(*c).trim().is_empty())
                    .collect();
                if kids.is_empty() {
                    continue;
                }
                let colon_pos = kids.iter().position(|c| node_text(*c).trim() == ":");
                let eq_pos = kids.iter().position(|c| node_text(*c).trim() == "=");
                let prop_key = unquote_string(node_text(kids[0]).trim());
                if prop_key.is_empty() {
                    continue;
                }
                let loaded = fb.alloc_tmp();
                if rhs_has_exact_entries {
                    fb.emit(
                        MapleInst {
                            op: OP_LOAD_KEY,
                            aux: 1,
                            dst: loaded,
                            src1: rhs_var,
                            src2: 0,
                            imm: fnv1a_56(prop_key.as_bytes()),
                        },
                        span,
                    );
                    if let Some(entries) = fb.var_dict_entries.get(&rhs_var)
                        && let Some((_, entry_v)) =
                            entries.iter().rev().find(|(k, _)| k == &prop_key)
                    {
                        let ev = *entry_v;
                        fb.emit_copy_metadata(loaded, ev);
                    }
                } else {
                    // Dynamic/request object (`const { id } = req.query`): load key AND preserve base taint
                    fb.emit(
                        MapleInst {
                            op: OP_LOAD_KEY,
                            aux: 1,
                            dst: loaded,
                            src1: rhs_var,
                            src2: 0,
                            imm: fnv1a_56(prop_key.as_bytes()),
                        },
                        span,
                    );
                    fb.emit(
                        MapleInst {
                            op: OP_MERGE,
                            aux: 0,
                            dst: loaded,
                            src1: loaded,
                            src2: rhs_var,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_merge_metadata(loaded, loaded, rhs_var);
                }
                let mut val_var = loaded;
                if let Some(ep) = eq_pos
                    && let Some(&def_node) = kids.get(ep + 1)
                {
                    let def_var = lower_expr(fb, def_node, depth + 1);
                    if !is_clean_const_var(fb, def_var, node_text(def_node).trim()) {
                        let m = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_MERGE,
                                aux: 0,
                                dst: m,
                                src1: val_var,
                                src2: def_var,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_merge_metadata(m, val_var, def_var);
                        val_var = m;
                    }
                }
                if let Some(cp) = colon_pos
                    && let Some(&target_node) = kids.get(cp + 1)
                {
                    if let Some(nested_pat) = find_first(target_node, |n| {
                        matches!(n.kind(), "object_binding_pattern" | "array_binding_pattern")
                    }) {
                        lower_js_destructuring_pattern(fb, nested_pat, val_var, span, depth + 1);
                    } else if let Some(id) = find_first(target_node, is_ident_node) {
                        let name = node_text(id).trim();
                        if is_simple_ident(name) {
                            let dst = fb.get_or_alloc_var(name);
                            fb.invalidate_copy_aliases(dst);
                            fb.emit(
                                MapleInst {
                                    op: OP_COPY,
                                    aux: 0,
                                    dst,
                                    src1: val_var,
                                    src2: 0,
                                    imm: 0,
                                },
                                span,
                            );
                            fb.emit_copy_metadata(dst, val_var);
                        }
                    }
                } else if is_simple_ident(&prop_key) {
                    let dst = fb.get_or_alloc_var(&prop_key);
                    fb.invalidate_copy_aliases(dst);
                    fb.emit(
                        MapleInst {
                            op: OP_COPY,
                            aux: 0,
                            dst,
                            src1: val_var,
                            src2: 0,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(dst, val_var);
                }
                continue;
            }
            if ck.contains("rest") {
                if let Some(id) = find_first(cur, is_ident_node) {
                    let name = node_text(id).trim();
                    if is_simple_ident(name) {
                        let dst = fb.get_or_alloc_var(name);
                        fb.invalidate_copy_aliases(dst);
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
                }
                continue;
            }
            push_children_rev(&mut stack, cur);
        }
        return;
    }

    if pat.kind() == "array_binding_pattern" {
        let tracked = fb.var_list_items.get(&rhs_var).cloned();
        let mut idx = 0usize;
        let mut stack = vec![pat];
        while let Some(cur) = stack.pop() {
            let ck = cur.kind();
            if ck == "binding_element" {
                let is_rest = node_text(cur).trim_start().starts_with("...");
                let elem_src = if is_rest {
                    rhs_var
                } else if let Some(ref items) = tracked {
                    items.get(idx).copied().unwrap_or(rhs_var)
                } else {
                    rhs_var
                };
                if !is_rest {
                    idx += 1;
                }
                let mut val_var = elem_src;
                if let Some(init) = child_of_kind(cur, "optional_initializer")
                    && let Some(def_node) = find_first(init, |n| n.kind() == "expression")
                        .or_else(|| init.children().find(|c| node_text(*c).trim() != "="))
                {
                    let def_var = lower_expr(fb, def_node, depth + 1);
                    if !is_clean_const_var(fb, def_var, node_text(def_node).trim()) {
                        let m = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_MERGE,
                                aux: 0,
                                dst: m,
                                src1: val_var,
                                src2: def_var,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_merge_metadata(m, val_var, def_var);
                        val_var = m;
                    }
                }
                if let Some(nested_pat) = find_first(cur, |n| {
                    matches!(n.kind(), "object_binding_pattern" | "array_binding_pattern")
                }) {
                    lower_js_destructuring_pattern(fb, nested_pat, val_var, span, depth + 1);
                } else if let Some(id) = find_first(cur, is_ident_node) {
                    let name = node_text(id).trim();
                    if is_simple_ident(name) {
                        let dst = fb.get_or_alloc_var(name);
                        fb.invalidate_copy_aliases(dst);
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: val_var,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, val_var);
                    }
                }
                continue;
            }
            // Handle elided elements like `const [first, , third] = arr`
            if node_text(cur).trim() == "," {
                // Only advance if this comma belongs to an empty slot (adjacent comma)
                if cur
                    .parent()
                    .is_some_and(|p| p.kind() == "array_binding_contents")
                    && cur
                        .parent()
                        .and_then(|p| p.children().next())
                        .is_some_and(|first| node_text(first).trim() == ",")
                {
                    idx += 1;
                }
                continue;
            }
            push_children_rev(&mut stack, cur);
        }
    }
}

/// Lifts a JS/TS object-literal getter (`get value() { ... }`) or method (`get() { ... }`,
/// `wrap(v) { ... }`) into a nested `LoweredFunction` with hybrid capture lifting.
fn lift_js_object_member_fn(
    parent_fb: &mut FnBuilder<'_>,
    member_name: &str,
    class_name: Option<String>,
    params: &[(String, String)],
    body: NodeRef<'_, '_>,
    span: (u32, u32),
) -> String {
    let idx = parent_fb.nested_functions.len();
    let fn_name = if class_name.is_some() {
        member_name.to_string()
    } else {
        format!("__lambda_{}_{idx}", parent_fb.name)
    };
    let qualified_name = match &class_name {
        Some(cls) => format!("{cls}.{fn_name}"),
        None => format!("{}.{fn_name}", parent_fb.qualified_name),
    };
    let param_set: HashSet<String> = params
        .iter()
        .map(|(p, _)| normalize_var_name(parent_fb.language, p))
        .collect();
    let mut captured_names = Vec::new();
    for id in collect_free_identifiers_vec(body) {
        let norm = normalize_var_name(parent_fb.language, &id);
        if !param_set.contains(&norm)
            && parent_fb.var_ids.contains_key(&norm)
            && !captured_names.contains(&norm)
        {
            captured_names.push(norm);
        }
    }
    let mut child_fb = FnBuilder::new(
        "",
        parent_fb.language,
        parent_fb.file_id,
        fn_name.clone(),
        qualified_name,
        class_name.clone(),
        span,
        false,
        Vec::new(),
        parent_fb.file_ctx,
    );
    child_fb.is_non_public = true;
    child_fb.var_types = parent_fb.var_types.clone();
    for (k, v) in &parent_fb.var_lambda_fn {
        if !param_set.contains(k) {
            child_fb.var_lambda_fn.insert(k.clone(), v.clone());
        }
    }
    child_fb.module_allowlists = parent_fb.collect_named_allowlists();
    child_fb.module_regexes = parent_fb.collect_named_regexes();
    child_fb.seed_params(params, false);
    if !captured_names.is_empty() {
        seed_lifted_captures(&mut child_fb, params.len(), &captured_names, span);
        let key = match &class_name {
            Some(cls) => format!("{cls}.{fn_name}"),
            None => fn_name.clone(),
        };
        parent_fb.lifted_lambdas.insert(
            key,
            LiftedLambdaInfo {
                callee_name: fn_name.clone(),
                explicit_params: params.len(),
                captured_names,
                escaped: false,
                mutated_after_escape: false,
            },
        );
    }
    lower_stmt(&mut child_fb, body, 0);
    parent_fb
        .local_imports
        .extend(std::mem::take(&mut child_fb.local_imports));
    let (func, nested, direct) = child_fb.finish(0);
    parent_fb.direct_findings.extend(direct);
    parent_fb.nested_functions.push(func);
    parent_fb.nested_functions.extend(nested);
    fn_name
}

/// Finds a `comprehension_clause` that belongs DIRECTLY to `container` (unwrapping ONLY
/// single-child transparent wrappers and `("(", generator_expression, ")")` without recursing
/// into nested lists, dicts, tuples, calls, lambdas, or dict entries).
fn find_direct_py_comprehension_clause<'t, 'g>(
    container: NodeRef<'t, 'g>,
) -> Option<(NodeRef<'t, 'g>, NodeRef<'t, 'g>)> {
    let mut inner = container;
    for _ in 0..32 {
        let kids: Vec<_> = inner
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if kids.len() == 1 {
            inner = kids[0];
            continue;
        }
        if kids.len() == 3
            && node_text(kids[0]).trim() == "("
            && node_text(kids[2]).trim() == ")"
            && kids[1].kind() == "generator_expression"
        {
            inner = kids[1];
            continue;
        }
        break;
    }
    let comp = inner
        .children()
        .find(|c| c.kind() == "comprehension_clause")?;
    Some((inner, comp))
}

/// Lowers Python list, set, dict, or generator comprehension clauses (`for target in iter if ...`).
/// Temporarily binds loop target variables to the iterable's taint, lowers `expr_nodes`, and
/// restores any shadowed outer bindings.
fn lower_py_comprehension(
    fb: &mut FnBuilder<'_>,
    container: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> Option<u16> {
    let (inner, comp_clause) = find_direct_py_comprehension_clause(container)?;
    // Collect all `for <targets> in <iterable>` clauses in order
    let mut saved_vars: Vec<(String, Option<u16>)> = Vec::new();
    let mut cstack = vec![comp_clause];
    while let Some(cur) = cstack.pop() {
        if matches!(cur.kind(), "comprehension_clause" | "comprehension_tail") {
            let kids: Vec<_> = cur
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            let for_pos = kids.iter().position(|c| node_text(*c).trim() == "for");
            let in_pos = kids.iter().position(|c| node_text(*c).trim() == "in");
            if let (Some(fp), Some(ip)) = (for_pos, in_pos)
                && ip > fp + 1
                && let Some(&iter_node) = kids.get(ip + 1)
            {
                let iter_var = lower_expr(fb, iter_node, depth + 1);
                for &tgt_node in &kids[fp + 1..ip] {
                    for id in collect_identifiers_vec(tgt_node) {
                        if is_simple_ident(&id) && id != "_" {
                            let norm = normalize_var_name(fb.language, &id);
                            let prev = fb.var_ids.get(&norm).copied();
                            saved_vars.push((norm.clone(), prev));
                            let tv = fb.alloc_tmp();
                            fb.var_ids.insert(norm, tv);
                            fb.emit(
                                MapleInst {
                                    op: OP_COPY,
                                    aux: 0,
                                    dst: tv,
                                    src1: iter_var,
                                    src2: 0,
                                    imm: 0,
                                },
                                span,
                            );
                            fb.emit_copy_metadata(tv, iter_var);
                        }
                    }
                }
            }
            for &ch in kids.iter().rev() {
                if ch.kind() == "comprehension_tail" {
                    cstack.push(ch);
                }
            }
        }
    }
    // Lower output expression(s) appearing before the direct `comprehension_clause` child
    let inner_kids: Vec<_> = inner
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    let comp_pos = inner_kids
        .iter()
        .position(|c| c.kind() == "comprehension_clause")
        .unwrap_or(inner_kids.len());
    let mut out_elem_var: Option<u16> = None;
    for &ch in &inner_kids[..comp_pos] {
        let ct = node_text(ch).trim();
        if matches!(ct, "[" | "]" | "(" | ")" | "{" | "}" | ":" | "," | "") {
            continue;
        }
        let ev = lower_expr(fb, ch, depth + 1);
        out_elem_var = Some(ev);
    }
    // Restore shadowed loop variables (in reverse order of binding)
    for (norm, prev) in saved_vars.into_iter().rev() {
        match prev {
            Some(v) => {
                fb.var_ids.insert(norm, v);
            }
            None => {
                fb.var_ids.remove(&norm);
            }
        }
    }
    let elem_v = out_elem_var?;
    let obj_var = fb.emit_unknown_clean(span);
    fb.emit(
        MapleInst {
            op: OP_STORE_KEY,
            aux: 1,
            dst: obj_var,
            src1: 0,
            src2: elem_v,
            imm: fnv1a_56(b"0"),
        },
        span,
    );
    fb.emit(
        MapleInst {
            op: OP_MERGE,
            aux: 0,
            dst: obj_var,
            src1: obj_var,
            src2: elem_v,
            imm: 0,
        },
        span,
    );
    fb.emit_merge_metadata(obj_var, obj_var, elem_v);
    Some(obj_var)
}

pub(super) fn lower_dict_literal(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let obj_var = fb.emit_unknown_clean(span);
    let mut all_const_keys: Option<Vec<String>> = Some(Vec::new());
    let mut all_const_values = true;
    let mut has_entries = false;
    let mut dict_entries: Vec<(String, u16)> = Vec::new();
    let mut go_cookie_has_name_or_val = false;
    let mut go_cookie_secure_true = false;

    let raw_txt = node_text(node).trim();
    let is_go_http_cookie = fb.language == "go"
        && matches!(node.kind(), "composite_literal" | "named_composite_literal")
        && raw_txt.split('{').next().is_some_and(|prefix| {
            let p = prefix.trim();
            p == "http.Cookie" || p.ends_with(".Cookie") || p == "Cookie"
        });

    // Python dict comprehension `{k: v for x in xs}` (direct comprehension only — never swallows
    // outer dicts containing a nested comprehension value like `{"a": "safe", "b": [y for y in xs]}`)
    if fb.language == "python"
        && find_direct_py_comprehension_clause(node).is_some()
        && let Some(comp_v) = lower_py_comprehension(fb, node, span, depth)
    {
        return comp_v;
    }

    let mut obj_synth_cls: Option<String> = None;
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        // JS/TS object spread property: `{ ...obj }`
        if matches!(fb.language, "javascript" | "typescript")
            && matches!(ck, "spread_property" | "spread_element")
        {
            if let Some(expr) = cur
                .children()
                .filter(|c| !matches!(node_text(*c).trim(), "." | "..." | ""))
                .last()
            {
                let sv = lower_expr(fb, expr, depth + 1);
                has_entries = true;
                if !is_clean_const_var(fb, sv, node_text(expr).trim()) {
                    all_const_values = false;
                }
                all_const_keys = None;
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: obj_var,
                        src1: obj_var,
                        src2: sv,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(obj_var, obj_var, sv);
                if let Some(entries) = fb.var_dict_entries.get(&sv).cloned() {
                    for (k, v) in entries {
                        dict_entries.push((k.clone(), v));
                        fb.emit(
                            MapleInst {
                                op: OP_STORE_KEY,
                                aux: 1,
                                dst: obj_var,
                                src1: 0,
                                src2: v,
                                imm: fnv1a_56(k.as_bytes()),
                            },
                            span,
                        );
                    }
                }
            }
            continue;
        }
        // JS/TS getter inside object literal: `{ get value() { ... return x; } }`
        if matches!(fb.language, "javascript" | "typescript")
            && (ck == "get_accessor"
                || (matches!(
                    ck,
                    "method_definition"
                        | "getter"
                        | "object_method"
                        | "property_definition"
                        | "method"
                ) && node_text(cur).trim_start().starts_with("get ")))
        {
            let kids: Vec<_> = cur
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if kids.len() >= 3 && node_text(kids[0]).trim() == "get" {
                let prop_name = node_text(kids[1]).trim().to_string();
                if is_simple_ident(&prop_name)
                    && let Some(body) = kids
                        .iter()
                        .rev()
                        .copied()
                        .find(|c| is_block_container(c.kind()))
                {
                    let getter_fn = lift_js_object_member_fn(fb, &prop_name, None, &[], body, span);
                    let rv = emit_direct_callback_call(fb, &getter_fn, &[], span);
                    has_entries = true;
                    all_const_values = false;
                    dict_entries.push((prop_name.clone(), rv));
                    fb.emit(
                        MapleInst {
                            op: OP_STORE_KEY,
                            aux: 1,
                            dst: obj_var,
                            src1: 0,
                            src2: rv,
                            imm: fnv1a_56(prop_name.as_bytes()),
                        },
                        span,
                    );
                    continue;
                }
            }
        }
        // JS/TS method inside object literal: `{ get() { return raw; }, wrap(v) { return v; } }`
        if matches!(fb.language, "javascript" | "typescript")
            && matches!(ck, "object_method" | "method_definition")
        {
            let kids: Vec<_> = cur
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if let Some(body) = kids
                .iter()
                .rev()
                .copied()
                .find(|c| is_block_container(c.kind()))
                && let Some(mname_node) = kids.iter().copied().find(|c| {
                    matches!(c.kind(), "property_name" | "identifier_name" | "identifier")
                        && !matches!(node_text(*c).trim(), "async" | "static")
                })
            {
                let mname = node_text(mname_node).trim().to_string();
                if is_simple_ident(&mname) {
                    let mut mparams = Vec::new();
                    if let Some(pnode) = kids.iter().copied().find(|c| {
                        matches!(
                            c.kind(),
                            "runtime_parameters" | "formal_parameters" | "parameters"
                        )
                    }) {
                        for pname in collect_typed_arrow_param_names(pnode) {
                            if !mparams.iter().any(|(n, _)| n == &pname) {
                                mparams.push((pname, String::new()));
                            }
                        }
                    }
                    let cls = obj_synth_cls.get_or_insert_with(|| {
                        let idx = fb.nested_functions.len();
                        format!("__obj_{}_{idx}", fb.name)
                    });
                    let _ = lift_js_object_member_fn(
                        fb,
                        &mname,
                        Some(cls.clone()),
                        &mparams,
                        body,
                        span,
                    );
                    fb.var_resolved_type.insert(obj_var, cls.clone());
                    has_entries = true;
                    all_const_values = false;
                    continue;
                }
            }
        }
        if matches!(
            ck,
            "pair"
                | "key_value_pair"
                | "property_assignment"
                | "nonshorthand_property"
                | "object_property"
                | "dict_entry"
                | "keyed_element"
                | "literal_element"
                | "array_element_initializer"
                | "array_element"
                | "array_entry"
        ) {
            let kids: Vec<_> = cur.children().collect();
            if let Some(sep_pos) = kids
                .iter()
                .position(|k| matches!(node_text(*k).trim(), ":" | "=>"))
                && sep_pos > 0
                && sep_pos + 1 < kids.len()
            {
                let key_node = kids[sep_pos - 1];
                let val_node = kids[sep_pos + 1];
                let val_var = lower_expr(fb, val_node, depth + 1);
                let key_raw = node_text(key_node).trim();
                let key_txt = unquote_string(key_raw);
                let val_txt = node_text(val_node).trim();
                has_entries = true;
                if !is_clean_const_var(fb, val_var, val_txt) {
                    all_const_values = false;
                }
                if is_go_http_cookie {
                    if matches!(key_txt.as_str(), "Name" | "Value") {
                        go_cookie_has_name_or_val = true;
                    }
                    if key_txt == "Secure" && val_txt.eq_ignore_ascii_case("true") {
                        go_cookie_secure_true = true;
                    }
                }
                if let Some(ref mut keys) = all_const_keys {
                    if is_quoted_string_literal_text(key_raw) {
                        keys.push(key_txt.clone());
                    } else {
                        all_const_keys = None;
                    }
                }
                if let Some(cs) = fb.var_const_str.get(&val_var).cloned() {
                    if let Some(m) = catalog::check_direct_assignment(&key_txt, &cs) {
                        fb.push_direct(m.rule_id, node_span(cur), m.message, &key_txt);
                    }
                } else if is_bool_or_zero_one_literal(val_txt)
                    && let Some(m) = catalog::check_direct_assignment(&key_txt, val_txt)
                    && m.rule_id != 21
                {
                    fb.push_direct(m.rule_id, node_span(cur), m.message, &key_txt);
                }
                let static_key_opt = extract_static_key_bytes(key_node).or_else(|| {
                    (matches!(fb.language, "javascript" | "typescript" | "go")
                        && is_simple_ident(key_raw))
                    .then(|| key_raw.to_string())
                });
                if let Some(ref static_k) = static_key_opt {
                    dict_entries.push((static_k.clone(), val_var));
                }
                if let Some(lname) = fb.tmp_lambda_fn.get(&val_var).cloned().or_else(|| {
                    fb.var_lambda_fn
                        .get(&normalize_var_name(fb.language, val_txt))
                        .cloned()
                }) {
                    let _ = emit_lifted_lambda_escape_call(fb, &lname, span);
                }
                if let Some(static_k) = static_key_opt {
                    fb.emit(
                        MapleInst {
                            op: OP_STORE_KEY,
                            aux: 1,
                            dst: obj_var,
                            src1: 0,
                            src2: val_var,
                            imm: fnv1a_56(static_k.as_bytes()),
                        },
                        span,
                    );
                    if matches!(fb.language, "javascript" | "typescript") {
                        // Keep base object taint on `obj_var` so whole-object sinks
                        // (`axios.request(opts)`, `ldapClient.search(base, opts)`,
                        // `Object.assign(target, opts)`) observe property taint while static
                        // `OP_LOAD_KEY(aux=1)` reads (`obj.a`, `const { a } = obj`) remain exact!
                        fb.emit(
                            MapleInst {
                                op: OP_MERGE,
                                aux: 0,
                                dst: obj_var,
                                src1: obj_var,
                                src2: val_var,
                                imm: 0,
                            },
                            span,
                        );
                    }
                } else {
                    emit_store_key_node(fb, obj_var, key_node, val_var, span, depth + 1);
                }
                continue;
            }
            // JS/TS shorthand object property: `{ data }` -> key `"data"` = `data`
            if matches!(fb.language, "javascript" | "typescript")
                && matches!(ck, "object_property" | "shorthand_property")
                && kids.len() == 1
                && is_simple_ident(node_text(kids[0]).trim())
            {
                let key_name = node_text(kids[0]).trim().to_string();
                let val_var = lower_expr(fb, kids[0], depth + 1);
                has_entries = true;
                if !is_clean_const_var(fb, val_var, &key_name) {
                    all_const_values = false;
                }
                dict_entries.push((key_name.clone(), val_var));
                fb.emit(
                    MapleInst {
                        op: OP_STORE_KEY,
                        aux: 1,
                        dst: obj_var,
                        src1: 0,
                        src2: val_var,
                        imm: fnv1a_56(key_name.as_bytes()),
                    },
                    span,
                );
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: obj_var,
                        src1: obj_var,
                        src2: val_var,
                        imm: 0,
                    },
                    span,
                );
                continue;
            }
        }
        push_children_rev(&mut stack, cur);
    }
    if is_go_http_cookie && go_cookie_has_name_or_val && !go_cookie_secure_true {
        fb.push_direct(
            20,
            span,
            "Go `http.Cookie` created without `Secure: true` flag".to_string(),
            "http.Cookie",
        );
    }
    if has_entries && all_const_values {
        fb.const_value_maps.insert(obj_var);
    }
    if !dict_entries.is_empty() {
        fb.var_dict_entries.insert(obj_var, dict_entries);
    }
    if let Some(keys) = all_const_keys
        && !keys.is_empty()
        && let Some(cs) = charset::charset_for_literal_allowlist(&keys)
    {
        fb.var_allowlist_charset.insert(obj_var, cs);
    }
    obj_var
}

fn lower_list_literal(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let mut obj_var = fb.emit_unknown_clean(span);
    let raw_trimmed = node_text(node).trim();
    if matches!(raw_trimmed, "[]" | "()" | "{}")
        || (matches!(fb.language, "php" | "php_only")
            && raw_trimmed.eq_ignore_ascii_case("array()"))
    {
        fb.var_list_items.insert(obj_var, Vec::new());
        return obj_var;
    }
    // Python list/set/generator comprehension (`[x for x in [raw]]`, `(x for x in xs)`) —
    // direct comprehension only, never swallowing outer lists like `["safe", [y for y in [raw]]]`!
    if fb.language == "python"
        && find_direct_py_comprehension_clause(node).is_some()
        && let Some(comp_v) = lower_py_comprehension(fb, node, span, depth)
    {
        return comp_v;
    }

    // Unwrap single-child wrappers (`expression -> ... -> atom/non_soft_atom`) down to the
    // delimited container node (`[ items ]`, `( items )`, `{ items }`) so `collect_arg_nodes`
    // extracts the inner element expressions instead of returning the outer wrapper node itself.
    let mut inner = node;
    for _ in 0..32 {
        let kids: Vec<_> = inner
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if kids.len() == 1 {
            inner = kids[0];
        } else {
            break;
        }
    }
    let mut elems = Vec::new();
    for (ch_idx, ch) in inner.children().enumerate() {
        let ct = node_text(ch).trim();
        if matches!(ct, "[" | "]" | "(" | ")" | "{" | "}" | "," | "") {
            continue;
        }
        // PHP `array("users", "connexions")` parses as `array_literal -> [array_kw, "(", array_entries, ")"]`:
        // skip the leading `array` keyword so it is NOT treated as element 0 (which shifted indices
        // and killed `all_const_lits` allowlist tracking!).
        if matches!(fb.language, "php" | "php_only")
            && ch_idx == 0
            && ct.eq_ignore_ascii_case("array")
        {
            continue;
        }
        elems.extend(collect_arg_nodes(ch));
    }
    let mut tracked_items = Vec::new();
    let mut elem_idx = 0usize;
    let mut all_const_lits: Option<Vec<String>> = Some(Vec::new());
    let mut all_const_values = true;
    let mut has_non_str_elem = false;
    let mut has_empty_elem = false;
    for elem in elems {
        if elem.byte_range() == node.byte_range() {
            continue;
        }
        let et = node_text(elem).trim();
        if matches!(et, "[" | "]" | "(" | ")" | "{" | "}" | "," | "") {
            continue;
        }
        // JS/TS array spread element (`[...arr]`): unwrap `...` and propagate tracked items / taint!
        if elem.kind() == "spread_element" || et.starts_with("...") {
            let spread_expr = elem
                .children()
                .filter(|c| !matches!(node_text(*c).trim(), "." | "..." | ""))
                .last()
                .unwrap_or(elem);
            let sv = lower_expr(fb, spread_expr, depth + 1);
            all_const_values = false;
            all_const_lits = None;
            if let Some(items) = fb.var_list_items.get(&sv).cloned() {
                for item_v in items {
                    let idx = elem_idx;
                    elem_idx += 1;
                    if tracked_items.len() < MAX_LIST_TRACKED_ITEMS {
                        tracked_items.push(item_v);
                    }
                    fb.emit(
                        MapleInst {
                            op: OP_STORE_KEY,
                            aux: 1,
                            dst: obj_var,
                            src1: 0,
                            src2: item_v,
                            imm: fnv1a_56(idx.to_string().as_bytes()),
                        },
                        span,
                    );
                }
            } else {
                elem_idx += 1;
            }
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: obj_var,
                    src1: obj_var,
                    src2: sv,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(obj_var, obj_var, sv);
            continue;
        }
        let idx = elem_idx;
        elem_idx += 1;
        let ev = lower_expr(fb, elem, depth + 1);
        if let Some(lname) = fb.tmp_lambda_fn.get(&ev).cloned().or_else(|| {
            fb.var_lambda_fn
                .get(&normalize_var_name(fb.language, et))
                .cloned()
        }) {
            let _ = emit_lifted_lambda_escape_call(fb, &lname, span);
        }
        if tracked_items.len() < MAX_LIST_TRACKED_ITEMS {
            tracked_items.push(ev);
        }
        if !is_clean_const_var(fb, ev, et) {
            all_const_values = false;
        }
        if let Some(ref mut lits) = all_const_lits {
            if let Some(cs) = fb.var_const_str.get(&ev) {
                if cs.is_empty() {
                    has_empty_elem = true;
                }
                lits.push(cs.clone());
            } else if let Some(&ci) = fb.var_const_int.get(&ev) {
                has_non_str_elem = true;
                lits.push(ci.to_string());
            } else {
                all_const_lits = None;
            }
        }
        let key_hash = fnv1a_56(idx.to_string().as_bytes());
        fb.emit(
            MapleInst {
                op: OP_STORE_KEY,
                aux: 1,
                dst: obj_var,
                src1: 0,
                src2: ev,
                imm: key_hash,
            },
            span,
        );
        // Keep base container taint on `obj_var` so dynamic `OP_LOAD_KEY` fallback sees element taint too.
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst: obj_var,
                src1: obj_var,
                src2: ev,
                imm: 0,
            },
            span,
        );
    }
    if !tracked_items.is_empty() && all_const_values {
        fb.const_value_maps.insert(obj_var);
    }
    fb.var_list_items.insert(obj_var, tracked_items);
    if let Some(lits) = all_const_lits
        && let Some(cs) = charset::charset_for_literal_allowlist(&lits)
    {
        fb.var_allowlist_charset.insert(obj_var, cs);
        if has_non_str_elem {
            fb.var_allowlist_has_non_str.insert(obj_var);
        }
        if has_empty_elem {
            fb.var_allowlist_has_empty.insert(obj_var);
        }
    }
    let _ = &mut obj_var;
    obj_var
}

/// Extracts PHP parameter/capture variable names from a CST subtree (`parameter_variable` /
/// `variable_name`), never picking up type-hint identifiers like `string` or `Request`.
fn collect_php_var_names(root: NodeRef<'_, '_>) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if ck == "variable_name" {
            let name = node_text(cur).trim().trim_start_matches('$').to_string();
            if is_simple_ident(&name) && !out.contains(&name) {
                out.push(name);
            }
            continue;
        }
        if ck == "variable" {
            let raw = node_text(cur).trim();
            if let Some(stripped) = raw.strip_prefix('$')
                && is_simple_ident(stripped)
            {
                let name = stripped.to_string();
                if !out.contains(&name) {
                    out.push(name);
                }
                continue;
            }
        }
        push_children_rev(&mut stack, cur);
    }
    out
}

/// Extracts parameter names from a JS/TS/Java/Python arrow/lambda parameter node,
/// strictly skipping type annotations and return-type clauses.
fn collect_typed_arrow_param_names(root: NodeRef<'_, '_>) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if matches!(
            ck,
            "optional_type"
                | "optional_return_type"
                | "return_type"
                | "return_type_body"
                | "type"
                | "type_annotation"
                | "type_arguments"
                | "type_parameters"
                | "unann_type"
                | "class_type"
                | "primitive_type"
                | "optional_initializer"
        ) {
            continue;
        }
        if ck == "typed_arrow_parameter" {
            if let Some(first) = cur.children().find(|c| !node_text(*c).trim().is_empty()) {
                for id in collect_typed_arrow_param_names(first) {
                    if !out.contains(&id) {
                        out.push(id);
                    }
                }
            }
            continue;
        }
        if is_ident_node(cur) {
            let name = node_text(cur).trim().to_string();
            if name != "lambda" && is_simple_ident(&name) && !out.contains(&name) {
                out.push(name);
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    out
}

fn lower_inline_lambda(
    parent_fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    is_route_handler: bool,
    param0_autoescaped_template: bool,
) -> (String, Vec<u16>) {
    lower_inline_lambda_opts(
        parent_fb,
        node,
        is_route_handler,
        param0_autoescaped_template,
        false,
    )
}

pub(super) fn lower_inline_lambda_opts(
    parent_fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    is_route_handler: bool,
    param0_autoescaped_template: bool,
    is_promise_executor: bool,
) -> (String, Vec<u16>) {
    let idx = parent_fb.nested_functions.len();
    let lambda_name = format!("__lambda_{}_{idx}", parent_fb.name);
    let qualified_name = format!("{}.{lambda_name}", parent_fb.qualified_name);
    let span = node_span(node);

    // Split parameters (before `=>` / `->` / Python `:` / Rust `|...|` or `||`) and body
    let kids: Vec<_> = node
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    let is_rust_closure = matches!(
        node.kind(),
        "closure_expression" | "condition_closure_expression"
    );
    let is_cpp_lambda = parent_fb.language == "cpp" && node.kind() == "lambda_expression";
    let is_go_func_lit = matches!(node.kind(), "function_literal" | "func_literal");
    let is_php_anon = node.kind() == "anonymous_function";
    let arrow_pos = if is_rust_closure || is_cpp_lambda || is_go_func_lit || is_php_anon {
        None
    } else {
        kids.iter()
            .position(|c| matches!(node_text(*c).trim(), "=>" | "->"))
            .or_else(|| {
                if matches!(node.kind(), "lambda" | "lambda_expression")
                    && parent_fb.language == "python"
                {
                    kids.iter().position(|c| node_text(*c).trim() == ":")
                } else {
                    None
                }
            })
    };
    let mut params: Vec<(String, String)> = Vec::new();
    let mut body_node = None;
    if is_php_anon {
        // PHP `function (string $a): string use ($x, &$y) { return $x; }`
        body_node = kids
            .iter()
            .rev()
            .copied()
            .find(|c| is_block_container(c.kind()))
            .or_else(|| kids.last().copied());
        let use_pos = kids.iter().position(|c| {
            c.kind() == "closure_captures" || node_text(*c).trim().eq_ignore_ascii_case("use")
        });
        let param_end = use_pos.unwrap_or(kids.len());
        if let Some(pnode) = kids[..param_end].iter().copied().find(|c| {
            matches!(
                c.kind(),
                "parameter_list" | "parameters" | "formal_parameters"
            )
        }) {
            for pname in collect_php_var_names(pnode) {
                let with_dollar = format!("${pname}");
                if !params.iter().any(|(n, _)| n == &with_dollar) {
                    params.push((with_dollar.clone(), with_dollar));
                }
            }
        }
    } else if is_go_func_lit {
        // Go `func(a string, b int) string { ... }`
        body_node = kids
            .iter()
            .rev()
            .copied()
            .find(|c| is_block_container(c.kind()))
            .or_else(|| kids.last().copied());
        if let Some(pnode) = find_first(node, |c| {
            matches!(c.kind(), "parameter_list" | "parameters")
        }) {
            let mut pstack = vec![pnode];
            while let Some(cur) = pstack.pop() {
                if cur.kind() == "parameter_declaration" {
                    let pt = node_text(cur).trim();
                    let ids = collect_identifiers_vec(cur);
                    // In Go `a, b string`, trailing ident is type if >= 2 idents
                    let names = if ids.len() >= 2 {
                        &ids[..ids.len() - 1]
                    } else {
                        &ids[..]
                    };
                    for pname in names {
                        if !params.iter().any(|(n, _)| n == pname) {
                            params.push((pname.clone(), pt.to_string()));
                        }
                    }
                    continue;
                }
                push_children_rev(&mut pstack, cur);
            }
        }
    } else if is_cpp_lambda {
        // C++ `[captures](params) -> Ret { body }`
        body_node = kids
            .iter()
            .rev()
            .copied()
            .find(|c| is_block_container(c.kind()))
            .or_else(|| kids.last().copied());
        let body_range = body_node.map(|b| b.byte_range());
        let pnode_opt = kids
            .iter()
            .copied()
            .filter(|c| Some(c.byte_range()) != body_range)
            .find_map(|c| {
                if matches!(
                    c.kind(),
                    "parameter_list" | "parameters" | "lambda_parameters"
                ) {
                    Some(c)
                } else {
                    find_first(c, |n| {
                        matches!(
                            n.kind(),
                            "parameter_list" | "parameters" | "lambda_parameters"
                        )
                    })
                }
            });
        if let Some(pnode) = pnode_opt {
            let mut pstack = vec![pnode];
            while let Some(cur) = pstack.pop() {
                if matches!(cur.kind(), "parameter_declaration" | "parameter") {
                    let pt = node_text(cur).trim();
                    let ids = collect_identifiers_vec(cur);
                    // Only bind named parameters (skip unnamed type-only params like `size_t`)
                    if ids.len() >= 2
                        && let Some(pname) = ids.last()
                        && !params.iter().any(|(n, _)| n == pname)
                    {
                        params.push((pname.clone(), pt.to_string()));
                    }
                    continue;
                }
                push_children_rev(&mut pstack, cur);
            }
        }
    } else if let Some(ap) = arrow_pos {
        for &p in &kids[..ap] {
            let pt = node_text(p).trim();
            if matches!(pt, "(" | ")" | "," | "async" | "lambda" | "fn" | "static")
                || matches!(
                    p.kind(),
                    "optional_return_type" | "return_type" | "keyword_fn" | "optional_reference"
                )
            {
                continue;
            }
            if matches!(parent_fb.language, "php" | "php_only") {
                for pname in collect_php_var_names(p) {
                    let with_dollar = format!("${pname}");
                    if !params.iter().any(|(n, _)| n == &with_dollar) {
                        params.push((with_dollar.clone(), with_dollar));
                    }
                }
            } else {
                for id in collect_typed_arrow_param_names(p) {
                    if id != "lambda" && !params.iter().any(|(n, _)| n == &id) {
                        params.push((id, pt.to_string()));
                    }
                }
            }
        }
        body_node = kids.get(ap + 1).copied();
    } else if is_rust_closure {
        // Rust `|a, b| body` or `move || body` or `|a| -> T { ... }`
        let pipe_positions: Vec<usize> = kids
            .iter()
            .enumerate()
            .filter_map(|(i, c)| matches!(node_text(*c).trim(), "|" | "||").then_some(i))
            .collect();
        if let Some(&last_pipe) = pipe_positions.last() {
            if pipe_positions.len() >= 2 {
                let first_pipe = pipe_positions[0];
                for &p in &kids[first_pipe + 1..last_pipe] {
                    for id in extract_rust_pattern_idents(p) {
                        if !params.iter().any(|(n, _)| n == &id) {
                            params.push((id, node_text(p).trim().to_string()));
                        }
                    }
                }
            }
            body_node = kids.last().copied().filter(|_| last_pipe + 1 < kids.len());
        } else {
            // Parameter list wrapped in a single `closure_parameters` node: `[closure_params, body]`
            if let Some(body) = kids.last().copied() {
                for &p in &kids[..kids.len().saturating_sub(1)] {
                    let pt = node_text(p).trim();
                    if matches!(pt, "move" | "async" | "static") {
                        continue;
                    }
                    for id in extract_rust_pattern_idents(p) {
                        if !params.iter().any(|(n, _)| n == &id) {
                            params.push((id, pt.to_string()));
                        }
                    }
                }
                body_node = Some(body);
            }
        }
    }

    if let Some(p0_ty) = parent_fb.next_lambda_param0_type.take()
        && let Some(first_p) = params.first_mut()
    {
        first_p.1 = p0_ty;
    }
    let is_koa_entry = matches!(parent_fb.language, "javascript" | "typescript")
        && params.len() == 1
        && body_node.is_some_and(|b| is_koa_ctx_handler(&params[0].0, node_text(b)));
    let is_entry = is_route_handler
        || is_koa_entry
        || catalog::is_entrypoint_signature(parent_fb.language, &lambda_name, &params, &[]);
    let mut captured_vars: Vec<u16> = Vec::new();
    let mut captured_names: Vec<String> = Vec::new();
    if !is_entry && let Some(body) = body_node {
        let param_set: HashSet<String> = params
            .iter()
            .map(|(p, _)| normalize_var_name(parent_fb.language, p))
            .collect();
        // For C++ lambdas with an explicit capture list (no default `[=]` or `[&]`),
        // ISO C++ §8.1.5.2 guarantees ONLY explicitly listed capture variables are captured!
        let mut cpp_explicit_captures: Option<Vec<String>> = None;
        if is_cpp_lambda
            && let Some(cap_list) = kids
                .iter()
                .copied()
                .find(|c| c.kind() == "lambda_capture_list")
        {
            let cap_txt = node_text(cap_list).trim();
            let has_default = cap_txt
                .split(',')
                .any(|part| matches!(part.trim(), "=" | "&"));
            if !has_default {
                let mut explicit = Vec::new();
                for id in collect_identifiers_vec(cap_list) {
                    let norm = normalize_var_name("cpp", &id);
                    if !explicit.contains(&norm) {
                        explicit.push(norm);
                    }
                }
                cpp_explicit_captures = Some(explicit);
            }
        }
        // PHP `function (...) use ($x, &$y) { ... }` ONLY captures variables explicitly listed in
        // `use (...)` (unlike PHP `fn(...) => ...` arrow functions which auto-capture by value).
        let mut php_explicit_captures: Option<Vec<String>> = None;
        if is_php_anon {
            let mut explicit = Vec::new();
            for &ch in &kids {
                if ch.kind() == "closure_captures" {
                    for v in collect_php_var_names(ch) {
                        let norm = normalize_var_name("php", &v);
                        if !explicit.contains(&norm) {
                            explicit.push(norm);
                        }
                    }
                }
            }
            php_explicit_captures = Some(explicit);
        }
        if let Some(explicit) = cpp_explicit_captures.or(php_explicit_captures) {
            for norm in explicit {
                if !param_set.contains(&norm)
                    && let Some(&cv) = parent_fb.var_ids.get(&norm)
                    && !captured_names.contains(&norm)
                {
                    captured_names.push(norm);
                    captured_vars.push(cv);
                }
            }
        } else {
            for id in collect_free_identifiers_vec(body) {
                let norm = normalize_var_name(parent_fb.language, &id);
                if !param_set.contains(&norm)
                    && let Some(&cv) = parent_fb.var_ids.get(&norm)
                    && !captured_names.contains(&norm)
                {
                    captured_names.push(norm);
                    captured_vars.push(cv);
                }
            }
        }
    }
    let mut child_fb = FnBuilder::new(
        "",
        parent_fb.language,
        parent_fb.file_id,
        lambda_name.clone(),
        qualified_name,
        parent_fb.class_name.clone(),
        span,
        is_entry,
        Vec::new(),
        parent_fb.file_ctx,
    );
    child_fb.is_non_public = !is_route_handler;
    child_fb.var_types = parent_fb.var_types.clone();
    for (k, v) in &parent_fb.var_lambda_fn {
        if !params
            .iter()
            .any(|(p, _)| normalize_var_name(parent_fb.language, p) == *k)
        {
            child_fb.var_lambda_fn.insert(k.clone(), v.clone());
        }
    }
    child_fb.module_allowlists = parent_fb.collect_named_allowlists();
    child_fb.module_regexes = parent_fb.collect_named_regexes();
    child_fb.seed_params(&params, is_route_handler);
    if param0_autoescaped_template && let Some(&p0) = child_fb.param_vars.first() {
        child_fb.set_must_safe(p0, effects::TS_FLAG_TEMPLATE_SAFE);
    }
    if is_promise_executor && let Some((p0_name, _)) = params.first() {
        child_fb.promise_resolve_param = Some(normalize_var_name(parent_fb.language, p0_name));
    }
    let saved_captured_names = captured_names.clone();
    if !is_entry && !captured_names.is_empty() {
        seed_lifted_captures(&mut child_fb, params.len(), &captured_names, span);
        parent_fb.lifted_lambdas.insert(
            lambda_name.clone(),
            LiftedLambdaInfo {
                callee_name: lambda_name.clone(),
                explicit_params: params.len(),
                captured_names,
                escaped: false,
                mutated_after_escape: false,
            },
        );
    }

    if let Some(body) = body_node {
        // Unwrap `arrow_body` / `lambda_body`
        let inner = if matches!(body.kind(), "arrow_body" | "lambda_body")
            && let Some(first) = body.children().find(|c| !node_text(*c).trim().is_empty())
        {
            first
        } else {
            unwrap_transparent_expr(body)
        };
        if is_block_container(inner.kind()) {
            if parent_fb.language == "rust" {
                let target_blk = inner
                    .children()
                    .find(|c| c.kind() == "block")
                    .unwrap_or(inner);
                lower_rust_fn_body(&mut child_fb, target_blk, 0);
            } else {
                lower_stmt(&mut child_fb, inner, 0);
            }
            if let Some(prom_rv) = child_fb.promise_resolve_ret_var
                && !child_fb.is_cur_terminated()
            {
                emit_return_inst(&mut child_fb, prom_rv, span);
            }
        } else {
            // Expression-bodied lambda `(s) -> s.trim()` or `x => db.query(x)` or `lambda: raw`
            let rv = lower_expr(&mut child_fb, inner, 0);
            let final_rv = child_fb.promise_resolve_ret_var.unwrap_or(rv);
            emit_return_inst(&mut child_fb, final_rv, node_span(inner));
        }
    }

    parent_fb
        .local_imports
        .extend(std::mem::take(&mut child_fb.local_imports));
    let (func, nested, direct) = child_fb.finish(0);
    parent_fb.direct_findings.extend(direct);
    parent_fb.nested_functions.push(func);
    parent_fb.nested_functions.extend(nested);

    // Go multi-return closure projections (`f := func(v string) (string, string) { return "safe", v }`):
    if is_go_func_lit && let Some(body) = body_node {
        for slot_idx in collect_go_nontrivial_return_slots(body) {
            let proj_name = format!("{lambda_name}.__ret_slot_{slot_idx}");
            let proj_qual = format!("{}.{proj_name}", parent_fb.qualified_name);
            let mut pfb = FnBuilder::new(
                "",
                parent_fb.language,
                parent_fb.file_id,
                proj_name.clone(),
                proj_qual,
                parent_fb.class_name.clone(),
                span,
                false,
                Vec::new(),
                parent_fb.file_ctx,
            );
            pfb.is_non_public = true;
            pfb.return_slot_index = slot_idx;
            pfb.suppress_sinks = true;
            pfb.var_types = parent_fb.var_types.clone();
            pfb.module_allowlists = parent_fb.collect_named_allowlists();
            pfb.module_regexes = parent_fb.collect_named_regexes();
            pfb.seed_params(&params, false);
            if !saved_captured_names.is_empty() {
                seed_lifted_captures(&mut pfb, params.len(), &saved_captured_names, span);
                parent_fb.lifted_lambdas.insert(
                    proj_name.clone(),
                    LiftedLambdaInfo {
                        callee_name: proj_name,
                        explicit_params: params.len(),
                        captured_names: saved_captured_names.clone(),
                        escaped: false,
                        mutated_after_escape: false,
                    },
                );
            }
            lower_stmt(&mut pfb, body, 0);
            let (pfunc, _, _) = pfb.finish(0);
            parent_fb.nested_functions.push(pfunc);
        }
    }
    (lambda_name, captured_vars)
}

/// Seeds synthetic formal parameters (`__capture_*`) on `child_fb` for Hybrid Lambda Lifting.
/// If `explicit_count + captured_names.len() > MAPLE_MAX_PARAMS (8)`, all overflow captures
/// alias synthetic slot `7` (`MAPLE_MAX_PARAMS - 1`).
pub(super) fn seed_lifted_captures(
    child_fb: &mut FnBuilder<'_>,
    explicit_count: usize,
    captured_names: &[String],
    span: (u32, u32),
) {
    if captured_names.is_empty() {
        return;
    }
    let total = explicit_count + captured_names.len();
    if total <= MAPLE_MAX_PARAMS {
        for (ci, cap_name) in captured_names.iter().enumerate() {
            let slot = (explicit_count + ci) as u8;
            let cv = child_fb.get_or_alloc_var(cap_name);
            child_fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: cv,
                    src1: 0,
                    src2: 0,
                    imm: ALL_INJECTION_HAZ | param_tag_bit(slot),
                },
                span,
            );
            child_fb.var_param_origin.insert(cv, slot);
            child_fb.param_names.push(format!("__capture_{cap_name}"));
            child_fb.param_vars.push(cv);
        }
        return;
    }

    let dedicated = (MAPLE_MAX_PARAMS - 1).saturating_sub(explicit_count);
    for (ci, cap_name) in captured_names.iter().take(dedicated).enumerate() {
        let slot = (explicit_count + ci) as u8;
        let cv = child_fb.get_or_alloc_var(cap_name);
        child_fb.emit(
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: cv,
                src1: 0,
                src2: 0,
                imm: ALL_INJECTION_HAZ | param_tag_bit(slot),
            },
            span,
        );
        child_fb.var_param_origin.insert(cv, slot);
        child_fb.param_names.push(format!("__capture_{cap_name}"));
        child_fb.param_vars.push(cv);
    }

    let ov_slot = (MAPLE_MAX_PARAMS - 1) as u8;
    let ov_var = if explicit_count < MAPLE_MAX_PARAMS {
        let ov = child_fb.alloc_tmp();
        child_fb.emit(
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst: ov,
                src1: 0,
                src2: 0,
                imm: ALL_INJECTION_HAZ | param_tag_bit(ov_slot),
            },
            span,
        );
        child_fb.var_param_origin.insert(ov, ov_slot);
        child_fb.param_names.push("__capture_overflow".to_string());
        child_fb.param_vars.push(ov);
        ov
    } else {
        child_fb
            .param_vars
            .get(MAPLE_MAX_PARAMS - 1)
            .copied()
            .unwrap_or_else(|| child_fb.emit_unknown_clean(span))
    };
    for cap_name in captured_names.iter().skip(dedicated) {
        let cv = child_fb.get_or_alloc_var(cap_name);
        child_fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: cv,
                src1: ov_var,
                src2: 0,
                imm: 0,
            },
            span,
        );
        child_fb.var_param_origin.insert(cv, ov_slot);
    }
}

/// Builds the full `OP_ARG` register list for invoking a lifted lambda/nested function,
/// passing CURRENT parent registers for all captured vars and merging overflow into slot `7`.
pub(super) fn build_lifted_call_args(
    fb: &mut FnBuilder<'_>,
    explicit_args: &[u16],
    info: &LiftedLambdaInfo,
    span: (u32, u32),
) -> Vec<u16> {
    let mut all_args = Vec::with_capacity(info.explicit_params + info.captured_names.len());
    for i in 0..info.explicit_params {
        if let Some(&av) = explicit_args.get(i) {
            all_args.push(av);
        } else {
            all_args.push(fb.emit_unknown_clean(span));
        }
    }
    for cap_name in &info.captured_names {
        let cur_v = fb
            .var_ids
            .get(cap_name)
            .copied()
            .unwrap_or_else(|| fb.emit_unknown_clean(span));
        all_args.push(cur_v);
    }
    if all_args.len() <= MAPLE_MAX_PARAMS {
        return all_args;
    }
    let ov_start = MAPLE_MAX_PARAMS - 1;
    let mut acc = all_args[ov_start];
    for &extra in &all_args[ov_start + 1..] {
        let tmp = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst: tmp,
                src1: acc,
                src2: extra,
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(tmp, acc, extra);
        acc = tmp;
    }
    all_args.truncate(ov_start);
    all_args.push(acc);
    all_args
}

/// Records that a captured variable was mutated after an enclosing lifted lambda escaped.
pub(super) fn mark_captured_var_mutated(fb: &mut FnBuilder<'_>, raw_name: &str) {
    let norm = normalize_var_name(fb.language, raw_name);
    for info in fb.lifted_lambdas.values_mut() {
        if info.escaped && info.captured_names.contains(&norm) {
            info.mutated_after_escape = true;
        }
    }
}

/// Emits end-of-function / pre-return escape summary calls for any escaped lifted lambda whose
/// captured variables were mutated AFTER the escape point!
pub(super) fn flush_escaped_mutated_lambdas(fb: &mut FnBuilder<'_>, span: (u32, u32)) {
    let to_flush: Vec<String> = fb
        .lifted_lambdas
        .values()
        .filter(|info| info.escaped && info.mutated_after_escape)
        .map(|info| info.callee_name.clone())
        .collect();
    for lname in to_flush {
        let _ = emit_lifted_lambda_escape_call(fb, &lname, span);
    }
}

/// Emits a synthetic `OP_ARG` + `OP_CALL_SUMMARY` at an escape site (unresolved HOF, container
/// store, field store, or return) for a lifted lambda using CURRENT parent registers.
/// SOUNDNESS (Red-Team 6): NEVER suppress an escape call because of an earlier direct invocation!
pub(super) fn emit_lifted_lambda_escape_call(
    fb: &mut FnBuilder<'_>,
    lname: &str,
    span: (u32, u32),
) -> Option<u16> {
    let info = fb.lifted_lambdas.get(lname)?.clone();
    if info.captured_names.is_empty() {
        return None;
    }
    if let Some(entry) = fb.lifted_lambdas.get_mut(lname) {
        entry.escaped = true;
        entry.mutated_after_escape = false;
    }
    let eff_args = build_lifted_call_args(fb, &[], &info, span);
    let mut arg_param_map = [MAPLE_ARG_NONE; MAPLE_MAX_PARAMS];
    let mut arg_sanitize_mask = 0u64;
    let capped = eff_args.len().min(MAPLE_MAX_PARAMS);
    for (idx, &av) in eff_args.iter().take(capped).enumerate() {
        fb.emit(
            MapleInst {
                op: OP_ARG,
                aux: idx as u8,
                dst: 0,
                src1: av,
                src2: 0,
                imm: 0,
            },
            span,
        );
        if let Some(&p) = fb.var_param_origin.get(&av) {
            arg_param_map[idx] = p;
        }
        if let Some(&sm) = fb.var_sanitize_mask.get(&av) {
            arg_sanitize_mask |= sm;
        }
    }
    let ret_var = fb.alloc_tmp();
    let (blk, local_off) = fb.emit(
        MapleInst {
            op: OP_CALL_SUMMARY,
            aux: capped as u8,
            dst: ret_var,
            src1: u16::MAX,
            src2: 0,
            imm: u32::MAX as u64,
        },
        span,
    );
    let cs_idx = fb.call_sites.len();
    fb.call_sites.push(PendingCallSite {
        inst_idx: 0,
        block_idx: blk as u16,
        callee_raw: info.callee_name.clone(),
        receiver_name: None,
        receiver_type: None,
        method_name: info.callee_name,
        receiver_var: None,
        arg_vars: eff_args,
        arg_kw_names: Vec::new(),
        ret_var,
        arg_param_map,
        arg_sanitize_mask,
        ret_reaches_caller_ret: false,
        start_byte: span.0,
        end_byte: span.1,
        resolved_targets: Vec::new(),
        receiver_source_call: None,
        speculative_sink_insts: Vec::new(),
    });
    fb.call_locs.push((cs_idx, blk, local_off));
    Some(ret_var)
}
