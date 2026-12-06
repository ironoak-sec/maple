//! Call expression lowering, charset stripping, taint-preserving transformers, buffer out-params, higher-order callbacks, and MNet inference.

use super::*;

pub(super) fn lower_call_expr(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    parts: CallParts<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let CallParts {
        mut callee_raw,
        args: arg_nodes,
        receiver_node,
        callee_expr_node,
        macro_arg_slices,
        turbofish_type,
    } = parts;
    let (mut receiver_opt, mut method_name) = split_callee(&callee_raw);

    // 0. Direct invocation of a call/lambda expression (`make_reader(x)()`, `(lambda: raw)()`):
    //    lower the callee expression first, lower any args, and propagate the returned closure's
    //    captured taint & CharSet128 into the invocation result!
    if let Some(ce_node) = callee_expr_node {
        let ce_var = lower_expr(fb, ce_node, depth + 1);
        let mut call_args = Vec::with_capacity(arg_nodes.len());
        for &arg_node in &arg_nodes {
            call_args.push(lower_expr(fb, arg_node, depth + 1));
        }
        if let Some(lname) = fb.tmp_lambda_fn.get(&ce_var).cloned() {
            let ret_var = emit_direct_callback_call(fb, &lname, &call_args, span);
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: ret_var,
                    src1: ret_var,
                    src2: ce_var,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(ret_var, ret_var, ce_var);
            return ret_var;
        }
        if let Some(cname) = fb.var_dynamic_callee.get(&ce_var).cloned() {
            let ret_var = emit_direct_callback_call(fb, &cname, &call_args, span);
            fb.var_resolved_type.insert(ret_var, cname);
            return ret_var;
        }
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: ce_var,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, ce_var);
        for av in call_args {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: dst,
                    src2: av,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, dst, av);
        }
        return dst;
    }

    // 0a. Anonymous inner class on Java `new Base() { ... }.method(...)` AND standalone
    //     `new Supplier<String>() { ... }` AND PHP `new class($in) { ... }`.
    let mut anon_class_type: Option<String> = None;
    let mut anon_body_node: Option<NodeRef<'_, '_>> = None;
    let mut is_local_anon_class_ctor = false;
    if let Some(rnode) = receiver_node
        && let Some(anon_body) = find_first(rnode, |n| {
            n.kind() == "opt_anon_body" && !node_text(n).trim().is_empty()
        })
    {
        let idx = fb.nested_functions.len();
        let synth_cls = format!("__anon_{}_{idx}", fb.name);
        let prev_cls = fb.class_name.replace(synth_cls.clone());
        let mut astack = vec![anon_body];
        while let Some(cur) = astack.pop() {
            if is_function_node(fb.language, cur) {
                lower_nested_function(fb, cur, &[]);
                continue;
            }
            push_children_rev(&mut astack, cur);
        }
        fb.class_name = prev_cls;
        anon_class_type = Some(synth_cls);
    } else if fb.language == "java"
        && receiver_node.is_none()
        && let Some(anon_body) = find_first(node, |n| {
            n.kind() == "opt_anon_body" && !node_text(n).trim().is_empty()
        })
    {
        let idx = fb.nested_functions.len();
        let synth_cls = format!("__anon_{}_{idx}", fb.name);
        let prev_cls = fb.class_name.replace(synth_cls.clone());
        let mut astack = vec![anon_body];
        while let Some(cur) = astack.pop() {
            if is_function_node(fb.language, cur) {
                lower_nested_function(fb, cur, &[]);
                continue;
            }
            push_children_rev(&mut astack, cur);
        }
        fb.class_name = prev_cls;
        anon_class_type = Some(synth_cls);
        anon_body_node = Some(anon_body);
        is_local_anon_class_ctor = true;
    }

    // 0b. ALWAYS lower compound receiver expression FIRST so inner sinks, inner sources,
    //     inner direct checks (`new Random()`), and inner cross-file calls execute AND their
    //     taint propagates through the outer call!
    let is_path_canon_method = matches!(
        method_name.to_ascii_lowercase().as_str(),
        "getcanonicalfile"
            | "getcanonicalpath"
            | "canonicalfile"
            | "canonicalpath"
            | "normalize"
            | "resolve"
            | "torealpath"
            | "toabsolutepath"
    );
    let recv_expr_var = receiver_node.map(|rnode| {
        let prev_sup = fb.suppress_eager_path_ctor_sink;
        if is_path_canon_method {
            fb.suppress_eager_path_ctor_sink = true;
        }
        let rv = lower_expr(fb, rnode, depth + 1);
        fb.suppress_eager_path_ctor_sink = prev_sup;
        rv
    });

    let is_route_reg = catalog::is_route_registration_call(&callee_raw);

    // C/C++ variadic initializers `va_start(ap, ...)` / `va_copy(dst, src)`: initialize arg 0
    // BEFORE lowering arg expressions so `ap` / `dst` is never flagged as read-before-initialized!
    if is_c_or_cpp(fb.language)
        && receiver_opt.is_none()
        && matches!(
            method_name.as_str(),
            "va_start" | "va_copy" | "__builtin_va_start" | "__builtin_va_copy"
        )
        && let Some(&first_arg) = arg_nodes.first()
    {
        let arg0_txt = node_text(first_arg).trim().trim_matches(['(', ')']).trim();
        if is_simple_ident(arg0_txt) {
            let norm = normalize_var_name(fb.language, arg0_txt);
            if let Some(&v) = fb.var_ids.get(&norm) {
                fb.c_uninit_vars.remove(&v);
            }
        }
    }

    // Lower all argument expressions (handling Rust macro token-group slices and inline lambdas).
    let mut arg_vars = Vec::new();
    let mut arg_texts = Vec::new();
    let mut arg_const_strs = Vec::new();
    let mut arg_kw_names: Vec<Option<String>> = Vec::new();
    if !macro_arg_slices.is_empty() {
        for sl in &macro_arg_slices {
            let av = lower_macro_arg_slice(fb, sl, span, depth + 1);
            let txt: String = sl.iter().map(|n| node_text(*n).trim()).collect();
            arg_texts.push(txt);
            arg_const_strs.push(fb.var_const_str.get(&av).cloned());
            arg_vars.push(av);
            arg_kw_names.push(None);
        }
    } else {
        arg_vars.reserve(arg_nodes.len());
        arg_texts.reserve(arg_nodes.len());
        arg_const_strs.reserve(arg_nodes.len());
        arg_kw_names.reserve(arg_nodes.len());
        for &arg_node in &arg_nodes {
            arg_kw_names.push(extract_call_arg_kw_name(fb.language, arg_node));
            let unwrapped = unwrap_transparent_expr(arg_node);
            if matches!(
                unwrapped.kind(),
                "arrow_function"
                    | "lambda_expression"
                    | "lambda"
                    | "closure_expression"
                    | "condition_closure_expression"
                    | "function_literal"
                    | "func_literal"
                    | "anonymous_function"
            ) {
                let pass_autoescaped_template = fb.language == "rust"
                    && matches!(
                        method_name.as_str(),
                        "and_then" | "map" | "flat_map" | "filter_map"
                    )
                    && (recv_expr_var
                        .is_some_and(|rv| fb.has_must_safe(rv, effects::TS_FLAG_TEMPLATE_SAFE))
                        || receiver_opt.as_deref().is_some_and(|r| {
                            let norm = normalize_var_name(fb.language, r);
                            fb.var_ids.get(&norm).is_some_and(|&v| {
                                fb.has_must_safe(v, effects::TS_FLAG_TEMPLATE_SAFE)
                            })
                        }));
                let is_promise_exec_arg = matches!(fb.language, "javascript" | "typescript")
                    && callee_raw
                        .split('<')
                        .next()
                        .unwrap_or("")
                        .trim()
                        .eq_ignore_ascii_case("Promise")
                    && arg_vars.is_empty();
                let (lname, caps) = lower_inline_lambda_opts(
                    fb,
                    unwrapped,
                    is_route_reg,
                    pass_autoescaped_template,
                    is_promise_exec_arg,
                );
                let mut tmp = fb.emit_unknown_clean(node_span(arg_node));
                if fb.language == "cpp" && method_name == "set_chunked_content_provider" {
                    for cv in caps {
                        let m = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_MERGE,
                                aux: 0,
                                dst: m,
                                src1: tmp,
                                src2: cv,
                                imm: 0,
                            },
                            node_span(arg_node),
                        );
                        fb.emit_merge_metadata(m, tmp, cv);
                        tmp = m;
                    }
                }
                fb.tmp_lambda_fn.insert(tmp, lname);
                arg_texts.push(node_text(arg_node).trim().to_string());
                arg_const_strs.push(None);
                arg_vars.push(tmp);
            } else {
                let av = lower_expr(fb, arg_node, depth + 1);
                arg_texts.push(node_text(arg_node).trim().to_string());
                arg_const_strs.push(fb.var_const_str.get(&av).cloned());
                arg_vars.push(av);
            }
        }
    }

    // 0c. Local PHP anonymous class (`new class($in) { ... }`): lift AFTER `arg_vars` are lowered
    //     so constructor-initialized fields (`private string $v` / `$this->v = $in;`) are bound to
    //     synthetic parent registers captured by every method of the anonymous class!
    if matches!(fb.language, "php" | "php_only")
        && receiver_node.is_none()
        && node_text(node).trim_start().starts_with("new ")
        && find_first(node, |n| n.kind() == "keyword_class").is_some()
        && let Some(members_node) = find_first(node, |n| n.kind() == "class_members")
    {
        let idx = fb.nested_functions.len();
        let synth_cls = format!("__anon_{}_{idx}", fb.name);
        prescan_class_field_flows(
            fb.language,
            &synth_cls,
            members_node,
            &mut fb.class_field_flows,
        );
        let ctor_fields: Vec<(String, u8)> = fb
            .class_field_flows
            .iter()
            .filter_map(|((cls, field), ff)| {
                (cls == &synth_cls)
                    .then_some(ff.from_ctor_param.map(|pi| (field.clone(), pi)))
                    .flatten()
            })
            .collect();
        for (field, pi) in ctor_fields {
            if let Some(&av) = arg_vars.get(pi as usize) {
                let synth_var_name = format!("__anon_{idx}_field_{field}");
                let sv = fb.get_or_alloc_var(&synth_var_name);
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst: sv,
                        src1: av,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(sv, av);
                fb.anon_ctor_field_vars
                    .insert((synth_cls.clone(), field), synth_var_name);
            }
        }
        let prev_cls = fb.class_name.replace(synth_cls.clone());
        let mut astack = vec![members_node];
        while let Some(cur) = astack.pop() {
            if is_function_node(fb.language, cur) {
                if let Some((mname, mparams, Some(mbody))) =
                    extract_function_parts(fb.language, cur)
                    && mname != "__construct"
                    && mparams.is_empty()
                    && let Some(ret_field) = extract_direct_returned_this_field(mbody)
                {
                    fb.anon_field_getters
                        .insert((synth_cls.clone(), mname), ret_field);
                }
                lower_nested_function(fb, cur, &[]);
                continue;
            }
            push_children_rev(&mut astack, cur);
        }
        fb.class_name = prev_cls;
        anon_class_type = Some(synth_cls);
        is_local_anon_class_ctor = true;
    }

    // Save original local callable variable (for closure capture propagation) and any dynamically
    // resolved class/function name BEFORE rewriting `callee_raw` to `__lambda_*` or `WidgetA`.
    let orig_callee_var: Option<u16> = if receiver_opt.is_none() {
        let norm0 = normalize_var_name(fb.language, &callee_raw);
        fb.var_ids.get(&norm0).copied()
    } else {
        None
    };
    let mut dynamic_class_ctor: Option<String> = None;

    // Redirect functional-interface method calls on tracked lambdas (`fn.apply(x)`,
    // `supplier.get()`, `consumer.accept(x)`, `((s) -> ...).apply(x)`) to the lowered nested
    // lambda function ONLY when there is a receiver (so bare closure calls named `apply(x)`
    // or `get(x)` fall through to `receiver_opt.is_none()` below!).
    let mut redirected_lambda_method = false;
    if (recv_expr_var.is_some() || receiver_opt.is_some())
        && matches!(
            method_name.as_str(),
            "apply"
                | "accept"
                | "call"
                | "invoke"
                | "get"
                | "test"
                | "run"
                | "applyAsInt"
                | "applyAsLong"
                | "applyAsDouble"
                | "getAsInt"
                | "getAsLong"
                | "getAsDouble"
                | "getAsBoolean"
        )
    {
        if let Some(rv) = recv_expr_var
            && let Some(lname) = fb.tmp_lambda_fn.get(&rv).cloned()
        {
            callee_raw = lname.clone();
            receiver_opt = None;
            method_name = lname;
            redirected_lambda_method = true;
        } else if let Some(ref r) = receiver_opt {
            let norm = normalize_var_name(fb.language, r);
            if let Some(lname) = fb.var_lambda_fn.get(&norm).cloned() {
                callee_raw = lname.clone();
                receiver_opt = None;
                method_name = lname;
                redirected_lambda_method = true;
            }
        }
    }
    if !redirected_lambda_method && receiver_opt.is_none() {
        // Python `globals()[cls_name]()` / `locals()[cls_name]()` dynamic callee resolution
        if fb.language == "python"
            && let Some(inner_key) = callee_raw
                .strip_prefix("globals()[")
                .or_else(|| callee_raw.strip_prefix("locals()["))
                .and_then(|s| s.strip_suffix(']'))
        {
            let key_trimmed = inner_key.trim();
            let resolved_name = if is_quoted_string_literal_text(key_trimmed) {
                Some(unquote_string(key_trimmed))
            } else if is_simple_ident(key_trimmed) {
                let knorm = normalize_var_name(fb.language, key_trimmed);
                fb.var_ids
                    .get(&knorm)
                    .and_then(|v| fb.var_const_str.get(v).cloned())
            } else {
                None
            };
            if let Some(cname) = resolved_name {
                dynamic_class_ctor = Some(cname.clone());
                callee_raw = cname.clone();
                method_name = cname;
            }
        }
        let norm = normalize_var_name(fb.language, &callee_raw);
        let c_fn_ptr_target = if is_c_or_cpp(fb.language) {
            let fn_ptr_key = callee_raw
                .trim()
                .trim_start_matches('(')
                .trim_end_matches(')')
                .trim()
                .trim_start_matches('*')
                .trim();
            let norm_key = normalize_var_name(fb.language, fn_ptr_key);
            fb.var_fn_ptr_target
                .get(&norm_key)
                .cloned()
                .or_else(|| fb.file_ctx.c_fn_ptr_aliases.get(fn_ptr_key).cloned())
        } else {
            None
        };
        if let Some(lname) = fb.var_lambda_fn.get(&norm).cloned() {
            callee_raw = lname.clone();
            method_name = lname;
        } else if let Some(&v) = fb.var_ids.get(&norm)
            && let Some(cname) = fb.var_dynamic_callee.get(&v).cloned()
        {
            dynamic_class_ctor = Some(cname.clone());
            callee_raw = cname.clone();
            method_name = cname;
        } else if let Some(target) = c_fn_ptr_target {
            callee_raw = target.clone();
            method_name = target;
        }
    }

    let recv_str = receiver_opt.as_deref();
    let recv_type_opt = anon_class_type
        .clone()
        .or_else(|| recv_expr_var.and_then(|rv| fb.var_resolved_type.get(&rv).cloned()))
        .or_else(|| fb.lookup_var_type(recv_str))
        .or_else(|| recv_str.and_then(infer_type_from_rhs_text));
    let callee_lower = callee_raw.to_ascii_lowercase();
    let method_lower = method_name.to_ascii_lowercase();

    // Promise executor `resolve(val)` inside `new Promise((resolve) => { ... resolve(val); })`:
    // accumulate `val` as the executor's resolved return value so `await new Promise(...)` gets it!
    if receiver_opt.is_none()
        && let Some(ref res_param) = fb.promise_resolve_param
        && normalize_var_name(fb.language, &method_name) == *res_param
        && let Some(&v0) = arg_vars.first()
    {
        fb.promise_resolve_ret_var = Some(match fb.promise_resolve_ret_var {
            None => v0,
            Some(prev) => {
                let m = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: m,
                        src1: prev,
                        src2: v0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(m, prev, v0);
                m
            }
        });
    }

    // JS/TS `new Promise((resolve, reject) => { ... })` / `new Promise<T>(...)`: directly invoke
    // the lowered executor lambda with its captured variables and return its resolved value!
    if matches!(fb.language, "javascript" | "typescript")
        && callee_lower.split('<').next().unwrap_or("").trim() == "promise"
        && receiver_opt.is_none()
        && let Some(&a0) = arg_vars.first()
        && let Some(lname) = fb.tmp_lambda_fn.get(&a0).cloned().or_else(|| {
            arg_texts.first().and_then(|t| {
                fb.var_lambda_fn
                    .get(&normalize_var_name(fb.language, t.trim()))
                    .cloned()
            })
        })
    {
        return emit_direct_callback_call(fb, &lname, &[], span);
    }

    // Direct `NORETURN` call termination: mark block as a noreturn terminator so fallthrough
    // edges are suppressed and the inter-procedural linker can propagate `is_noreturn` transitively.
    if is_builtin_noreturn_call(fb.language, &callee_lower, &method_lower) {
        fb.noreturn_blocks.insert(fb.cur_block);
        fb.mark_terminated();
    }

    // Resolve concrete receiver variable if receiver is a simple identifier, expression var,
    // or `this.field` / `self.field` with tracked constructor/setter provenance.
    let resolved_recv_var = recv_expr_var.or_else(|| {
        recv_str.and_then(|r| {
            let trimmed = r.trim().trim_start_matches('$');
            if is_simple_ident(trimmed) {
                let norm = normalize_var_name(fb.language, r);
                fb.var_ids.get(&norm).copied()
            } else if let Some((obj_t, field_n)) = decompose_field_lhs(r)
                && matches!(obj_t.as_str(), "self" | "this" | "$this")
                && !fb.is_constructor
                && let Some(ref cls) = fb.class_name
                && let Some(&ff) = fb.class_field_flows.get(&(cls.clone(), field_n))
                && ff.source_mask != 0
            {
                let rv = fb.alloc_tmp();
                let seed_mask = ff.source_mask
                    | ALL_INJECTION_HAZ
                    | param_tag_bit(ff.from_ctor_param.unwrap_or(0));
                fb.emit(
                    MapleInst {
                        op: OP_SOURCE,
                        aux: 0,
                        dst: rv,
                        src1: 0,
                        src2: 0,
                        imm: seed_mask,
                    },
                    span,
                );
                fb.var_source_mask.insert(rv, seed_mask);
                Some(rv)
            } else {
                None
            }
        })
    });

    // High-precision nullability check (`CWE-476`): dereferencing a maybe-null variable via method call
    // (skip optional chaining `?.` / `?->`, and in Rust only fire on `.unwrap()` — never on `.is_some()` / `.unwrap_or()`).
    let call_text_raw = node_text(node);
    let is_null_deref_call = if fb.language == "rust" {
        method_name == "unwrap"
    } else {
        !call_text_raw.contains("?.")
            && !call_text_raw.contains("?->")
            && !matches!(
                method_lower.as_str(),
                "ispresent" | "isempty" | "orelse" | "orelseget" | "is_some" | "is_none"
            )
    };
    if is_null_deref_call
        && let Some(rv) = resolved_recv_var
        && fb.maybe_null_vars.contains(&rv)
    {
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CHECK,
                dst: 22,
                src1: rv,
                src2: 0,
                imm: TS_MAYBE_NULL,
            },
            span,
        );
    }

    // 0c. Concrete Small-String & Base64 Micro-Evaluator (`<= 128` bytes):
    //     eliminates the irreversible FNV-1a hash blind spot for `charAt`, `substring`, `len`,
    //     `toLowerCase`, `toUpperCase`, `replace`, `startsWith`, `contains`, Base64 encode/decode!
    if let Some(folded_var) = try_eval_const_string_call(
        fb,
        &callee_lower,
        &method_lower,
        resolved_recv_var,
        &arg_vars,
        span,
    ) {
        if is_c_or_cpp(fb.language)
            && matches!(
                method_lower.as_str(),
                "atoi" | "std::atoi" | "stoi" | "std::stoi"
            )
        {
            fb.emit(
                MapleInst {
                    op: OP_INT_CHECK,
                    aux: INT_CHECK_I32_RANGE,
                    dst: 31,
                    src1: folded_var,
                    src2: 0,
                    imm: HAZ_MEM_OOB,
                },
                span,
            );
        }
        return folded_var;
    }

    // 1. Direct semantic checks (Weak Cipher, Weak Hash, Weak PRNG, TLS Bypass, Insecure Cookie)
    if let Some(m) =
        catalog::check_direct_call(&callee_raw, &method_name, &arg_texts, &arg_const_strs)
    {
        fb.push_direct(m.rule_id, span, m.message, &callee_raw);
    }
    // Go `math/rand` import-gated weak PRNG check (zero FP when `crypto/rand` is imported!)
    if fb.language == "go"
        && fb.file_ctx.go_imports_math_rand
        && catalog::is_go_math_rand_call(&callee_lower)
    {
        fb.push_direct(
            18,
            span,
            format!(
                "Go `math/rand` call `{callee_raw}` uses a non-cryptographic PRNG; use `crypto/rand`"
            ),
            &callee_raw,
        );
    }

    // 1-pre. Python `getattr(mod, name)` & `pathlib.Path` constructors
    if fb.language == "python" {
        if callee_lower == "getattr"
            && let Some(Some(attr_name)) = arg_const_strs.get(1)
        {
            let dst = fb.emit_unknown_clean(span);
            fb.var_dynamic_callee.insert(dst, attr_name.clone());
            return dst;
        }
        if matches!(
            callee_lower.as_str(),
            "pathlib.path"
                | "pathlib.purepath"
                | "pathlib.posixpath"
                | "pathlib.windowspath"
                | "path"
                | "purepath"
                | "posixpath"
                | "windowspath"
                | "path.cwd"
                | "pathlib.path.cwd"
                | "path.home"
                | "pathlib.path.home"
        ) && arg_vars
            .iter()
            .all(|av| fb.var_const_str.contains_key(av) || fb.var_const_int.contains_key(av))
        {
            // Constant or 0-arg `Path("/var/data")` / `Path.cwd()` MUST still be tagged in `path_vars`
            // so `Path("/var/data") / user_input` propagates path taint via binary `/`!
            let dst = if let Some(&a0) = arg_vars.first() {
                let d = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst: d,
                        src1: a0,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(d, a0);
                d
            } else {
                fb.emit_unknown_clean(span)
            };
            fb.path_vars.insert(dst);
            return dst;
        }
    }

    // 1-pre-php. PHP `array(...)`, queue `array_shift`/`array_pop`/`array_push`/`array_unshift`,
    //            `settype($x, "int"|...)` & `filter_var($x, $filter)` exact modeling
    if matches!(fb.language, "php" | "php_only") {
        if callee_lower == "array" {
            let has_assoc = arg_texts.iter().any(|t| t.contains("=>"));
            if has_assoc {
                return lower_dict_literal(fb, node, span, depth + 1);
            }
            let obj_var = fb.emit_unknown_clean(span);
            let mut all_const_values = !arg_vars.is_empty();
            let mut all_const_lits: Option<Vec<String>> = Some(Vec::new());
            let mut has_non_str_elem = false;
            let mut has_empty_elem = false;
            for (idx, &av) in arg_vars.iter().enumerate() {
                let raw = arg_texts.get(idx).map(String::as_str).unwrap_or("");
                if !is_clean_const_var(fb, av, raw) {
                    all_const_values = false;
                }
                if let Some(ref mut lits) = all_const_lits {
                    if let Some(s) = fb.var_const_str.get(&av) {
                        if s.is_empty() {
                            has_empty_elem = true;
                        }
                        lits.push(s.clone());
                    } else if let Some(&ci) = fb.var_const_int.get(&av) {
                        has_non_str_elem = true;
                        lits.push(ci.to_string());
                    } else {
                        all_const_lits = None;
                    }
                }
                fb.emit(
                    MapleInst {
                        op: OP_STORE_KEY,
                        aux: 1,
                        dst: obj_var,
                        src1: 0,
                        src2: av,
                        imm: fnv1a_56(idx.to_string().as_bytes()),
                    },
                    span,
                );
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: obj_var,
                        src1: obj_var,
                        src2: av,
                        imm: 0,
                    },
                    span,
                );
            }
            fb.var_list_items.insert(
                obj_var,
                arg_vars
                    .iter()
                    .copied()
                    .take(MAX_LIST_TRACKED_ITEMS)
                    .collect(),
            );
            if all_const_values {
                fb.const_value_maps.insert(obj_var);
            }
            if let Some(lits) = all_const_lits
                && !lits.is_empty()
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
            return obj_var;
        }
        let php_callee = callee_lower.trim_start_matches('\\');
        if matches!(php_callee, "array_shift" | "array_pop")
            && let Some(&q_var) = arg_vars.first()
        {
            let popped = fb.var_list_items.get_mut(&q_var).and_then(|items| {
                if items.is_empty() {
                    None
                } else if php_callee == "array_shift" {
                    Some(items.remove(0))
                } else {
                    items.pop()
                }
            });
            let src_v = popped.unwrap_or(q_var);
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: src_v,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, src_v);
            return dst;
        }
        if matches!(php_callee, "array_push" | "array_unshift") && arg_vars.len() >= 2 {
            let q_var = arg_vars[0];
            fb.invalidate_container_immutability(q_var);
            fb.invalidate_copy_aliases(q_var);
            for &val_v in &arg_vars[1..] {
                if !is_clean_const_var(fb, val_v, "") {
                    fb.const_value_maps.remove(&q_var);
                }
                if let Some(items) = fb.var_list_items.get_mut(&q_var)
                    && items.len() < MAX_LIST_TRACKED_ITEMS
                {
                    if php_callee == "array_unshift" {
                        items.insert(0, val_v);
                    } else {
                        items.push(val_v);
                    }
                }
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: q_var,
                        src1: q_var,
                        src2: val_v,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(q_var, q_var, val_v);
            }
            return q_var;
        }
        if php_callee == "array_splice"
            && let Some(&q_var) = arg_vars.first()
        {
            fb.invalidate_container_immutability(q_var);
            fb.invalidate_copy_aliases(q_var);
            if let Some(&rep_v) = arg_vars.get(3) {
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: q_var,
                        src1: q_var,
                        src2: rep_v,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(q_var, q_var, rep_v);
            }
            return q_var;
        }
        if php_callee == "strtr" && arg_vars.len() >= 2 {
            let rhs_v = if arg_vars.len() >= 3 {
                arg_vars[2]
            } else {
                arg_vars[1]
            };
            let mut acc = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: acc,
                    src1: arg_vars[0],
                    src2: rhs_v,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(acc, arg_vars[0], rhs_v);
            // In 2-arg `strtr($tpl, ['{0}' => $val, ...])`, `lower_dict_literal` stores entry
            // values via `OP_STORE_KEY` rather than scalar `OP_MERGE`, so explicitly merge every
            // replacement value from the literal array into the returned string!
            if arg_vars.len() == 2
                && let Some(&pairs_node) = arg_nodes.get(1)
            {
                for (_, val_node) in extract_php_assoc_literal_entries(pairs_node) {
                    let vv = lower_expr(fb, val_node, depth + 1);
                    let next = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_MERGE,
                            aux: 0,
                            dst: next,
                            src1: acc,
                            src2: vv,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_merge_metadata(next, acc, vv);
                    acc = next;
                }
            }
            return acc;
        }
        // PHP outbound HTTP fetch `file_get_contents('http://...')` / `'https://...'` with a
        // clean constant URL returns untrusted remote HTTP response bytes (`BIT_HTTP_BODY`)!
        if php_callee == "file_get_contents"
            && let Some(&a0) = arg_vars.first()
            && fb.var_source_mask.get(&a0).copied().unwrap_or(0) == 0
            && !fb.var_param_origin.contains_key(&a0)
            && arg_const_strs
                .first()
                .and_then(|o| o.as_deref())
                .is_some_and(|u| {
                    let ul = u.trim().to_ascii_lowercase();
                    ul.starts_with("http://") || ul.starts_with("https://")
                })
        {
            let dst = fb.alloc_tmp();
            let mask = maple_abi::BIT_HTTP_BODY | ALL_INJECTION_HAZ;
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
        // PHP `file_put_contents($path, $content)`: track content written to local file path
        // variable so subsequent `include $path` / `require $path` catches Code Injection (CWE-94)!
        // Do NOT return early so Path Traversal checks on `$path` still run below.
        if php_callee == "file_put_contents" && arg_vars.len() >= 2 {
            let path_v = arg_vars[0];
            let content_v = arg_vars[1];
            let merged_content = if let Some(&prev_c) = fb.php_file_content_var.get(&path_v) {
                let m = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: m,
                        src1: prev_c,
                        src2: content_v,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(m, prev_c, content_v);
                m
            } else {
                content_v
            };
            fb.php_file_content_var.insert(path_v, merged_content);
        }
        // PHP `response()->stream($cb, ...)` and `new StreamedResponse($cb, ...)`:
        // dispatch the streaming callback `$cb()` so sinks inside (`echo ...`) are analyzed!
        if (method_name == "StreamedResponse"
            || (method_lower == "stream"
                && (recv_str.is_some_and(|r| r.to_ascii_lowercase().contains("response"))
                    || recv_type_opt
                        .as_deref()
                        .is_some_and(|t| t.to_ascii_lowercase().contains("response")))))
            && let Some(&cb_var) = arg_vars.first()
        {
            if let Some(lname) = fb.tmp_lambda_fn.get(&cb_var).cloned().or_else(|| {
                arg_texts.first().and_then(|t| {
                    fb.var_lambda_fn
                        .get(&normalize_var_name(fb.language, t.trim()))
                        .cloned()
                })
            }) {
                let _ = emit_direct_callback_call(fb, &lname, &[], span);
            }
            return fb.emit_unknown_clean(span);
        }
        // PHP `response($body, $status, $headers)` & `new Response($body, $status, $headers)`:
        // track `$body` on the returned response handle AND inspect inline `$headers` array for
        // `'Location' => $url` (Open Redirect rule 11) and `'Content-Type' => 'text/html...'` (XSS rule 3)!
        if (php_callee == "response" && receiver_opt.is_none())
            || (method_name == "Response" && !callee_raw.contains("->"))
        {
            let resp_var = fb.emit_unknown_clean(span);
            fb.var_resolved_type
                .insert(resp_var, "Response".to_string());
            if let Some(&body_v) = arg_vars.first() {
                fb.php_response_body_var.insert(resp_var, body_v);
            }
            if let Some(&hdr_node) = arg_nodes.get(2) {
                for (hkey, hval_node) in extract_php_assoc_literal_entries(hdr_node) {
                    if hkey.eq_ignore_ascii_case("location") || hkey.eq_ignore_ascii_case("refresh")
                    {
                        let hv = lower_expr(fb, hval_node, depth + 1);
                        emit_sink_inst(fb, 11, HAZ_REDIRECT, None, hv, span);
                    } else if hkey.eq_ignore_ascii_case("content-type") {
                        let hv = lower_expr(fb, hval_node, depth + 1);
                        let ct = fb
                            .var_const_str
                            .get(&hv)
                            .cloned()
                            .unwrap_or_else(|| unquote_string(node_text(hval_node).trim()));
                        let ctl = ct.to_ascii_lowercase();
                        if (ctl.contains("text/html") || ctl.contains("application/xhtml"))
                            && let Some(&body_v) = arg_vars.first()
                        {
                            emit_sink_inst(fb, 3, HAZ_XSS, Some("html"), body_v, span);
                        }
                    }
                }
            }
            return resp_var;
        }
        // PHP chained `response($html)->header('Content-Type', 'text/html')`: emit XSS on `$html`
        // when setting an HTML Content-Type header (while still letting `'Location'` fall through
        // to the Open Redirect header sink below!).
        if method_lower == "header"
            && let Some(rv) = resolved_recv_var
            && let Some(&body_v) = fb.php_response_body_var.get(&rv)
            && arg_vars.len() >= 2
            && arg_const_strs
                .first()
                .and_then(|o| o.as_deref())
                .is_some_and(|k| k.trim().eq_ignore_ascii_case("content-type"))
        {
            let ct = arg_const_strs
                .get(1)
                .and_then(|o| o.as_deref())
                .unwrap_or("");
            let ctl = ct.to_ascii_lowercase();
            if ctl.contains("text/html") || ctl.contains("application/xhtml") {
                emit_sink_inst(fb, 3, HAZ_XSS, Some("html"), body_v, span);
            }
            let dst = fb.emit_unknown_clean(span);
            fb.php_response_body_var.insert(dst, body_v);
            return dst;
        }
        if method_lower == "settype"
            && arg_vars.len() >= 2
            && let Some(Some(ty_s)) = arg_const_strs.get(1)
            && matches!(
                ty_s.trim().to_ascii_lowercase().as_str(),
                "int" | "integer" | "float" | "double" | "bool" | "boolean"
            )
            && let Some(tname) = arg_texts.first().and_then(|t| extract_out_param_var(t))
        {
            let x_var = fb.get_or_alloc_var(&tname);
            let san_tmp = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_SANITIZE,
                    aux: 0,
                    dst: san_tmp,
                    src1: x_var,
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
                    dst: x_var,
                    src1: san_tmp,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
            let prev = fb.var_sanitize_mask.get(&x_var).copied().unwrap_or(0);
            fb.var_sanitize_mask.insert(x_var, prev | ALL_INJECTION_HAZ);
            return fb.emit_const_int(1, span);
        }
        if method_lower == "filter_var" && !arg_vars.is_empty() {
            let input_v = arg_vars[0];
            let filt_upper = arg_texts
                .get(1)
                .map(|s| s.to_ascii_uppercase())
                .unwrap_or_default();
            if filt_upper.contains("FILTER_SANITIZE_NUMBER_INT")
                || filt_upper.contains("FILTER_SANITIZE_NUMBER_FLOAT")
                || filt_upper.contains("FILTER_VALIDATE_INT")
                || filt_upper.contains("FILTER_VALIDATE_FLOAT")
                || filt_upper.contains("FILTER_VALIDATE_BOOLEAN")
                || filt_upper.contains("FILTER_VALIDATE_BOOL")
                || filt_upper.contains("FILTER_VALIDATE_IP")
                || filt_upper.contains("FILTER_VALIDATE_MAC")
            {
                let san_tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: san_tmp,
                        src1: input_v,
                        src2: 0,
                        imm: ALL_INJECTION_HAZ,
                    },
                    span,
                );
                let cs = if filt_upper.contains("FILTER_VALIDATE_IP")
                    || filt_upper.contains("FILTER_VALIDATE_MAC")
                {
                    MapleCharSet128::hex().union(MapleCharSet128::from_bytes(b".:-"))
                } else {
                    MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.eE"))
                };
                let mask_idx = fb.intern_charset_mask(cs);
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_CHARSET_INTERSECT,
                        aux: 0,
                        dst,
                        src1: san_tmp,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
                if let Some(&p) = fb.var_param_origin.get(&input_v) {
                    fb.var_param_origin.insert(dst, p);
                }
                let prev = fb.var_sanitize_mask.get(&input_v).copied().unwrap_or(0);
                fb.var_sanitize_mask.insert(dst, prev | ALL_INJECTION_HAZ);
                return dst;
            }
            if filt_upper.contains("FILTER_SANITIZE_SPECIAL_CHARS")
                || filt_upper.contains("FILTER_SANITIZE_FULL_SPECIAL_CHARS")
            {
                let no_encode_quotes = arg_texts.get(2).is_some_and(|s| {
                    s.to_ascii_uppercase()
                        .contains("FILTER_FLAG_NO_ENCODE_QUOTES")
                });
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst,
                        src1: input_v,
                        src2: 0,
                        imm: HAZ_XSS,
                    },
                    span,
                );
                if let Some(&p) = fb.var_param_origin.get(&input_v) {
                    fb.var_param_origin.insert(dst, p);
                }
                if let Some(&sm) = fb.var_source_mask.get(&input_v) {
                    fb.var_source_mask.insert(dst, sm & !HAZ_XSS);
                }
                let prev = fb.var_sanitize_mask.get(&input_v).copied().unwrap_or(0);
                fb.var_sanitize_mask.insert(dst, prev | HAZ_XSS);
                if no_encode_quotes {
                    let cs = MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"<>&"));
                    let mask_idx = fb.intern_charset_mask(cs);
                    let narrowed = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_CHARSET_INTERSECT,
                            aux: 0,
                            dst: narrowed,
                            src1: dst,
                            src2: 0,
                            imm: mask_idx,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(narrowed, dst);
                    return narrowed;
                }
                return dst;
            }
            if filt_upper.contains("FILTER_SANITIZE_MAGIC_QUOTES")
                || filt_upper.contains("FILTER_SANITIZE_ADD_SLASHES")
            {
                let san_tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: san_tmp,
                        src1: input_v,
                        src2: 0,
                        imm: HAZ_SQLI,
                    },
                    span,
                );
                let mask_idx = fb.intern_charset_mask(MapleCharSet128::after_sql_escape());
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_CHARSET_INTERSECT,
                        aux: 0,
                        dst,
                        src1: san_tmp,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
                if let Some(&p) = fb.var_param_origin.get(&input_v) {
                    fb.var_param_origin.insert(dst, p);
                }
                if let Some(&sm) = fb.var_source_mask.get(&input_v) {
                    fb.var_source_mask.insert(dst, sm & !HAZ_SQLI);
                }
                let prev = fb.var_sanitize_mask.get(&input_v).copied().unwrap_or(0);
                fb.var_sanitize_mask.insert(dst, prev | HAZ_SQLI);
                return dst;
            }
            // `FILTER_SANITIZE_EMAIL` / `FILTER_VALIDATE_EMAIL` / unknown filters do NOT clear
            // SQLi/LDAPI/XPathI/CodeI/CMDi -> propagate full input taint via `OP_COPY`!
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: input_v,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, input_v);
            return dst;
        }
        if method_lower == "filter_input" && arg_vars.len() >= 2 {
            let input_type_upper = arg_texts
                .first()
                .map(|s| s.to_ascii_uppercase())
                .unwrap_or_default();
            let src_bit = if input_type_upper.contains("INPUT_COOKIE") {
                maple_abi::BIT_HTTP_COOKIE
            } else if input_type_upper.contains("INPUT_ENV") {
                maple_abi::BIT_ENV_VAR
            } else if input_type_upper.contains("INPUT_SERVER") {
                maple_abi::BIT_HTTP_HEADER
            } else {
                maple_abi::BIT_HTTP_PARAM
            };
            let filt_upper = arg_texts
                .get(2)
                .map(|s| s.to_ascii_uppercase())
                .unwrap_or_default();
            if filt_upper.contains("FILTER_SANITIZE_NUMBER_INT")
                || filt_upper.contains("FILTER_SANITIZE_NUMBER_FLOAT")
                || filt_upper.contains("FILTER_VALIDATE_INT")
                || filt_upper.contains("FILTER_VALIDATE_FLOAT")
                || filt_upper.contains("FILTER_VALIDATE_BOOLEAN")
                || filt_upper.contains("FILTER_VALIDATE_BOOL")
                || filt_upper.contains("FILTER_VALIDATE_IP")
                || filt_upper.contains("FILTER_VALIDATE_MAC")
            {
                let dst = fb.emit_unknown_clean(span);
                let cs = if filt_upper.contains("FILTER_VALIDATE_IP")
                    || filt_upper.contains("FILTER_VALIDATE_MAC")
                {
                    MapleCharSet128::hex().union(MapleCharSet128::from_bytes(b".:-"))
                } else {
                    MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.eE"))
                };
                let mask_idx = fb.intern_charset_mask(cs);
                let narrowed = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_CHARSET_INTERSECT,
                        aux: 0,
                        dst: narrowed,
                        src1: dst,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
                fb.var_sanitize_mask.insert(narrowed, ALL_INJECTION_HAZ);
                return narrowed;
            }
            let src_var = fb.alloc_tmp();
            let raw_mask = src_bit | ALL_INJECTION_HAZ;
            fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: src_var,
                    src1: 0,
                    src2: 0,
                    imm: raw_mask,
                },
                span,
            );
            fb.var_source_mask.insert(src_var, raw_mask);
            if filt_upper.contains("FILTER_SANITIZE_SPECIAL_CHARS")
                || filt_upper.contains("FILTER_SANITIZE_FULL_SPECIAL_CHARS")
            {
                let no_encode_quotes = arg_texts.get(3).is_some_and(|s| {
                    s.to_ascii_uppercase()
                        .contains("FILTER_FLAG_NO_ENCODE_QUOTES")
                });
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst,
                        src1: src_var,
                        src2: 0,
                        imm: HAZ_XSS,
                    },
                    span,
                );
                fb.var_source_mask.insert(dst, raw_mask & !HAZ_XSS);
                fb.var_sanitize_mask.insert(dst, HAZ_XSS);
                if no_encode_quotes {
                    let cs = MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"<>&"));
                    let mask_idx = fb.intern_charset_mask(cs);
                    let narrowed = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_CHARSET_INTERSECT,
                            aux: 0,
                            dst: narrowed,
                            src1: dst,
                            src2: 0,
                            imm: mask_idx,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(narrowed, dst);
                    return narrowed;
                }
                return dst;
            }
            if filt_upper.contains("FILTER_SANITIZE_MAGIC_QUOTES")
                || filt_upper.contains("FILTER_SANITIZE_ADD_SLASHES")
            {
                let san_tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: san_tmp,
                        src1: src_var,
                        src2: 0,
                        imm: HAZ_SQLI,
                    },
                    span,
                );
                let mask_idx = fb.intern_charset_mask(MapleCharSet128::after_sql_escape());
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_CHARSET_INTERSECT,
                        aux: 0,
                        dst,
                        src1: san_tmp,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
                fb.var_source_mask.insert(dst, raw_mask & !HAZ_SQLI);
                fb.var_sanitize_mask.insert(dst, HAZ_SQLI);
                return dst;
            }
            return src_var;
        }
    }

    // 1a. C / C++ Systems Memory Safety (ABI v3.1 Typestate + OP_INT_CHECK + Format String)
    if is_c_or_cpp(fb.language) {
        // (0) 1-param `#define NAME(x) BODY` constant folding
        if receiver_opt.is_none()
            && arg_texts.len() == 1
            && let Some((param, body)) = fb.file_ctx.c_fn_macros.get(&callee_raw)
        {
            let substituted = substitute_c_macro_ident(body, param, &arg_texts[0]);
            if let Some(n) = eval_c_const_int_expr(fb, &substituted) {
                return fb.emit_const_int(n, span);
            }
        }

        // (i) Deallocation: `free(p)` / `std::free(p)` -> Offset-Ptr check (30) + Double-Free check (24) + set TS_FREED.
        //     When freeing a dereferenced pointer-to-pointer `free(*a)`, NEVER mark `a` itself as `TS_FREED`!
        if matches!(callee_lower.as_str(), "free" | "std::free")
            && let Some(&p_var) = arg_vars.first()
        {
            let is_subobject_free = arg_texts
                .first()
                .is_some_and(|t| !is_simple_ident(t.trim()));
            if is_subobject_free {
                // Freeing a pointee `*a`, struct field `u->buf`, or element `arr[i]`:
                // check/update a separate loaded slot so the enclosing variable stays valid!
                let pointee = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_LOAD_KEY,
                        aux: 1,
                        dst: pointee,
                        src1: p_var,
                        src2: 0,
                        imm: fnv1a_56(arg_texts[0].trim().as_bytes()),
                    },
                    span,
                );
                fb.loaded_field_vars.insert(pointee);
                emit_c_free(fb, pointee, span);
            } else {
                emit_c_free(fb, p_var, span);
            }
            return fb.emit_unknown_clean(span);
        }

        // (ii) Nullable heap allocators: `malloc`, `calloc`, `realloc`
        if matches!(
            callee_lower.as_str(),
            "malloc" | "std::malloc" | "calloc" | "std::calloc" | "realloc" | "std::realloc"
        ) {
            // `realloc(old_p, new_size)` consumes `old_p` -> clear `TS_ALLOCATED` on `old_p`
            if method_lower == "realloc"
                && let Some(&old_p) = arg_vars.first()
            {
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst: old_p,
                        src1: 0,
                        src2: 0,
                        imm: TS_ALLOCATED,
                    },
                    span,
                );
            }
            // CWE-190 dynamic allocation size arithmetic overflow (`malloc(n * sizeof(T))` / `malloc(a + b)`):
            let size_arg_idx = if method_lower == "realloc" { 1 } else { 0 };
            if let (Some(sz_txt), Some(&sz_var)) =
                (arg_texts.get(size_arg_idx), arg_vars.get(size_arg_idx))
                && (sz_txt.contains('*') || sz_txt.contains('+'))
                && !fb.var_const_int.contains_key(&sz_var)
            {
                emit_sink_inst(fb, 31, HAZ_MEM_OOB, None, sz_var, span);
            }
            let dst = fb.emit_unknown_clean(span);
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: TS_MAYBE_NULL | TS_ALLOCATED,
                },
                span,
            );
            fb.maybe_null_vars.insert(dst);
            fb.heap_alloc_vars.insert(dst);
            fb.c_ptr_vars.insert(dst);
            fb.c_ptr_return_vars.insert(dst);
            let cap_opt = match method_lower.as_str() {
                "malloc" => arg_nodes
                    .first()
                    .zip(arg_vars.first())
                    .and_then(|(&an, &av)| extract_c_alloc_cap(fb, an, av)),
                "realloc" => arg_nodes
                    .get(1)
                    .zip(arg_vars.get(1))
                    .and_then(|(&an, &av)| extract_c_alloc_cap(fb, an, av)),
                "calloc" => arg_nodes
                    .first()
                    .zip(arg_vars.first())
                    .and_then(|(&an, &av)| extract_c_alloc_cap(fb, an, av)),
                _ => None,
            };
            if let Some(cap) = cap_opt
                && cap > 0
            {
                let cap_var = fb.emit_const_int(cap, span);
                fb.var_buf_cap.insert(dst, (cap_var, cap));
                fb.var_buf_byte_cap.insert(dst, (cap_var, cap));
            }
            return dst;
        }

        // (iii) Nullable string search/dup helpers: `strdup`, `strndup`, `strchr`, `strrchr`, `strstr`, `memchr`
        if matches!(
            method_lower.as_str(),
            "strdup" | "strndup" | "strchr" | "strrchr" | "strstr" | "memchr"
        ) {
            let dst = if let Some(&a0) = arg_vars.first() {
                let d = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst: d,
                        src1: a0,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(d, a0);
                d
            } else {
                fb.emit_unknown_clean(span)
            };
            let is_dup = matches!(method_lower.as_str(), "strdup" | "strndup");
            let ts_bits = if is_dup {
                TS_MAYBE_NULL | TS_ALLOCATED
            } else {
                TS_MAYBE_NULL
            };
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: ts_bits,
                },
                span,
            );
            fb.maybe_null_vars.insert(dst);
            fb.c_ptr_return_vars.insert(dst);
            fb.c_ptr_vars.insert(dst);
            if is_dup {
                fb.heap_alloc_vars.insert(dst);
            }
            return dst;
        }

        // (iii-b) C `atoi(const_str)` out-of-range signed 32-bit literal check (CWE-190, `rule_id = 31`)
        if matches!(method_lower.as_str(), "atoi" | "std::atoi")
            && let Some(Some(lit)) = arg_const_strs.first()
            && let Ok(parsed) = lit.trim().parse::<i64>()
        {
            let cv = fb.emit_const_int(parsed, span);
            fb.emit(
                MapleInst {
                    op: OP_INT_CHECK,
                    aux: INT_CHECK_I32_RANGE,
                    dst: 31,
                    src1: cv,
                    src2: 0,
                    imm: HAZ_MEM_OOB,
                },
                span,
            );
            return cv;
        }

        // (iv) UAF check (`rule_id = 23`, `TS_FREED`) when passing pointers to C string/mem/print sinks
        if matches!(
            method_lower.as_str(),
            "printf"
                | "fprintf"
                | "sprintf"
                | "snprintf"
                | "puts"
                | "strcpy"
                | "strncpy"
                | "strcat"
                | "strncat"
                | "memcpy"
                | "memmove"
                | "memset"
                | "strlen"
                | "strcmp"
                | "strncmp"
        ) {
            for &av in &arg_vars {
                if !fb.var_const_str.contains_key(&av) && !fb.var_const_int.contains_key(&av) {
                    fb.emit(
                        MapleInst {
                            op: OP_TYPESTATE,
                            aux: TS_OP_CHECK,
                            dst: 23,
                            src1: av,
                            src2: 0,
                            imm: TS_FREED,
                        },
                        span,
                    );
                }
            }
        }

        // (v) CWE-134 Format String (`rule_id = 25`): non-constant format string argument
        let fmt_arg_idx = match method_lower.as_str() {
            "printf" | "vprintf" => Some(0usize),
            "fprintf" | "vfprintf" | "sprintf" | "vsprintf" | "syslog" => Some(1usize),
            "snprintf" | "vsnprintf" | "_snprintf" => Some(2usize),
            _ => None,
        };
        if let Some(fidx) = fmt_arg_idx
            && let Some(&fmt_var) = arg_vars.get(fidx)
            && arg_const_strs.get(fidx).and_then(|o| o.as_ref()).is_none()
            && !arg_texts
                .get(fidx)
                .is_some_and(|t| is_quoted_string_literal_text(t))
        {
            emit_sink_inst(fb, 25, ALL_INJECTION_HAZ, None, fmt_var, span);
        }

        // (vi) CWE-787/120 Buffer Overflow (`rule_id = 26`) via hardware `OP_INT_CHECK`
        //      - `gets(buf)`: unconditionally unsafe!
        if method_lower == "gets" {
            let over = fb.emit_const_int(2, span);
            let one = fb.emit_const_int(1, span);
            fb.emit(
                MapleInst {
                    op: OP_INT_CHECK,
                    aux: INT_CHECK_SIZE_LE,
                    dst: 26,
                    src1: over,
                    src2: one,
                    imm: HAZ_MEM_OOB,
                },
                span,
            );
            if let Some(buf_name) = arg_texts.first().and_then(|t| extract_out_param_var(t)) {
                let buf_var = fb.get_or_alloc_var(&buf_name);
                let mask = maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ | HAZ_MEM_OOB;
                fb.emit(
                    MapleInst {
                        op: OP_SOURCE,
                        aux: 0,
                        dst: buf_var,
                        src1: 0,
                        src2: 0,
                        imm: mask,
                    },
                    span,
                );
                fb.var_source_mask.insert(buf_var, mask);
            }
            return fb.emit_unknown_clean(span);
        }

        //      - `scanf` / `fscanf` / `sscanf`: unbounded `%s` / `%[...]`
        if matches!(method_lower.as_str(), "scanf" | "fscanf" | "sscanf") {
            let fidx = if method_lower == "scanf" {
                0usize
            } else {
                1usize
            };
            if let Some(Some(fmt)) = arg_const_strs.get(fidx) {
                let unbounded = find_unbounded_scanf_s_arg_offsets(fmt);
                for _off in unbounded {
                    let over = fb.emit_const_int(2, span);
                    let one = fb.emit_const_int(1, span);
                    fb.emit(
                        MapleInst {
                            op: OP_INT_CHECK,
                            aux: INT_CHECK_SIZE_LE,
                            dst: 26,
                            src1: over,
                            src2: one,
                            imm: HAZ_MEM_OOB,
                        },
                        span,
                    );
                }
            }
            if matches!(method_lower.as_str(), "scanf" | "fscanf") {
                let mask = maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ | HAZ_MEM_OOB;
                for atxt in arg_texts.iter().skip(fidx + 1) {
                    if let Some(tname) = extract_out_param_var(atxt) {
                        let dst = fb.get_or_alloc_var(&tname);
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
                    }
                }
            } else if let Some(&src_v) = arg_vars.first() {
                for atxt in arg_texts.iter().skip(2) {
                    if let Some(tname) = extract_out_param_var(atxt) {
                        let dst = fb.get_or_alloc_var(&tname);
                        let saved_stack = fb.stack_array_vars.contains(&dst);
                        let saved_cap = fb.var_buf_cap.get(&dst).copied();
                        let saved_bcap = fb.var_buf_byte_cap.get(&dst).copied();
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: src_v,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, src_v);
                        if saved_stack {
                            fb.stack_array_vars.insert(dst);
                        }
                        if let Some(c) = saved_cap {
                            fb.var_buf_cap.insert(dst, c);
                        }
                        if let Some(bc) = saved_bcap {
                            fb.var_buf_byte_cap.insert(dst, bc);
                        }
                    }
                }
            }
            return fb.emit_unknown_clean(span);
        }

        //      - `strcpy(buf, src)` / `strcat(buf, src)` / `sprintf(buf, fmt, ...)` into tracked buffer
        if matches!(method_lower.as_str(), "strcpy" | "strcat")
            && arg_vars.len() >= 2
            && let Some(buf_var) = arg_texts
                .first()
                .and_then(|t| extract_out_param_var(t))
                .and_then(|n| {
                    fb.var_ids
                        .get(&normalize_var_name(fb.language, &n))
                        .copied()
                })
                .or_else(|| arg_vars.first().copied())
            && let Some(&(cap_var, _cap)) = fb.var_buf_byte_cap.get(&buf_var)
        {
            let src_v = arg_vars[1];
            if let Some(Some(src_lit)) = arg_const_strs.get(1) {
                let req_len = fb.emit_const_int((src_lit.len() + 1) as i64, span);
                fb.emit(
                    MapleInst {
                        op: OP_INT_CHECK,
                        aux: INT_CHECK_SIZE_LE,
                        dst: 26,
                        src1: req_len,
                        src2: cap_var,
                        imm: HAZ_MEM_OOB,
                    },
                    span,
                );
            } else {
                fb.emit(
                    MapleInst {
                        op: OP_INT_CHECK,
                        aux: INT_CHECK_SIZE_LE,
                        dst: 26,
                        src1: src_v,
                        src2: cap_var,
                        imm: HAZ_MEM_OOB,
                    },
                    span,
                );
            }
        }
        if matches!(method_lower.as_str(), "sprintf" | "vsprintf")
            && arg_vars.len() >= 2
            && let Some(buf_var) = arg_texts
                .first()
                .and_then(|t| extract_out_param_var(t))
                .and_then(|n| {
                    fb.var_ids
                        .get(&normalize_var_name(fb.language, &n))
                        .copied()
                })
                .or_else(|| arg_vars.first().copied())
            && let Some(&(cap_var, _cap)) = fb.var_buf_byte_cap.get(&buf_var)
        {
            if let Some(Some(fs)) = arg_const_strs.get(1) {
                let mut total_const_len = fs.len();
                let mut has_dynamic_str = false;
                let specs = parse_c_printf_specifiers(fs);
                for (i, &av) in arg_vars.iter().skip(2).enumerate() {
                    let is_num = specs.get(i).copied().unwrap_or(false);
                    if let Some(lit) = fb.var_const_str.get(&av) {
                        total_const_len = total_const_len.saturating_add(lit.len());
                    } else if let Some(&ci) = fb.var_const_int.get(&av) {
                        total_const_len = total_const_len.saturating_add(ci.to_string().len());
                    } else if !is_num {
                        has_dynamic_str = true;
                        fb.emit(
                            MapleInst {
                                op: OP_INT_CHECK,
                                aux: INT_CHECK_SIZE_LE,
                                dst: 26,
                                src1: av,
                                src2: cap_var,
                                imm: HAZ_MEM_OOB,
                            },
                            span,
                        );
                    }
                }
                if !has_dynamic_str {
                    // Subtract 2 bytes per `%s`/`%d` placeholder approximated conservatively
                    let approx_spec_overhead = specs.len() * 2;
                    let req_bytes = total_const_len.saturating_sub(approx_spec_overhead) + 1;
                    let req_len = fb.emit_const_int(req_bytes as i64, span);
                    fb.emit(
                        MapleInst {
                            op: OP_INT_CHECK,
                            aux: INT_CHECK_SIZE_LE,
                            dst: 26,
                            src1: req_len,
                            src2: cap_var,
                            imm: HAZ_MEM_OOB,
                        },
                        span,
                    );
                }
            } else {
                for &av in arg_vars.iter().skip(2) {
                    if !fb.var_const_str.contains_key(&av) && !fb.var_const_int.contains_key(&av) {
                        fb.emit(
                            MapleInst {
                                op: OP_INT_CHECK,
                                aux: INT_CHECK_SIZE_LE,
                                dst: 26,
                                src1: av,
                                src2: cap_var,
                                imm: HAZ_MEM_OOB,
                            },
                            span,
                        );
                    }
                }
            }
        }

        //      - Bounded-size writes into tracked buffer:
        //        `memcpy(buf, src, n)`, `memmove(buf, src, n)`, `strncpy(buf, src, n)`,
        //        `strncat(buf, src, n)`, `read(fd, buf, n)`, `recv(fd, buf, n, f)`, `fgets(buf, n, f)`
        let bounded_write_spec: Option<(usize, usize)> = match method_lower.as_str() {
            "memcpy" | "memmove" | "strncpy" | "strncat" => Some((0, 2)),
            "fgets" => Some((0, 1)),
            "read" | "recv" => Some((1, 2)),
            _ => None,
        };
        if let Some((buf_idx, n_idx)) = bounded_write_spec
            && let Some(&n_var) = arg_vars.get(n_idx)
        {
            let buf_var_opt = arg_texts
                .get(buf_idx)
                .and_then(|t| extract_out_param_var(t))
                .and_then(|n| {
                    fb.var_ids
                        .get(&normalize_var_name(fb.language, &n))
                        .copied()
                })
                .or_else(|| arg_vars.get(buf_idx).copied());
            if let Some(buf_var) = buf_var_opt {
                if let Some(&(cap_var, _cap)) = fb.var_buf_byte_cap.get(&buf_var) {
                    fb.emit(
                        MapleInst {
                            op: OP_INT_CHECK,
                            aux: INT_CHECK_SIZE_LE,
                            dst: 26,
                            src1: n_var,
                            src2: cap_var,
                            imm: HAZ_MEM_OOB,
                        },
                        span,
                    );
                }
                if matches!(method_lower.as_str(), "memcpy" | "memmove")
                    && let Some(&src_v) = arg_vars.get(1)
                {
                    let saved_stack = fb.stack_array_vars.contains(&buf_var);
                    let saved_cap = fb.var_buf_cap.get(&buf_var).copied();
                    let saved_bcap = fb.var_buf_byte_cap.get(&buf_var).copied();
                    fb.emit(
                        MapleInst {
                            op: OP_COPY,
                            aux: 0,
                            dst: buf_var,
                            src1: src_v,
                            src2: 0,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(buf_var, src_v);
                    if saved_stack {
                        fb.stack_array_vars.insert(buf_var);
                    }
                    if let Some(c) = saved_cap {
                        fb.var_buf_cap.insert(buf_var, c);
                    }
                    if let Some(bc) = saved_bcap {
                        fb.var_buf_byte_cap.insert(buf_var, bc);
                    }
                    apply_c_addr_of_arg_clears(fb, &arg_texts, span);
                    return buf_var;
                }
                if matches!(method_lower.as_str(), "fgets" | "read" | "recv") {
                    let src_bit = if method_lower == "recv" {
                        maple_abi::BIT_IPC_NET
                    } else {
                        maple_abi::BIT_CLI_ARG
                    };
                    let mask = src_bit | ALL_INJECTION_HAZ | HAZ_MEM_OOB;
                    fb.emit(
                        MapleInst {
                            op: OP_SOURCE,
                            aux: 0,
                            dst: buf_var,
                            src1: 0,
                            src2: 0,
                            imm: mask,
                        },
                        span,
                    );
                    fb.var_source_mask.insert(buf_var, mask);
                    if method_lower == "fgets" {
                        let ret = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst: ret,
                                src1: buf_var,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(ret, buf_var);
                        fb.c_ptr_return_vars.insert(ret);
                        apply_c_addr_of_arg_clears(fb, &arg_texts, span);
                        return ret;
                    }
                }
            }
        }

        // (vii) Track `size_t` / unsigned returns (`strlen`, `strnlen`, `fwrite`)
        //       and pointer returns (`opendir`, `getcwd`) for CWE-253 wrong return checks.
        //       NOTE: `fread` MUST fall through to Step 2 (`OutParamKind::DirectSource`) so
        //       `arg 0` receives `OP_SOURCE` taint, while `fwrite`/`fputs`/`std::cout.write`
        //       check RFC 3875 CGI `stdout` HTML XSS & HTTP Redirect headers first!
        if matches!(method_lower.as_str(), "fprintf" | "std::fprintf")
            && arg_texts
                .first()
                .is_some_and(|a| matches!(a.trim(), "stdout" | "std::stdout"))
            && let Some(Some(fmt_s)) = arg_const_strs.get(1)
        {
            let fl = fmt_s.to_ascii_lowercase();
            let is_redir_fmt =
                fl.contains("location:") || (fl.contains("refresh:") && fl.contains("url="));
            let is_html_fmt = fl.contains("content-type:") && fl.contains("text/html");
            if is_html_fmt {
                fb.cgi_html_stdout = true;
            }
            for &av in arg_vars.iter().skip(2) {
                if is_redir_fmt {
                    emit_sink_inst(fb, 11, HAZ_REDIRECT, None, av, span);
                }
                if is_html_fmt || fb.cgi_html_stdout {
                    emit_sink_inst(fb, 3, HAZ_XSS, None, av, span);
                }
            }
        }
        if matches!(method_lower.as_str(), "fputs" | "fwrite") {
            let is_stdout = if method_lower == "fputs" {
                arg_texts
                    .get(1)
                    .is_some_and(|a| matches!(a.trim(), "stdout" | "std::stdout"))
            } else {
                arg_texts
                    .get(3)
                    .is_some_and(|a| matches!(a.trim(), "stdout" | "std::stdout"))
            };
            if is_stdout && let Some(&buf_v) = arg_vars.first() {
                if let Some(Some(cs)) = arg_const_strs.first() {
                    let csl = cs.to_ascii_lowercase();
                    if csl.contains("content-type:") && csl.contains("text/html") {
                        fb.cgi_html_stdout = true;
                    }
                }
                if fb.cgi_html_stdout && arg_const_strs.first().and_then(|o| o.as_ref()).is_none() {
                    emit_sink_inst(fb, 3, HAZ_XSS, None, buf_v, span);
                }
                if fb.cgi_redirect_header_vars.contains(&buf_v) {
                    emit_sink_inst(fb, 11, HAZ_REDIRECT, None, buf_v, span);
                }
            }
            if method_lower == "fwrite" {
                apply_c_addr_of_arg_clears(fb, &arg_texts, span);
                let dst = fb.emit_unknown_clean(span);
                fb.c_unsigned_vars.insert(dst);
                return dst;
            }
        }
        if fb.language == "cpp"
            && method_lower == "write"
            && recv_str.is_some_and(|r| matches!(r.trim(), "std::cout" | "cout"))
            && let Some(&buf_v) = arg_vars.first()
        {
            if let Some(Some(cs)) = arg_const_strs.first() {
                let csl = cs.to_ascii_lowercase();
                if csl.contains("content-type:") && csl.contains("text/html") {
                    fb.cgi_html_stdout = true;
                }
            }
            if fb.cgi_html_stdout && arg_const_strs.first().and_then(|o| o.as_ref()).is_none() {
                emit_sink_inst(fb, 3, HAZ_XSS, None, buf_v, span);
            }
            if fb.cgi_redirect_header_vars.contains(&buf_v) {
                emit_sink_inst(fb, 11, HAZ_REDIRECT, None, buf_v, span);
            }
            return fb.emit_unknown_clean(span);
        }
        if matches!(method_lower.as_str(), "strlen" | "strnlen" | "std::strlen") {
            apply_c_addr_of_arg_clears(fb, &arg_texts, span);
            let dst = fb.emit_unknown_clean(span);
            fb.c_unsigned_vars.insert(dst);
            return dst;
        }
        if matches!(method_lower.as_str(), "opendir" | "getcwd") {
            apply_c_addr_of_arg_clears(fb, &arg_texts, span);
            let dst = fb.emit_unknown_clean(span);
            fb.c_ptr_return_vars.insert(dst);
            fb.maybe_null_vars.insert(dst);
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
            return dst;
        }
    }

    // 1b. Unified Typestate Machine Producers, Transitions & Checks (`OP_TYPESTATE`)
    //     - XML Parser Factory / Builder (`TS_XML_UNSAFE`)
    if matches!(
        callee_lower.as_str(),
        "documentbuilderfactory.newinstance"
            | "saxparserfactory.newinstance"
            | "xmlinputfactory.newinstance"
            | "transformerfactory.newinstance"
            | "schemafactory.newinstance"
            | "saxbuilder"
            | "saxreader"
    ) || (method_lower == "newinstance"
        && (callee_lower.contains("documentbuilder")
            || callee_lower.contains("saxparser")
            || callee_lower.contains("xmlinput")
            || callee_lower.contains("transformerfactory")))
    {
        let dst = fb.emit_unknown_clean(span);
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_SET,
                dst,
                src1: 0,
                src2: 0,
                imm: TS_XML_UNSAFE,
            },
            span,
        );
        fb.set_may_unsafe(dst, effects::TS_FLAG_XML_PARSER);
        return dst;
    }
    let effect_call = effects::EffectCall {
        callee_lower: &callee_lower,
        method_name: &method_name,
        method_lower: &method_lower,
        recv_str,
        recv_type: recv_type_opt.as_deref(),
        resolved_recv_var,
        arg_vars: &arg_vars,
        arg_texts: &arg_texts,
        arg_const_strs: &arg_const_strs,
        span,
    };
    if let Some(dst) = effects::try_apply_declarative_effect(fb, &effect_call) {
        return dst;
    }
    //     - Cookie Typestate (`new Cookie(k, v)` -> `TS_COOKIE_NO_SECURE`, `setSecure(true)` clears,
    //       `response.addCookie(c)` checks `TS_COOKIE_NO_SECURE`)
    if method_name == "Cookie" && effects::is_cookie_namespace(recv_str) && arg_vars.len() >= 2 {
        let dst = fb.emit_unknown_clean(span);
        for &av in &arg_vars {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: dst,
                    src2: av,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, dst, av);
        }
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_SET,
                dst,
                src1: 0,
                src2: 0,
                imm: TS_COOKIE_NO_SECURE,
            },
            span,
        );
        fb.cookie_vars.insert(dst);
        return dst;
    }
    if method_lower == "setsecure"
        && let Some(rv) = resolved_recv_var
        && arg_texts
            .first()
            .is_some_and(|a| a.trim().eq_ignore_ascii_case("true"))
    {
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CLEAR,
                dst: rv,
                src1: 0,
                src2: 0,
                imm: TS_COOKIE_NO_SECURE,
            },
            span,
        );
        return rv;
    }
    if method_lower == "addcookie"
        && let Some(&cookie_v) = arg_vars.first()
        && fb.cookie_vars.contains(&cookie_v)
    {
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CHECK,
                dst: 20,
                src1: cookie_v,
                src2: 0,
                imm: TS_COOKIE_NO_SECURE,
            },
            span,
        );
        return fb.emit_unknown_clean(span);
    }

    // 1c. Compiled regex tracking (`re.compile(pat)`, `regexp.MustCompile(pat)`, `Pattern.compile(pat)`,
    //     Rust `Regex::new(pat)`, C POSIX `regcomp(&re, pat, flags)`)
    if callee_lower == "regcomp" && arg_vars.len() >= 2 {
        // SOUNDNESS (Challenger 4.3 / Red-Team 8):
        // 1. Always clear any stale compiled regex charset on `&re` BEFORE recompiling!
        // 2. Require arg 2 (`cflags`) to be a provably `REG_NEWLINE`-free constant flag expression
        //    (`0` / `REG_EXTENDED` / `REG_ICASE` / `REG_NOSUB` combined with `|`)!
        // 3. For POSIX BRE (without `REG_EXTENDED`), reject patterns with ERE metacharacters
        //    (`+`, `?`, `|`, `(`, `)`, `{`, `}`) outside `[...]` to avoid BRE/ERE semantic mismatch.
        let re_var_opt = arg_texts
            .first()
            .and_then(|re_txt| extract_out_param_var(re_txt))
            .map(|re_name| fb.get_or_alloc_var(&re_name));
        if let Some(re_var) = re_var_opt {
            fb.var_regex_charset.remove(&re_var);
        }
        let mut has_reg_extended = false;
        let flags_provably_safe = arg_texts.get(2).is_some_and(|f| {
            let trimmed = f.trim();
            !trimmed.is_empty()
                && trimmed.split('|').all(|part| {
                    let tok = part.trim().trim_matches(['(', ')']).trim();
                    if tok == "REG_EXTENDED" {
                        has_reg_extended = true;
                    }
                    matches!(tok, "0" | "REG_EXTENDED" | "REG_ICASE" | "REG_NOSUB")
                })
        });
        let pat_opt = arg_texts
            .get(1)
            .and_then(|raw| {
                let t = raw.trim();
                is_quoted_string_literal_text(t)
                    .then(|| unquote_regex_literal_for_lang(fb.language, t))
            })
            .or_else(|| arg_const_strs.get(1).and_then(|o| o.clone()));
        let bre_ok = has_reg_extended
            || pat_opt
                .as_deref()
                .is_some_and(is_posix_bre_unambiguous_pattern);
        if flags_provably_safe
            && bre_ok
            && let Some(pat) = pat_opt
            && let Some(cs) =
                charset::compile_anchored_regex_charset_for_lang(&pat, fb.language, true, true)
            && let Some(re_var) = re_var_opt
        {
            fb.var_regex_charset.insert(re_var, cs);
            // A compile-time valid constant POSIX regex literal with safe constant flags
            // succeeds (returns 0), so `if (regcomp(&re, pat, REG_EXTENDED) == 0)` folds cleanly.
            return fb.emit_const_int(0, span);
        }
        return fb.emit_unknown_clean(span);
    }
    if matches!(
        callee_lower.as_str(),
        "re.compile"
            | "regexp.mustcompile"
            | "regexp.compile"
            | "pattern.compile"
            | "regexp"
            | "regex::new"
            | "regex.new"
            | "std::regex"
            | "regex"
    ) {
        let is_cpp_regex =
            fb.language == "cpp" && matches!(callee_lower.as_str(), "std::regex" | "regex");
        let cpp_flags_safe = !is_cpp_regex
            || (arg_texts.len() <= 2
                && is_safe_cpp_regex_flags(arg_texts.get(1).map(String::as_str)));
        let pat_opt = arg_texts
            .first()
            .and_then(|raw| {
                let t = raw.trim();
                is_quoted_string_literal_text(t)
                    .then(|| unquote_regex_literal_for_lang(fb.language, t))
            })
            .or_else(|| arg_const_strs.first().and_then(|o| o.clone()));
        if let Some(pat) = pat_opt {
            let dst = fb.emit_unknown_clean(span);
            if cpp_flags_safe {
                if let Some(cs) =
                    charset::compile_anchored_regex_charset_for_lang(&pat, fb.language, true, true)
                {
                    fb.var_regex_charset.insert(dst, cs);
                    if charset::is_finite_literal_enum_regex_for_lang(&pat, fb.language, true, true)
                    {
                        fb.var_regex_finite_enum.insert(dst);
                    }
                }
                if is_cpp_regex
                    && let Some(fcs) = charset::compile_anchored_regex_charset_for_lang(
                        &pat,
                        fb.language,
                        false,
                        false,
                    )
                {
                    fb.var_regex_fullmatch_charset.insert(dst, fcs);
                }
            }
            if is_redos_pattern(&pat) {
                fb.redos_regex_vars.insert(dst);
            }
            if fb.language == "python"
                && matches!(callee_lower.as_str(), "re.compile" | "regex.compile")
            {
                fb.var_resolved_type.insert(dst, "re.Pattern".to_string());
            }
            return dst;
        }
        if fb.language == "python"
            && matches!(callee_lower.as_str(), "re.compile" | "regex.compile")
        {
            let dst = fb.emit_unknown_clean(span);
            fb.var_resolved_type.insert(dst, "re.Pattern".to_string());
            return dst;
        }
    }

    // 1d. Ordered List / Set / Map / Buffer constructors
    let clean_ctor = method_name
        .trim()
        .strip_prefix("new ")
        .unwrap_or(&method_name)
        .split('<')
        .next()
        .unwrap_or(&method_name)
        .rsplit('.')
        .next()
        .unwrap_or(&method_name)
        .trim();
    if matches!(
        clean_ctor,
        "ArrayList"
            | "LinkedList"
            | "Vector"
            | "CopyOnWriteArrayList"
            | "ArrayDeque"
            | "PriorityQueue"
            | "list"
    ) && arg_vars.is_empty()
    {
        let dst = fb.emit_unknown_clean(span);
        fb.var_list_items.insert(dst, Vec::new());
        return dst;
    }
    // 1-arg JVM collection copy constructors (`new ArrayDeque<>(Arrays.asList(...))`,
    // `new ArrayList<>(other)`, `new LinkedList<>(other)`, etc.) propagate collection taint!
    if matches!(fb.language, "java" | "kotlin")
        && matches!(
            clean_ctor,
            "ArrayDeque"
                | "ArrayList"
                | "LinkedList"
                | "Vector"
                | "CopyOnWriteArrayList"
                | "PriorityQueue"
                | "HashSet"
                | "LinkedHashSet"
                | "TreeSet"
        )
        && arg_vars.len() == 1
    {
        let a0 = arg_vars[0];
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: a0,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, a0);
        fb.var_resolved_type.insert(dst, clean_ctor.to_string());
        return dst;
    }
    // Exact 2-slot key/value entry constructor: `Map.entry(k, v)` / `SimpleEntry(k, v)` /
    // `SimpleImmutableEntry(k, v)` — stores key and value in distinct slots so `e.getKey()`
    // and `e.getValue()` never cross-taint each other!
    if ((callee_lower == "map.entry" || callee_lower.ends_with(".map.entry"))
        || matches!(clean_ctor, "SimpleEntry" | "SimpleImmutableEntry"))
        && arg_vars.len() >= 2
    {
        let dst = fb.emit_unknown_clean(span);
        fb.var_entry_kv.insert(dst, (arg_vars[0], arg_vars[1]));
        fb.var_resolved_type.insert(dst, "Map.Entry".to_string());
        return dst;
    }
    if matches!(method_name.as_str(), "getKey" | "getValue")
        && arg_vars.is_empty()
        && let Some(rv) = resolved_recv_var
        && let Some(&(k_var, v_var)) = fb.var_entry_kv.get(&rv)
    {
        let src_v = if method_name == "getKey" {
            k_var
        } else {
            v_var
        };
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: src_v,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, src_v);
        return dst;
    }
    if receiver_opt.is_none()
        && matches!(
            clean_ctor,
            "Set" | "HashSet" | "TreeSet" | "LinkedHashSet" | "set" | "frozenset"
        )
        && let Some(&a0) = arg_vars.first()
    {
        let dst = fb.emit_unknown_clean(span);
        let cs_opt = fb.var_allowlist_charset.get(&a0).copied().or_else(|| {
            arg_nodes
                .first()
                .and_then(|&an| extract_literal_allowlist_strings(an))
                .and_then(|lits| charset::charset_for_literal_allowlist(&lits))
        });
        if let Some(cs) = cs_opt {
            fb.var_allowlist_charset.insert(dst, cs);
        }
        if fb.const_value_maps.contains(&a0) {
            fb.const_value_maps.insert(dst);
        }
        return dst;
    }
    if receiver_opt.is_none()
        && clean_ctor == "Map"
        && let Some(&a0) = arg_vars.first()
        && let Some(pairs) = fb.var_list_items.get(&a0).cloned()
        && !pairs.is_empty()
    {
        let dst = fb.emit_unknown_clean(span);
        let mut keys_lits: Option<Vec<String>> = Some(Vec::new());
        let mut all_const_vals = true;
        for pair_v in pairs {
            if let Some(pitems) = fb.var_list_items.get(&pair_v)
                && pitems.len() >= 2
            {
                if let Some(ref mut kl) = keys_lits {
                    if let Some(ks) = fb.var_const_str.get(&pitems[0]) {
                        kl.push(ks.clone());
                    } else {
                        keys_lits = None;
                    }
                }
                if !is_clean_const_var(fb, pitems[1], "") {
                    all_const_vals = false;
                }
            } else {
                keys_lits = None;
                all_const_vals = false;
            }
        }
        if let Some(kl) = keys_lits
            && !kl.is_empty()
            && let Some(cs) = charset::charset_for_literal_allowlist(&kl)
        {
            fb.var_allowlist_charset.insert(dst, cs);
        }
        if all_const_vals {
            fb.const_value_maps.insert(dst);
        }
        return dst;
    }
    if (callee_lower == "map.of" || callee_lower.ends_with(".map.of")) && arg_vars.len() >= 2 {
        let dst = fb.emit_unknown_clean(span);
        let mut keys_lits: Option<Vec<String>> = Some(Vec::new());
        let mut all_const_vals = true;
        for chunk in arg_vars.chunks(2) {
            if chunk.len() == 2 {
                if let Some(ref mut kl) = keys_lits {
                    if let Some(ks) = fb.var_const_str.get(&chunk[0]) {
                        kl.push(ks.clone());
                    } else {
                        keys_lits = None;
                    }
                }
                if !is_clean_const_var(fb, chunk[1], "") {
                    all_const_vals = false;
                }
            }
        }
        if let Some(kl) = keys_lits
            && !kl.is_empty()
            && let Some(cs) = charset::charset_for_literal_allowlist(&kl)
        {
            fb.var_allowlist_charset.insert(dst, cs);
        }
        if all_const_vals {
            fb.const_value_maps.insert(dst);
        }
        return dst;
    }
    if matches!(
        callee_lower.as_str(),
        "arrays.aslist"
            | "list.of"
            | "set.of"
            | "collections.singletonlist"
            | "collections.singleton"
    ) || callee_lower.ends_with(".arrays.aslist")
        || callee_lower.ends_with(".list.of")
        || callee_lower.ends_with(".set.of")
        || callee_lower.ends_with(".collections.singletonlist")
        || callee_lower.ends_with(".collections.singleton")
    {
        let dst = fb.emit_unknown_clean(span);
        let mut all_const: Option<Vec<String>> = Some(Vec::new());
        let mut all_const_vals = !arg_vars.is_empty();
        for (idx, &av) in arg_vars.iter().enumerate() {
            if !is_clean_const_var(fb, av, arg_texts.get(idx).map(String::as_str).unwrap_or("")) {
                all_const_vals = false;
            }
            if let Some(ref mut lits) = all_const {
                if let Some(s) = fb.var_const_str.get(&av) {
                    lits.push(s.clone());
                } else {
                    all_const = None;
                }
            }
            fb.emit(
                MapleInst {
                    op: OP_STORE_KEY,
                    aux: 1,
                    dst,
                    src1: 0,
                    src2: av,
                    imm: fnv1a_56(idx.to_string().as_bytes()),
                },
                span,
            );
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: dst,
                    src2: av,
                    imm: 0,
                },
                span,
            );
        }
        fb.var_list_items.insert(
            dst,
            arg_vars
                .iter()
                .copied()
                .take(MAX_LIST_TRACKED_ITEMS)
                .collect(),
        );
        if all_const_vals {
            fb.const_value_maps.insert(dst);
        }
        if let Some(lits) = all_const
            && let Some(cs) = charset::charset_for_literal_allowlist(&lits)
        {
            fb.var_allowlist_charset.insert(dst, cs);
        }
        return dst;
    }
    if matches!(
        clean_ctor,
        "StringIO" | "BytesIO" | "StringWriter" | "ByteArrayOutputStream" | "CharArrayWriter"
    ) {
        let dst = if let Some(&a0) = arg_vars.first() {
            let d = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst: d,
                    src1: a0,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(d, a0);
            d
        } else {
            fb.emit_unknown_clean(span)
        };
        fb.buffer_vars.insert(dst);
        fb.var_resolved_type.insert(dst, clean_ctor.to_string());
        return dst;
    }
    let is_in_mem_buffer_type = |ty: &str| {
        let tl = ty.to_ascii_lowercase();
        tl.contains("stringwriter")
            || tl.contains("bytearrayoutputstream")
            || tl.contains("chararraywriter")
            || tl.contains("stringio")
            || tl.contains("bytesio")
    };
    if matches!(
        clean_ctor,
        "PrintWriter" | "BufferedWriter" | "OutputStreamWriter" | "StreamResult"
    ) && let Some(&a0) = arg_vars.first()
        && (fb.buffer_vars.contains(&a0)
            || fb.wrapped_buffer_target.contains_key(&a0)
            || fb
                .var_resolved_type
                .get(&a0)
                .is_some_and(|ty| is_in_mem_buffer_type(ty))
            || arg_texts.first().is_some_and(|t| {
                fb.lookup_var_type(Some(t.trim()))
                    .is_some_and(|ty| is_in_mem_buffer_type(&ty))
            }))
    {
        let backing = fb.wrapped_buffer_target.get(&a0).copied().unwrap_or(a0);
        let dst = fb.emit_unknown_clean(span);
        fb.buffer_vars.insert(dst);
        fb.wrapped_buffer_target.insert(dst, backing);
        let backing_ty = fb
            .var_resolved_type
            .get(&backing)
            .cloned()
            .or_else(|| {
                arg_texts
                    .first()
                    .and_then(|t| fb.lookup_var_type(Some(t.trim())))
            })
            .unwrap_or_else(|| "StringWriter".to_string());
        fb.var_resolved_type.insert(dst, backing_ty);
        return dst;
    }
    if matches!(
        method_lower.as_str(),
        "write" | "print" | "println" | "printf" | "format" | "append"
    ) && let Some(rv) = resolved_recv_var
        && (fb.wrapped_buffer_target.contains_key(&rv)
            || fb.buffer_vars.contains(&rv)
            || fb
                .var_resolved_type
                .get(&rv)
                .is_some_and(|t| is_in_mem_buffer_type(t))
            || recv_type_opt.as_deref().is_some_and(is_in_mem_buffer_type))
        && !arg_vars.is_empty()
    {
        let backing_opt = fb.wrapped_buffer_target.get(&rv).copied();
        // For `printf`/`format` (including `printf(Locale.US, fmt, args...)`), apply exact
        // format-specifier narrowing (`split_format_parts_with_coercion`) so `%d`/`%f` stays
        // numeric-narrowed (0 FP!) while `%s` carries full taint into both `pw` and `sw`!
        let coerced_fmt_var = if matches!(method_lower.as_str(), "printf" | "format") {
            let fmt_and_args = if let Some(Some(fs)) = arg_const_strs.first() {
                Some((fs.as_str(), &arg_vars[1..]))
            } else if let Some(Some(fs)) = arg_const_strs.get(1) {
                Some((fs.as_str(), &arg_vars[2..]))
            } else {
                None
            };
            fmt_and_args.map(|(fs, val_args)| {
                let (parts, _used) = split_format_parts_with_coercion(fb, fs, val_args, span);
                emit_interleaved_str_parts(fb, &parts, span)
            })
        } else {
            None
        };
        let to_merge: Vec<u16> = if let Some(fv) = coerced_fmt_var {
            vec![fv]
        } else {
            arg_vars.clone()
        };
        for av in to_merge {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: MERGE_STR_CONCAT,
                    dst: rv,
                    src1: rv,
                    src2: av,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(rv, rv, av);
            if let Some(backing) = backing_opt {
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: backing,
                        src1: backing,
                        src2: av,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(backing, backing, av);
            }
        }
        return rv;
    }

    // 1e. Relational URL / Path parser projections (`urlparse(bar)`, `url.Parse(bar)`, `new URL(bar)`,
    //     `URI.parse(bar)`, `URI.create(bar)`, PHP `parse_url($bar, ...)`, `u.Hostname()`, `p.resolve()`),
    //     plus multi-argument `new java.net.URI(scheme, authority, path, query, fragment)` /
    //     `new java.net.URL(protocol, host, port, file)` / JS `new URL(input, base)` constructors!
    let is_multi_arg_url_uri_ctor =
        matches!(callee_lower.as_str(), "java.net.uri" | "java.net.url")
            || (matches!(method_name.as_str(), "URL" | "URI") && recv_str.is_none());
    if (matches!(
        callee_lower.as_str(),
        "urllib.parse.urlparse"
            | "urllib.parse.urlsplit"
            | "urlparse"
            | "urlsplit"
            | "url.parse"
            | "url.parserequesturi"
            | "uri.parse"
            | "uri.create"
            | "java.net.uri.create"
            | "java.net.uri"
            | "java.net.url"
            | "url::parse"
            | "parse_url"
    ) || (matches!(method_name.as_str(), "URL" | "URI") && recv_str.is_none()))
        && let Some(&src_v) = arg_vars.first()
    {
        let dst = if is_multi_arg_url_uri_ctor && arg_vars.len() > 1 {
            // Merge all non-`null` constructor components so `new URI("file", null, path, null, null)`
            // and `new URL("http", host, port, file)` propagate taint from ANY component!
            let active: Vec<u16> = arg_vars
                .iter()
                .enumerate()
                .filter(|(i, _)| {
                    arg_texts
                        .get(*i)
                        .is_none_or(|t| !matches!(t.trim(), "null" | "None" | "nil" | "undefined"))
                })
                .map(|(_, &v)| v)
                .collect();
            let elems = if active.is_empty() {
                arg_vars.as_slice()
            } else {
                active.as_slice()
            };
            let mut acc = elems[0];
            for &next in &elems[1..] {
                let merged = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: merged,
                        src1: acc,
                        src2: next,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(merged, acc, next);
                acc = merged;
            }
            if elems.len() == 1 {
                let out = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst: out,
                        src1: acc,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(out, acc);
                acc = out;
            }
            let non_const: Vec<u16> = elems
                .iter()
                .copied()
                .filter(|v| !fb.var_const_str.contains_key(v) && !fb.var_const_int.contains_key(v))
                .collect();
            // SOUNDNESS: ONLY link `derived_from` onto `arg_vars[0]` for the exact 2-arg
            // WHATWG relative-URL resolver `new URL(rawUrl, "https://allowed.example")` where
            // `arg 0` IS the candidate URL whose host/origin is validated by `u.hostname`/`u.origin`.
            // NEVER back-propagate host checks onto non-host components of 3+-arg constructors
            // (`new URI("https", "allowed.example", rawPath, null, null)`) or Java `new URL(ctx, spec)`.
            if matches!(fb.language, "javascript" | "typescript")
                && arg_vars.len() == 2
                && non_const.len() == 1
                && non_const[0] == arg_vars[0]
            {
                fb.record_derived_from(acc, arg_vars[0]);
            }
            acc
        } else {
            let out = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst: out,
                    src1: src_v,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(out, src_v);
            fb.record_derived_from(out, src_v);
            out
        };
        fb.url_derived_vars.insert(dst);
        if callee_lower == "parse_url"
            && let Some(comp) = arg_texts.get(1)
        {
            let cu = comp.trim().to_ascii_uppercase();
            if cu.contains("PHP_URL_HOST") {
                fb.url_host_vars.insert(dst);
            } else if cu.contains("PHP_URL_SCHEME") {
                fb.url_scheme_vars.insert(dst);
            }
        }
        return dst;
    }
    if matches!(
        method_lower.as_str(),
        "hostname" | "host" | "scheme" | "gethost" | "getscheme" | "getprotocol" | "getauthority"
    ) && arg_vars.is_empty()
        && let Some(rv) = resolved_recv_var
    {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: rv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, rv);
        fb.record_derived_from(dst, rv);
        fb.url_derived_vars.insert(dst);
        if matches!(
            method_lower.as_str(),
            "hostname" | "host" | "gethost" | "getauthority"
        ) {
            fb.url_host_vars.insert(dst);
        } else {
            fb.url_scheme_vars.insert(dst);
        }
        return dst;
    }

    // 2. Out-param sources (`ShouldBindJSON(&x)`, `json.Unmarshal(b, &x)`, `Decode(&x)`,
    //    C++ `std::getline(std::cin, s)`, `std::cin.read(buf, n)`).
    //    Skip Go-style `Decoder.Decode(&out)` matching for Python `JSONDecoder(...).decode(data)`
    //    or when callbacks are attached.
    let skip_out_param = (method_lower == "decode"
        && (fb.language == "python"
            || resolved_recv_var.is_some_and(|rv| fb.var_attached_callbacks.contains_key(&rv))))
        || (is_c_or_cpp(fb.language)
            && matches!(
                method_lower.as_str(),
                "sprintf" | "snprintf" | "vsprintf" | "vsnprintf" | "_snprintf" | "asprintf"
            ));
    if !skip_out_param
        && let Some(out_kind) = catalog::classify_out_param_call_with_const_args(
            fb.language,
            &callee_lower,
            &method_lower,
            &arg_texts,
            &arg_const_strs,
        )
    {
        match out_kind {
            catalog::OutParamKind::DirectSource { target_arg, mask } => {
                let mask = c_augment_source_mask(fb.language, mask);
                if let Some(atxt) = arg_texts.get(target_arg)
                    && let Some(tname) = extract_out_param_var(atxt)
                {
                    let dst = fb.get_or_alloc_var(&tname);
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
                    if is_c_or_cpp(fb.language) && method_lower == "fgets" {
                        return dst;
                    }
                    if is_c_or_cpp(fb.language) && method_lower == "fread" {
                        let ret_sz = fb.emit_unknown_clean(span);
                        fb.c_unsigned_vars.insert(ret_sz);
                        return ret_sz;
                    }
                }
                return fb.emit_unknown_clean(span);
            }
            catalog::OutParamKind::PropagateFromArg { src_arg, dst_arg } => {
                if let (Some(&src_v), Some(atxt)) = (arg_vars.get(src_arg), arg_texts.get(dst_arg))
                    && let Some(tname) = extract_out_param_var(atxt)
                {
                    let dst = fb.get_or_alloc_var(&tname);
                    let saved_stack = fb.stack_array_vars.contains(&dst);
                    let saved_cap = fb.var_buf_cap.get(&dst).copied();
                    let saved_bcap = fb.var_buf_byte_cap.get(&dst).copied();
                    fb.emit(
                        MapleInst {
                            op: OP_COPY,
                            aux: 0,
                            dst,
                            src1: src_v,
                            src2: 0,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(dst, src_v);
                    if saved_stack {
                        fb.stack_array_vars.insert(dst);
                    }
                    if let Some(c) = saved_cap {
                        fb.var_buf_cap.insert(dst, c);
                    }
                    if let Some(bc) = saved_bcap {
                        fb.var_buf_byte_cap.insert(dst, bc);
                    }
                    if is_c_or_cpp(fb.language)
                        && matches!(method_lower.as_str(), "strcpy" | "strncpy" | "memcpy")
                    {
                        return dst;
                    }
                }
                return fb.emit_unknown_clean(span);
            }
            catalog::OutParamKind::PropagateFromReceiver { dst_arg } => {
                if let Some(atxt) = arg_texts.get(dst_arg)
                    && let Some(tname) = extract_out_param_var(atxt)
                {
                    let dst = fb.get_or_alloc_var(&tname);
                    if let Some(rv) = recv_expr_var {
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: rv,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, rv);
                    } else if let Some(r) = recv_str
                        && is_simple_ident(r.trim_start_matches('$'))
                    {
                        let rv = fb.get_or_alloc_var(r);
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: rv,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, rv);
                    } else {
                        fb.emit(
                            MapleInst {
                                op: OP_SOURCE,
                                aux: 0,
                                dst,
                                src1: 0,
                                src2: 0,
                                imm: maple_abi::BIT_HTTP_BODY | ALL_INJECTION_HAZ,
                            },
                            span,
                        );
                    }
                }
                return fb.emit_unknown_clean(span);
            }
        }
    }

    // 3. Source calls (`request.args.get(...)`, `req.getParameter(...)`, `os.getenv(...)`, etc.)
    //    - Static server config `getenv("LDAP_BIND_DN")` / `System.getProperty("user.dir")` short-circuit
    //      to clean BEFORE Step 8 so MNET never speculatively re-taints trusted server config!
    //    - Local `new Cookie(k, v)` tracked in `fb.cookie_vars` propagates its own constructor taint
    //      via Step 7 rather than being blindly marked as untrusted `BIT_HTTP_COOKIE`.
    let is_safe_sysprop = callee_lower == "system.getproperty"
        && arg_const_strs
            .first()
            .and_then(|o| o.as_deref())
            .is_some_and(catalog::is_safe_system_property);
    let is_safe_env_config = (callee_lower.contains("getenv")
        || callee_lower.contains("envor")
        || callee_lower.contains("lookupenv")
        || callee_lower.contains("env::var")
        || matches!(
            method_lower.as_str(),
            "getenv" | "envor" | "lookupenv" | "getenvironmentvariable"
        ))
        && arg_const_strs
            .first()
            .and_then(|o| o.as_deref())
            .is_some_and(catalog::is_safe_server_config_env_var);
    if is_safe_sysprop || is_safe_env_config {
        let dst = fb.emit_unknown_clean(span);
        if is_c_or_cpp(fb.language) && method_lower == "getenv" {
            // In C/C++, even config env vars (`HOME`, `USER`, `PATH`) have untrusted length/bounds:
            // seed `BIT_ENV_VAR | HAZ_MEM_OOB` (without injection hazards!) + `TS_MAYBE_NULL`.
            let oob_mask = maple_abi::BIT_ENV_VAR | HAZ_MEM_OOB;
            fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: oob_mask,
                },
                span,
            );
            fb.var_source_mask.insert(dst, oob_mask);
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
            fb.c_ptr_return_vars.insert(dst);
        }
        return dst;
    }
    let is_local_cookie_accessor = matches!(method_name.as_str(), "getValue" | "getName")
        && resolved_recv_var.is_some_and(|rv| fb.cookie_vars.contains(&rv));
    let is_defined_local_class_method = recv_type_opt
        .as_ref()
        .or_else(|| resolved_recv_var.and_then(|rv| fb.var_resolved_type.get(&rv)))
        .is_some_and(|cls| {
            fb.file_ctx
                .defined_class_methods
                .contains(&(cls.clone(), method_name.clone()))
        });
    if !is_local_cookie_accessor
        && !is_defined_local_class_method
        && let Some(source_mask) = catalog::classify_source_call_with_args(
            fb.language,
            &callee_raw,
            recv_str,
            recv_type_opt.as_deref(),
            &method_name,
            &arg_const_strs,
        )
    {
        let source_mask = c_augment_source_mask(fb.language, source_mask);
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: source_mask,
            },
            span,
        );
        fb.var_source_mask.insert(dst, source_mask);
        if is_c_or_cpp(fb.language) && method_lower == "getenv" {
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
            fb.c_ptr_return_vars.insert(dst);
        }
        return dst;
    }

    // 3b. Go error-returning validators (`err := validate.Var(data, ...)`, `validate.Struct(req)`,
    //     `govalidator.ValidateStruct(req)`): bind pending error-validator mapping on the returned
    //     `err` var so `if err != nil { return }` or `if err == nil` emits `GuardSpec` on `data`!
    if fb.language == "go" {
        let is_validator_recv = callee_lower.contains("validate")
            || callee_lower.contains("validator")
            || recv_type_opt
                .as_deref()
                .is_some_and(|t| t.to_ascii_lowercase().contains("validate"));
        let err_target_idx = if is_validator_recv
            && matches!(
                method_lower.as_str(),
                "var" | "varwithvalue" | "struct" | "structexcept" | "structpartial"
            ) {
            Some(0usize)
        } else if is_validator_recv && matches!(method_lower.as_str(), "varctx" | "structctx") {
            Some(1usize)
        } else if callee_lower.starts_with("govalidator.validate") {
            Some(0usize)
        } else {
            None
        };
        if let Some(tidx) = err_target_idx
            && let Some(&target_v) = arg_vars.get(tidx)
        {
            let dst = fb.emit_unknown_clean(span);
            fb.var_err_validator.insert(
                dst,
                (
                    target_v,
                    fb.root_parent_var(target_v),
                    ALL_INJECTION_HAZ,
                    None,
                ),
            );
            return dst;
        }
        // Go `strconv.Atoi(s)` / `strconv.ParseInt(s, 10, _)` / `strconv.ParseUint(s, 10, _)` /
        // `strconv.ParseFloat(s, _)`: bind strict numeric parse proof on returned `err` var so
        // `if _, err := strconv.Atoi(data); err == nil { use(data) }` narrows `data`!
        let go_parse_cs: Option<MapleCharSet128> = match callee_lower.as_str() {
            "strconv.atoi" if arg_vars.len() == 1 => {
                Some(MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-")))
            }
            "strconv.parseint"
                if arg_vars.len() == 3 && arg_texts.get(1).is_some_and(|b| b.trim() == "10") =>
            {
                Some(MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-")))
            }
            "strconv.parseuint"
                if arg_vars.len() == 3 && arg_texts.get(1).is_some_and(|b| b.trim() == "10") =>
            {
                Some(MapleCharSet128::digits())
            }
            "strconv.parsefloat" if arg_vars.len() == 2 => Some(
                MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.eEiInNfFaAtTyY")),
            ),
            _ => None,
        };
        if let Some(cs) = go_parse_cs
            && let Some(&target_v) = arg_vars.first()
        {
            let dst = fb.emit_unknown_clean(span);
            fb.var_err_validator.insert(
                dst,
                (
                    target_v,
                    fb.root_parent_var(target_v),
                    charset::hazards_cleared_by_charset(cs),
                    Some(cs),
                ),
            );
            return dst;
        }
    }

    // 3c. Rust iterator character-predicate `.filter(|c| c.is_alphanumeric())` / `.is_ascii_digit()`
    //     narrowing on string char streams (`.chars().filter(...).collect()`)!
    if fb.language == "rust"
        && method_lower == "filter"
        && let Some(rv) = resolved_recv_var
        && let Some(pred_txt) = arg_texts.first()
    {
        let pl = pred_txt.to_ascii_lowercase();
        let has_alnum = pl.contains("is_alphanumeric") || pl.contains("is_ascii_alphanumeric");
        let has_alpha = pl.contains("is_alphabetic") || pl.contains("is_ascii_alphabetic");
        let has_digit = pl.contains("is_ascii_digit") || pl.contains("is_numeric");
        let mut cs_opt = if has_alnum || (has_alpha && has_digit) {
            Some(MapleCharSet128::alnum())
        } else if has_digit {
            Some(MapleCharSet128::digits())
        } else if has_alpha {
            Some(MapleCharSet128::alpha())
        } else {
            None
        };
        if let Some(mut cs) = cs_opt {
            // Also preserve any explicitly OR'd safe punctuation characters like `'-'` / `'_'` / `'.'`
            for ch in *b"-_." {
                let pat = format!("'{}'", ch as char);
                if pl.contains(&pat) {
                    cs = cs.union(MapleCharSet128::from_bytes(&[ch]));
                }
            }
            cs_opt = Some(cs);
        }
        if let Some(cs) = cs_opt {
            let mask_idx = fb.intern_charset_mask(cs);
            let narrowed = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_INTERSECT,
                    aux: 0,
                    dst: narrowed,
                    src1: rv,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
            fb.emit_copy_metadata(narrowed, rv);
            let clear_mask = charset::hazards_cleared_by_charset(cs);
            if clear_mask != 0 {
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst,
                        src1: narrowed,
                        src2: 0,
                        imm: clear_mask,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, narrowed);
                let prev = fb.var_sanitize_mask.get(&rv).copied().unwrap_or(0);
                fb.var_sanitize_mask.insert(dst, prev | clear_mask);
                return dst;
            }
            return narrowed;
        }
    }

    // 3d. Rust First-Principles Compiler, Stdlib & Combinator Theorems:
    if fb.language == "rust" {
        // (i) `matches!(expr, pat)` macro ALWAYS evaluates to a Rust `bool` (clean scalar).
        if matches!(
            callee_lower.as_str(),
            "matches!" | "std::matches!" | "core::matches!"
        ) {
            return fb.emit_unknown_clean(span);
        }

        // (ii) `write!(&mut dst, fmt, args...)` / `writeln!(&mut dst, fmt, args...)`:
        //      per Rust `core::write!` / `std::fmt::Write` / `std::io::Write`, formats `args[1..]`
        //      and mutates arg 0 (`dst`). If `dst` is a tracked shell-interpreter stdin handle,
        //      emit a CMDi sink (`rule_id = 2`); otherwise merge formatted args into `dst`.
        if matches!(
            callee_lower.as_str(),
            "write!"
                | "writeln!"
                | "std::write!"
                | "std::writeln!"
                | "core::write!"
                | "core::writeln!"
        ) && arg_vars.len() >= 2
        {
            let mut merged_payload = arg_vars[1];
            for &av in &arg_vars[2..] {
                let tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: tmp,
                        src1: merged_payload,
                        src2: av,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(tmp, merged_payload, av);
                merged_payload = tmp;
            }
            let target_var = macro_arg_slices
                .first()
                .and_then(|sl| {
                    sl.iter()
                        .rev()
                        .map(|n| node_text(*n).trim())
                        .find(|t| !t.is_empty() && !matches!(*t, "&" | "mut" | "ref" | "*"))
                        .filter(|t| is_simple_ident(t))
                        .map(|t| fb.get_or_alloc_var(t))
                })
                .or_else(|| {
                    arg_texts
                        .first()
                        .and_then(|t| extract_out_param_var(t))
                        .map(|n| fb.get_or_alloc_var(&n))
                })
                .unwrap_or(arg_vars[0]);
            if fb.rust_shell_stdin_vars.contains(&target_var)
                || fb.rust_shell_stdin_vars.contains(&arg_vars[0])
            {
                fb.emit(
                    MapleInst {
                        op: OP_SINK,
                        aux: 0,
                        dst: 2,
                        src1: merged_payload,
                        src2: 0,
                        imm: HAZ_CMDI,
                    },
                    span,
                );
            } else {
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: target_var,
                        src1: target_var,
                        src2: merged_payload,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(target_var, target_var, merged_payload);
            }
            return target_var;
        }

        // (iii) Numeric / boolean `.parse::<T>()` stdlib contract:
        //       `str::parse::<i8|i16|i32|i64|i128|isize|u8|u16|u32|u64|u128|usize|f32|f64|bool>()`
        //       yields `Result<NumericOrBool, ParseErr>`. Clear `ALL_INJECTION_HAZ` + narrow charset
        //       on the parsed value ONLY — downstream `.unwrap_or(fallback)` / `.unwrap_or_else(|_| orig)`
        //       soundly merges `rv ⊔ fallback` so tainted fallbacks STILL FIRE!
        if method_lower == "parse"
            && arg_vars.is_empty()
            && let Some(rv) = resolved_recv_var
            && let Some(ref tf) = turbofish_type
        {
            let tf_clean: String = tf.chars().filter(|c| !c.is_ascii_whitespace()).collect();
            let numeric_cs = match tf_clean.as_str() {
                "i8" | "i16" | "i32" | "i64" | "i128" | "isize" => {
                    Some(MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"-+")))
                }
                "u8" | "u16" | "u32" | "u64" | "u128" | "usize" => Some(MapleCharSet128::digits()),
                "f32" | "f64" => {
                    Some(MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"-+.eE")))
                }
                "bool" => Some(MapleCharSet128::alpha()),
                _ => None,
            };
            if let Some(cs) = numeric_cs {
                let san = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: san,
                        src1: rv,
                        src2: 0,
                        imm: ALL_INJECTION_HAZ,
                    },
                    span,
                );
                if let Some(&p) = fb.var_param_origin.get(&rv) {
                    fb.var_param_origin.insert(san, p);
                }
                let prev = fb.var_sanitize_mask.get(&rv).copied().unwrap_or(0);
                fb.var_sanitize_mask.insert(san, prev | ALL_INJECTION_HAZ);
                let mask_idx = fb.intern_charset_mask(cs);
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
                return narrowed;
            }
        }

        // (iv) `std::path::Path::file_name(&self) -> Option<&OsStr>`:
        //      per Rust stdlib, returns the final normal component (never `..`, `.`, `/`, or `\`).
        //      Clears `HAZ_PATH` ONLY — NEVER clears SQLi, XSS, CMDi, LDAPi, XPathi, or SSRF!
        //      SOUNDNESS (Law 3): NEVER match receiver variable-name substrings (e.g. `upload_path`,
        //      which can be an `axum::extract::multipart::Field` whose `.file_name()` is the
        //      untrusted HTTP `filename="../../etc/passwd"` header!). Require `rv` to be proven in
        //      `fb.path_vars` OR have an exact Rust stdlib `Path` / `PathBuf` type!
        if method_lower == "file_name"
            && arg_vars.is_empty()
            && let Some(rv) = resolved_recv_var
            && (fb.path_vars.contains(&rv)
                || recv_type_opt
                    .as_deref()
                    .is_some_and(is_exact_rust_path_type)
                || fb
                    .var_resolved_type
                    .get(&rv)
                    .is_some_and(|t| is_exact_rust_path_type(t)))
        {
            let san = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_SANITIZE,
                    aux: 0,
                    dst: san,
                    src1: rv,
                    src2: 0,
                    imm: HAZ_PATH,
                },
                span,
            );
            fb.emit_copy_metadata(san, rv);
            let prev = fb.var_sanitize_mask.get(&rv).copied().unwrap_or(0);
            fb.var_sanitize_mask.insert(san, prev | HAZ_PATH);
            return san;
        }

        // (v) `std::path::Path::new(p)` / `PathBuf::from(p)` + `tokio::fs::canonicalize` / `std::fs::canonicalize`:
        //     preserve exact `path_vars`, `var_const_str`, `trusted_non_root_dir_vars`, `derived_from`,
        //     and `canonicalized_path_vars` so Rust's component-wise `candidate.starts_with(base)` works!
        if matches!(
            callee_lower.as_str(),
            "path::new" | "std::path::path::new" | "pathbuf::from" | "std::path::pathbuf::from"
        ) && let Some(&a0) = arg_vars.first()
        {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: a0,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, a0);
            fb.path_vars.insert(dst);
            fb.var_resolved_type.insert(dst, "Path".to_string());
            fb.record_derived_from(dst, a0);
            if fb.var_source_mask.get(&a0).copied().unwrap_or(0) == 0
                && !fb.var_param_origin.contains_key(&a0)
                && let Some(cs) = arg_const_strs.first().and_then(|o| o.as_deref())
                && is_non_root_path_bytes(&charset::unescape_literal_bytes(cs))
            {
                fb.var_const_str.insert(dst, cs.to_string());
                fb.trusted_non_root_dir_vars.insert(dst);
            }
            return dst;
        }
        let rust_canon_input = if matches!(
            callee_lower.as_str(),
            "tokio::fs::canonicalize" | "std::fs::canonicalize" | "fs::canonicalize"
        ) {
            arg_vars.first().copied()
        } else if fb.language == "rust" && method_lower == "canonicalize" && arg_vars.is_empty() {
            resolved_recv_var
        } else {
            None
        };
        if let Some(a0) = rust_canon_input {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: a0,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, a0);
            fb.canonicalized_path_vars.insert(dst);
            fb.path_vars.insert(dst);
            fb.var_resolved_type.insert(dst, "PathBuf".to_string());
            fb.record_derived_from(dst, a0);
            let a0_src = fb.var_source_mask.get(&a0).copied().unwrap_or(0);
            if a0_src == 0 {
                if !fb.var_param_origin.contains_key(&a0) {
                    if let Some(cs) = fb.var_const_str.get(&a0).cloned()
                        && is_non_root_path_bytes(&charset::unescape_literal_bytes(&cs))
                    {
                        fb.var_const_str.insert(dst, cs);
                        fb.trusted_non_root_dir_vars.insert(dst);
                    } else if fb.trusted_non_root_dir_vars.contains(&a0) {
                        fb.trusted_non_root_dir_vars.insert(dst);
                    }
                } else if !fb.var_const_str.contains_key(&a0) {
                    // Relational Path Confinement (Law 12): canonicalizing an untainted single
                    // parameter (`let root = fs::canonicalize(base)?;`) produces a canonicalized
                    // directory base whose taint is re-merged onto confined targets at sinks!
                    fb.typed_dir_param_vars.insert(dst);
                }
            }
            return dst;
        }

        // (vi) `url::Url::parse(&data)` / `reqwest::Url::parse(&data)` + `.host_str()`:
        //      track `url_derived_vars` / `url_host_vars` and `derived_from` so anchored host regex
        //      guards on `parsed.host_str()` clear `HAZ_SSRF | HAZ_REDIRECT` cleanly!
        if matches!(
            callee_lower.as_str(),
            "url::parse" | "url::url::parse" | "reqwest::url::parse"
        ) && let Some(&a0) = arg_vars.first()
        {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: a0,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, a0);
            fb.url_derived_vars.insert(dst);
            fb.record_derived_from(dst, a0);
            return dst;
        }
        if method_lower == "host_str"
            && arg_vars.is_empty()
            && let Some(rv) = resolved_recv_var
        {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: rv,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, rv);
            fb.url_host_vars.insert(dst);
            fb.record_derived_from(dst, rv);
            return dst;
        }

        // (viii) Rust `Option`/`Result`/Iterator combinators & fallback soundness:
        //        - `unwrap_or(fallback)` / `or(fallback)` -> `OP_MERGE(rv, fallback)`!
        //        - `unwrap_or_else(cb)` / `or_else(cb)` -> invoke `cb` -> `OP_MERGE(rv, cb_ret)`!
        //        - `and_then(cb)` / `map(cb)` / `flat_map(cb)` / `filter_map(cb)` -> invoke `cb(rv)`!
        //        - `std::thread::spawn(cb)` -> invoke `cb()` and return its result on `JoinHandle`!
        if matches!(method_lower.as_str(), "unwrap_or" | "or")
            && let (Some(rv), Some(&fb_v)) = (resolved_recv_var, arg_vars.first())
        {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: rv,
                    src2: fb_v,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, rv, fb_v);
            if fb.url_derived_vars.contains(&rv) {
                fb.url_derived_vars.insert(dst);
            }
            if fb.url_host_vars.contains(&rv) {
                fb.url_host_vars.insert(dst);
            }
            if fb.path_vars.contains(&rv) {
                fb.path_vars.insert(dst);
            }
            if fb.canonicalized_path_vars.contains(&rv) {
                fb.canonicalized_path_vars.insert(dst);
            }
            fb.record_derived_from(dst, rv);
            return dst;
        }
        if matches!(method_lower.as_str(), "unwrap_or_else" | "or_else")
            && let (Some(rv), Some(&a0)) = (resolved_recv_var, arg_vars.first())
        {
            let cb_ret = if let Some(lname) = fb.tmp_lambda_fn.get(&a0).cloned().or_else(|| {
                arg_texts.first().and_then(|t| {
                    fb.var_lambda_fn
                        .get(&normalize_var_name(fb.language, t.trim()))
                        .cloned()
                })
            }) {
                emit_direct_callback_call(fb, &lname, &[rv], span)
            } else {
                a0
            };
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: rv,
                    src2: cb_ret,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, rv, cb_ret);
            if fb.url_derived_vars.contains(&rv) {
                fb.url_derived_vars.insert(dst);
            }
            if fb.url_host_vars.contains(&rv) {
                fb.url_host_vars.insert(dst);
            }
            if fb.path_vars.contains(&rv) {
                fb.path_vars.insert(dst);
            }
            fb.record_derived_from(dst, rv);
            return dst;
        }
        if matches!(
            method_lower.as_str(),
            "and_then" | "map" | "flat_map" | "filter_map"
        ) && let (Some(rv), Some(&a0)) = (resolved_recv_var, arg_vars.first())
        {
            let cb_opt = fb.tmp_lambda_fn.get(&a0).cloned().or_else(|| {
                arg_texts.first().and_then(|t| {
                    let tn = normalize_var_name(fb.language, t.trim());
                    fb.var_lambda_fn.get(&tn).cloned()
                })
            });
            if let Some(lname) = cb_opt {
                return emit_direct_callback_call(fb, &lname, &[rv], span);
            }
        }
        if matches!(
            callee_lower.as_str(),
            "std::thread::spawn" | "thread::spawn" | "tokio::spawn" | "tokio::task::spawn"
        ) && let Some(&a0) = arg_vars.first()
            && let Some(lname) = fb.tmp_lambda_fn.get(&a0).cloned().or_else(|| {
                arg_texts.first().and_then(|t| {
                    fb.var_lambda_fn
                        .get(&normalize_var_name(fb.language, t.trim()))
                        .cloned()
                })
            })
        {
            return emit_direct_callback_call(fb, &lname, &[], span);
        }

        // (ix) Rust Process-Stdin Shell Execution Theorem:
        //      `Command::new("bash"|"sh"|"zsh"|"dash"|"ksh"|"cmd"|"powershell").arg("-s")...spawn()`
        //      -> `child.stdin.take()` -> `stdin.write_all(tainted)` fires CMDi (`rule_id = 2`),
        //      while non-shell `Command::new("echo").arg(tainted)` stays 100% SAFE!
        if (callee_lower == "command::new" || callee_lower.ends_with("::command::new"))
            && arg_const_strs
                .first()
                .and_then(|o| o.as_deref())
                .is_some_and(is_rust_shell_binary)
        {
            let dst = fb.emit_unknown_clean(span);
            fb.rust_shell_child_vars.insert(dst);
            fb.var_resolved_type.insert(dst, "Command".to_string());
            return dst;
        }
        if matches!(
            method_lower.as_str(),
            "arg" | "args" | "stdin" | "stdout" | "stderr" | "env" | "current_dir" | "spawn"
        ) && let Some(rv) = resolved_recv_var
            && fb.rust_shell_child_vars.contains(&rv)
        {
            // Keep shell-child provenance through chained builder calls and `.spawn()`,
            // while still letting `.arg(tainted)` hit Step 5 CMDi sink check below!
            if matches!(
                method_lower.as_str(),
                "stdin" | "stdout" | "stderr" | "env" | "current_dir" | "spawn"
            ) || (method_lower == "arg"
                && arg_const_strs.first().and_then(|o| o.as_deref()).is_some())
            {
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst,
                        src1: rv,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, rv);
                fb.rust_shell_child_vars.insert(dst);
                return dst;
            }
        }
        let is_shell_stdin_take = method_lower == "take"
            && arg_vars.is_empty()
            && (resolved_recv_var.is_some_and(|rv| fb.rust_shell_stdin_vars.contains(&rv))
                || recv_str
                    .and_then(decompose_field_lhs)
                    .is_some_and(|(obj_name, field_name)| {
                        field_name == "stdin"
                            && fb
                                .var_ids
                                .get(&normalize_var_name(fb.language, &obj_name))
                                .is_some_and(|v| fb.rust_shell_child_vars.contains(v))
                    }));
        if is_shell_stdin_take {
            let dst = fb.emit_unknown_clean(span);
            fb.rust_shell_stdin_vars.insert(dst);
            return dst;
        }
        if matches!(method_lower.as_str(), "write_all" | "write")
            && let Some(rv) = resolved_recv_var
            && fb.rust_shell_stdin_vars.contains(&rv)
            && let Some(&payload) = arg_vars.first()
        {
            fb.emit(
                MapleInst {
                    op: OP_SINK,
                    aux: 0,
                    dst: 2,
                    src1: payload,
                    src2: 0,
                    imm: HAZ_CMDI,
                },
                span,
            );
            return fb.emit_unknown_clean(span);
        }

        // (x) Rust HTTP HTML Response tracking (`HttpResponse::Ok().content_type("text/html...")` +
        //     `.body(x)` / `.streaming(x)`) AND Axum tuple responses (`([("content-type", "text/html")], body).into_response()`,
        //     `(StatusCode::FOUND, [(header::LOCATION, target)]).into_response()`)!
        if method_lower == "content_type"
            && let Some(rv) = resolved_recv_var
            && arg_const_strs
                .first()
                .and_then(|o| o.as_deref())
                .is_some_and(|ct| ct.to_ascii_lowercase().contains("text/html"))
        {
            fb.rust_html_response_vars.insert(rv);
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: rv,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, rv);
            fb.rust_html_response_vars.insert(dst);
            return dst;
        }
        if matches!(method_lower.as_str(), "body" | "streaming")
            && let Some(rv) = resolved_recv_var
            && (fb.rust_html_response_vars.contains(&rv)
                || recv_str.is_some_and(|r| r.to_ascii_lowercase().contains("text/html")))
            && let Some(&payload) = arg_vars.first()
        {
            fb.emit(
                MapleInst {
                    op: OP_SINK,
                    aux: 0,
                    dst: 3,
                    src1: payload,
                    src2: 0,
                    imm: HAZ_XSS,
                },
                span,
            );
            return fb.emit_unknown_clean(span);
        }
        if method_lower == "into_response"
            && arg_vars.is_empty()
            && let Some(rn) = receiver_node
        {
            let rtxt_low = node_text(rn).to_ascii_lowercase();
            if rtxt_low.contains("content-type") && rtxt_low.contains("text/html") {
                if let Some(rv) = recv_expr_var {
                    let body_v = fb
                        .var_list_items
                        .get(&rv)
                        .and_then(|items| items.last().copied())
                        .unwrap_or(rv);
                    fb.emit(
                        MapleInst {
                            op: OP_SINK,
                            aux: 0,
                            dst: 3,
                            src1: body_v,
                            src2: 0,
                            imm: HAZ_XSS,
                        },
                        span,
                    );
                }
            } else if (rtxt_low.contains("header::location") || rtxt_low.contains("\"location\""))
                && let Some(rv) = recv_expr_var
            {
                fb.emit(
                    MapleInst {
                        op: OP_SINK,
                        aux: 0,
                        dst: 11,
                        src1: rv,
                        src2: 0,
                        imm: HAZ_REDIRECT,
                    },
                    span,
                );
            }
        }

        // (xii) Rust `rusqlite::Connection::query_row(sql, params, mapper)` Dual Contract:
        //       - If arg 0 (`sql`) is non-constant, emit SQLi sink (`rule_id = 1`, `HAZ_SQLI`) on arg 0.
        //       - Return a DB-sourced value (`BIT_DB_DATA | ALL_INJECTION_HAZ`) for 2nd-order taint!
        if method_lower == "query_row" && !arg_vars.is_empty() {
            if arg_const_strs.first().and_then(|o| o.as_ref()).is_none() {
                fb.emit(
                    MapleInst {
                        op: OP_SINK,
                        aux: 0,
                        dst: 1,
                        src1: arg_vars[0],
                        src2: 0,
                        imm: HAZ_SQLI,
                    },
                    span,
                );
            }
            let mask = maple_abi::BIT_DB_DATA | ALL_INJECTION_HAZ;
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

        // (xiii) Rust `#[derive(validator::Validate)]` `.validate()` preserves struct field bindings
        //        so `.validate().is_err()` / `.validate().is_ok()` guards narrow proven fields!
        if method_lower == "validate"
            && arg_vars.is_empty()
            && let Some(rv) = resolved_recv_var
            && let Some(sb) = fb.rust_struct_lit_bindings.get(&rv).cloned()
        {
            let dst = fb.emit_unknown_clean(span);
            fb.rust_struct_lit_bindings.insert(dst, sb);
            return dst;
        }

        // (xi) Rust `tokio::fs::read_to_string` / `std::fs::read_to_string` / `read` Dual Contract:
        //      - When arg 0 is a clean static constant path (e.g. `"/tmp/data"`), emit `BIT_FILE_READ` source!
        //      - When arg 0 is dynamic/tainted, fall through to Step 5 Path Traversal sink!
        if matches!(
            callee_lower.as_str(),
            "tokio::fs::read_to_string"
                | "tokio::fs::read"
                | "std::fs::read_to_string"
                | "std::fs::read"
                | "fs::read_to_string"
                | "fs::read"
        ) && let Some(&a0) = arg_vars.first()
            && arg_const_strs.first().and_then(|o| o.as_ref()).is_some()
            && fb.var_source_mask.get(&a0).copied().unwrap_or(0) == 0
            && !fb.var_param_origin.contains_key(&a0)
        {
            let mask = maple_abi::BIT_FILE_INPUT | ALL_INJECTION_HAZ;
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
    }

    // 4. Bitmask Sanitizers & Plane-1 Charset Narrowing (`html.escape`, `html.EscapeString`, `int`, etc.)
    if let Some(clear_mask) =
        catalog::classify_sanitizer(fb.language, &callee_raw, &method_name, &arg_texts)
    {
        // PHP procedural 2-arg DB escapers (`mysqli_real_escape_string($conn, $str)`,
        // `pg_escape_string($conn, $str)`, `pg_escape_literal($conn, $str)`) pass the DB handle
        // as arg 0 and the untrusted string payload as arg 1!
        let php_second_arg_escaper = matches!(fb.language, "php" | "php_only")
            && receiver_opt.is_none()
            && arg_vars.len() >= 2
            && matches!(
                method_lower.as_str(),
                "mysqli_real_escape_string"
                    | "pg_escape_string"
                    | "pg_escape_literal"
                    | "pg_escape_identifier"
            );
        let input_var = if php_second_arg_escaper {
            arg_vars[1]
        } else if let Some(&first_arg) = arg_vars.first() {
            first_arg
        } else if let Some(rv) = recv_expr_var {
            rv
        } else if let Some(recv) = recv_str {
            fb.get_or_alloc_var(recv)
        } else {
            fb.emit_unknown_clean(span)
        };
        let san_var = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst: san_var,
                src1: input_var,
                src2: 0,
                imm: clear_mask,
            },
            span,
        );
        if let Some(&p) = fb.var_param_origin.get(&input_var) {
            fb.var_param_origin.insert(san_var, p);
        }
        let prev = fb.var_sanitize_mask.get(&input_var).copied().unwrap_or(0);
        fb.var_sanitize_mask.insert(san_var, prev | clear_mask);
        let pre_encode = fb
            .encoded_vars
            .get(&input_var)
            .copied()
            .unwrap_or(input_var);
        if clear_mask != ALL_INJECTION_HAZ {
            fb.encoded_vars.insert(san_var, pre_encode);
        }
        // Preserve constant path, trusted OS sandbox dir, typed dir param, and accurate resolved
        // type through stdlib path canonicalization sanitizers (`getCanonicalPath`, `toRealPath`,
        // `realpath`, `canonicalize`, `filepath.Clean`) when untainted!
        if matches!(
            method_lower.as_str(),
            "getcanonicalpath" | "torealpath" | "canonicalize" | "realpath" | "clean"
        ) {
            fb.canonicalized_path_vars.insert(san_var);
            fb.path_vars.insert(san_var);
            let input_src_mask = fb.var_source_mask.get(&input_var).copied().unwrap_or(0);
            if input_src_mask == 0 {
                if !fb.var_param_origin.contains_key(&input_var) {
                    if let Some(cs) = fb.var_const_str.get(&input_var).cloned() {
                        fb.var_const_str.insert(san_var, cs);
                    }
                    if fb.trusted_non_root_dir_vars.contains(&input_var) {
                        fb.trusted_non_root_dir_vars.insert(san_var);
                    }
                }
                if fb.typed_dir_param_vars.contains(&input_var) {
                    fb.typed_dir_param_vars.insert(san_var);
                }
            }
            if method_lower == "getcanonicalpath" {
                fb.var_resolved_type.insert(san_var, "String".to_string());
            } else if method_lower == "torealpath" {
                fb.var_resolved_type.insert(san_var, "Path".to_string());
            } else if let Some(ty) = fb.var_resolved_type.get(&input_var).cloned() {
                fb.var_resolved_type.insert(san_var, ty);
            }
        }

        let builtin_cs = if matches!(fb.language, "php" | "php_only")
            && matches!(method_lower.as_str(), "htmlspecialchars" | "htmlentities")
        {
            Some(charset::charset_for_php_html_escape(&arg_texts))
        } else {
            charset::charset_for_builtin_sanitizer(&callee_lower)
        };
        if let Some(cs) = builtin_cs {
            let mask_idx = fb.intern_charset_mask(cs);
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
            fb.var_sanitize_mask.insert(dst, prev | clear_mask);
            if clear_mask != ALL_INJECTION_HAZ {
                fb.encoded_vars.insert(dst, pre_encode);
            }
            return dst;
        }
        return san_var;
    }

    // 4-sandbox. Exact stdlib/OS non-root app-sandbox directory APIs (ONLY when untainted!):
    //   - Android `getFilesDir()`, `getCacheDir()`, `getExternalFilesDir(...)`, `getNoBackupFilesDir()`
    //   - .NET `Environment.GetFolderPath(...)`
    //   - Go `os.UserHomeDir()`, `os.UserConfigDir()`, `os.UserCacheDir()`
    if let Some(dir_ty) = classify_trusted_os_sandbox_dir_call(
        fb,
        &callee_lower,
        &method_lower,
        resolved_recv_var,
        &arg_vars,
        &arg_texts,
    ) {
        let dst = fb.emit_unknown_clean(span);
        fb.trusted_non_root_dir_vars.insert(dst);
        fb.path_vars.insert(dst);
        if let Some(ty) = dir_ty {
            fb.var_resolved_type.insert(dst, ty.to_string());
        }
        return dst;
    }

    // 4-crypto. Authenticated decryption trust boundary (`encrypter->decrypt(x)`, `Fernet.decrypt(x)`,
    //           `aead.decrypt(x)`): secret-key authenticated decryption establishes a cryptographic
    //           integrity boundary against untrusted deserialization (`HAZ_DESER`).
    if matches!(
        method_lower.as_str(),
        "decrypt" | "decryptstring" | "decrypt_string"
    ) && let Some(&input_var) = arg_vars.first()
        && let Some(r) = recv_str.or(recv_type_opt.as_deref())
        && {
            let rl = r.to_ascii_lowercase();
            rl.contains("encrypt")
                || rl.contains("fernet")
                || rl.contains("aead")
                || rl.contains("secretbox")
                || rl.contains("crypt")
                || rl.contains("cipher")
        }
    {
        let san_var = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst: san_var,
                src1: input_var,
                src2: 0,
                imm: maple_abi::HAZ_DESER,
            },
            span,
        );
        if let Some(&p) = fb.var_param_origin.get(&input_var) {
            fb.var_param_origin.insert(san_var, p);
        }
        let prev = fb.var_sanitize_mask.get(&input_var).copied().unwrap_or(0);
        fb.var_sanitize_mask
            .insert(san_var, prev | maple_abi::HAZ_DESER);
        return san_var;
    }

    // 4-ho. Higher-order sanitizer mapping (`map(conditional_escape, args)`, `items.map(escapeHtml)`)
    if let Some(mapped_san) = try_lower_higher_order_map_sanitizer(
        fb,
        &callee_lower,
        &method_lower,
        receiver_opt.is_some(),
        resolved_recv_var,
        recv_str,
        &arg_vars,
        &arg_texts,
        span,
    ) {
        return mapped_san;
    }

    // 4b. Substring-removal & Regex-strip sanitizers (`x.replace("'", "")`, `re.sub(r"[^a-z0-9]", "", x)`)
    //     Plus compile-time `dirname(__FILE__)` directory anchor folding (`/__DIR__`).
    if matches!(fb.language, "php" | "php_only")
        && method_lower == "dirname"
        && arg_const_strs
            .first()
            .and_then(|o| o.as_deref())
            .is_some_and(|s| s.starts_with('/'))
    {
        return fb.emit_const_str("/__DIR__", span);
    }
    if let Some(cs_var) = try_lower_charset_strip_call(
        fb,
        &callee_lower,
        &method_lower,
        resolved_recv_var,
        &arg_vars,
        &arg_texts,
        &arg_const_strs,
        span,
    ) {
        return cs_var;
    }

    // 4b-param. Parameterized SQL bind calls (`cmd.Parameters.AddWithValue`, `cmd.Parameters.Add`,
    //           `stmt.setString`, `stmt.setInt`, `stmt.bindParam`, `stmt.bindValue`, `stmt.bind_param`):
    //           NEVER taint the command/statement receiver and never trigger container/MNET heuristics!
    let is_param_bind_call = matches!(
        method_lower.as_str(),
        "addwithvalue"
            | "bindparam"
            | "bindvalue"
            | "bind_param"
            | "bind_value"
            | "bind_result"
            | "setstring"
            | "setint"
            | "setlong"
            | "setdouble"
            | "setfloat"
            | "setboolean"
            | "setbigdecimal"
            | "setdate"
            | "settimestamp"
            | "setbytes"
            | "setobject"
            | "setnstring"
            | "setparameter"
    ) || (matches!(method_lower.as_str(), "add" | "addrange")
        && recv_str.is_some_and(|r| r.to_ascii_lowercase().contains("parameters")));
    if is_param_bind_call {
        return fb.emit_unknown_clean(span);
    }

    // 4b-prepare. Parameterized SQL format builders (`$wpdb->prepare("SELECT ... %s", $val)`):
    //             when `arg 0` contains SQL format placeholders (`%s`/`%d`/`%f`/`?`) and `arg 1+`
    //             are bind values, `prepare()` escapes every bind arg — propagate ONLY `arg 0`
    //             so tainted format templates still fire SQLi while clean templates with tainted
    //             bind values are proven SQL-safe!
    if matches!(fb.language, "php" | "php_only")
        && method_lower == "prepare"
        && arg_vars.len() >= 2
        && recv_str.is_some_and(|r| r.to_ascii_lowercase().contains("db"))
        && let Some(a0_txt) = arg_texts.first()
        && (a0_txt.contains("%s")
            || a0_txt.contains("%d")
            || a0_txt.contains("%f")
            || a0_txt.contains('?'))
    {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: arg_vars[0],
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, arg_vars[0]);
        return dst;
    }

    // 4b-redos. ReDoS check (`rule_id = 37`, `CWE-1333`): matching a nested-quantifier regex against tainted input
    if matches!(
        method_lower.as_str(),
        "test" | "exec" | "match" | "search" | "fullmatch" | "matches" | "is_match" | "find"
    ) {
        let mut redos_target: Option<u16> = None;
        if let Some(rv) = resolved_recv_var
            && fb.redos_regex_vars.contains(&rv)
            && let Some(&a0) = arg_vars.first()
        {
            redos_target = Some(a0);
        } else if matches!(
            callee_lower.as_str(),
            "re.match" | "re.search" | "re.fullmatch" | "pattern.matches"
        ) && arg_vars.len() >= 2
            && let Some(pat) = arg_texts
                .first()
                .and_then(|t| {
                    let tr = t.trim();
                    is_quoted_string_literal_text(tr)
                        .then(|| unquote_regex_literal_for_lang(fb.language, tr))
                })
                .or_else(|| arg_const_strs.first().and_then(|o| o.clone()))
            && is_redos_pattern(&pat)
        {
            redos_target = Some(arg_vars[1]);
        } else if method_lower == "test"
            && recv_str.is_some_and(|r| r.trim().starts_with('/') && is_redos_pattern(r.trim()))
            && let Some(&a0) = arg_vars.first()
        {
            redos_target = Some(a0);
        }
        if let Some(tv) = redos_target {
            emit_sink_inst(fb, 37, ALL_INJECTION_HAZ, None, tv, span);
        }
    }

    // 4c. Pointer / Buffer Out-Param Formatters & Writers (`snprintf`, `sprintf`, `fmt.Fprintf(&buf, ...)`,
    //     `io.WriteString(&buf, s)`, `buf.WriteString(s)`, `strcpy`/`strcat`):
    //     propagate taint AND reconstructed SQL/Bash/HTML template string directly into `buf`!
    if let Some(buf_ret) = try_lower_buffer_out_param_call(
        fb,
        &callee_lower,
        &method_lower,
        recv_str,
        resolved_recv_var,
        &arg_vars,
        &arg_texts,
        &arg_const_strs,
        span,
    ) {
        return buf_ret;
    }

    // PHP Expat `xml_parse` / `xml_parse_into_struct`: safe by default in `catalog.rs`,
    // ONLY fires XXE (rule 7) when `xml_set_external_entity_ref_handler` is registered in the file.
    if matches!(fb.language, "php" | "php_only")
        && fb.file_ctx.php_has_expat_ext_entity
        && recv_str.is_none()
        && matches!(
            callee_lower.trim_start_matches('\\'),
            "xml_parse" | "xml_parse_into_struct"
        )
        && let Some(&xml_data_var) = arg_vars.get(1)
    {
        fb.emit(
            MapleInst {
                op: OP_SINK,
                aux: 0,
                dst: 7,
                src1: xml_data_var,
                src2: 0,
                imm: HAZ_XXE,
            },
            span,
        );
        return fb.emit_unknown_clean(span);
    }

    // 5. Security Sinks (`SQLi`, `CMDi`, `XSS`, `Path`, `SSRF`, `Deser`, `XXE`, `LDAP`, `XPath`, `Eval`, etc.)
    // Evaluated BEFORE string `.format` / taint-preserving transformers and BEFORE generic container
    // `.get`/`.put`/`.set`/`.add` so `response.getWriter().format(...)`, `requests.get`, `Paths.get`,
    // `new File(x)`, etc. ALWAYS emit `OP_SINK`!
    let arg0_type_opt = arg_texts.first().and_then(|a0| {
        fb.lookup_var_type(Some(a0.trim())).or_else(|| {
            arg_vars
                .first()
                .and_then(|v| fb.var_resolved_type.get(v).cloned())
        })
    });
    let sink_specs = catalog::classify_sinks_with_types(
        fb.language,
        &callee_raw,
        recv_str,
        recv_type_opt.as_deref(),
        arg0_type_opt.as_deref(),
        &method_name,
        &arg_texts,
        &arg_const_strs,
    );
    if let Some(spec) = sink_specs.first().copied() {
        if let Some(dst) =
            effects::try_apply_sink_typestate_override(fb, spec.rule_id, &effect_call)
        {
            return dst;
        }

        // Precision override 2c: Python `subprocess.run(args)` / `Popen(args)` / `call(args)`
        // without `shell=True`: if `args` is a tracked argv list whose `args[0]` is a non-shell
        // binary, Python invokes `execve` directly without `/bin/sh`.
        if fb.language == "python"
            && spec.rule_id == 2
            && callee_lower.starts_with("subprocess.")
            && !arg_texts
                .iter()
                .any(|a| a.replace(' ', "").contains("shell=True"))
            && let Some(&a0) = arg_vars.first()
            && is_safe_non_shell_argv(fb, a0)
        {
            return fb.emit_unknown_clean(span);
        }

        // Precision override 2b: PHP array-form `proc_open(['cmd', $arg], ...)`:
        // - `[PHP_BINARY | 'php', '-r', $code]` evaluates PHP code directly -> Code Injection (rule 10)!
        // - Non-shell literal binary `['/usr/bin/pdftotext', $arg]` bypasses `/bin/sh` via `execve` -> SAFE!
        if matches!(fb.language, "php" | "php_only")
            && spec.rule_id == 2
            && callee_lower == "proc_open"
            && let Some(&a0) = arg_vars.first()
        {
            if let Some(items) = fb.var_list_items.get(&a0).cloned()
                && items.len() >= 3
            {
                let bin_is_php = fb.var_const_str.get(&items[0]).is_some_and(|b| {
                    let leaf = b
                        .rsplit(['/', '\\'])
                        .next()
                        .unwrap_or(b)
                        .to_ascii_lowercase();
                    leaf == "php" || leaf == "php.exe"
                }) || arg_texts.first().is_some_and(|t| t.contains("PHP_BINARY"));
                let flag_is_eval = fb
                    .var_const_str
                    .get(&items[1])
                    .is_some_and(|f| f.trim() == "-r");
                if bin_is_php && flag_is_eval {
                    emit_sink_inst(fb, 10, HAZ_CODEI, None, items[2], span);
                    return fb.emit_unknown_clean(span);
                }
            }
            if is_safe_non_shell_argv(fb, a0) {
                return fb.emit_unknown_clean(span);
            }
        }

        // Precision override 3: Non-shell argv array/list in Java `Runtime.exec(args)` / `ProcessBuilder(args)`.
        // For `Runtime.exec(cmd, envp, workingDir)`: skip safe non-shell `arg 0`, still check `arg 1`
        // (`envp`, unless literal `null`), and never check `arg 2` (`workingDir`)!
        let is_java_runtime_exec = spec.rule_id == 2
            && method_name == "exec"
            && (recv_str
                .unwrap_or("")
                .to_ascii_lowercase()
                .contains("runtime")
                || recv_type_opt
                    .as_deref()
                    .unwrap_or("")
                    .to_ascii_lowercase()
                    .contains("runtime"));
        if spec.rule_id == 2
            && matches!(method_name.as_str(), "ProcessBuilder" | "command")
            && let Some(&a0) = arg_vars.first()
            && is_safe_non_shell_argv(fb, a0)
        {
            return fb.emit_unknown_clean(span);
        }
        if is_java_runtime_exec {
            if let Some(&a0) = arg_vars.first()
                && !is_safe_non_shell_argv(fb, a0)
            {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    a0,
                    span,
                );
            }
            if let Some(&a1) = arg_vars.get(1)
                && arg_texts.get(1).is_none_or(|t| t.trim() != "null")
            {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    a1,
                    span,
                );
            }
            return fb.emit_unknown_clean(span);
        }

        // Precision override 3b: PHP `file_get_contents($url)` / `fopen($url, ...)`:
        // - Proven URL (`url_derived_vars` or `STR_FLAG_URL_PREFIX`) -> SSRF (rule 5) ONLY!
        // - Local filesystem path (`path_vars`, `canonicalized_path_vars`, or `local_path_prefix_vars`
        //   such as `'/var/app/data/' . $x`) -> Path Traversal (rule 4) ONLY!
        // - Unprefixed whole-argument string under PHP's `allow_url_fopen` -> BOTH Path Traversal (rule 4)
        //   AND SSRF (rule 5)!
        let mut php_dual_ssrf_arg: Option<u16> = None;
        let php_raw_leaf = callee_lower.trim_start_matches('\\');
        let spec = if matches!(fb.language, "php" | "php_only")
            && matches!(php_raw_leaf, "file_get_contents" | "fopen")
            && spec.rule_id == 4
            && let Some(&a0) = arg_vars.first()
        {
            let is_url_arg = fb.url_derived_vars.contains(&a0)
                || (fb.var_str_flags.get(&a0).copied().unwrap_or(0) & STR_FLAG_URL_PREFIX) != 0;
            let is_local_fs_arg = fb.path_vars.contains(&a0)
                || fb.canonicalized_path_vars.contains(&a0)
                || fb.local_path_prefix_vars.contains(&a0);
            if is_url_arg {
                catalog::SinkSpec {
                    rule_id: 5,
                    name: "Server-Side Request Forgery (SSRF)",
                    cwe: "CWE-918",
                    hazard_mask: HAZ_SSRF,
                    secondary_lang: None,
                    primary_arg: Some(0),
                }
            } else {
                // PHP `http://`/`https://` wrappers are read-only (`fopen($p, 'wb')` cannot SSRF),
                // and uncalled library helpers taking a bare file `$path` param without an explicit
                // attacker source (`var_source_mask == 0`) are already covered by Path Traversal!
                let is_fopen_write_mode = php_raw_leaf == "fopen"
                    && arg_const_strs
                        .get(1)
                        .and_then(|o| o.as_deref())
                        .is_some_and(|m| {
                            m.trim().as_bytes().first().is_some_and(|b| {
                                matches!(b.to_ascii_lowercase(), b'w' | b'a' | b'x' | b'c')
                            })
                        });
                let has_explicit_source = fb.var_source_mask.get(&a0).copied().unwrap_or(0) != 0;
                if !is_local_fs_arg && !is_fopen_write_mode && has_explicit_source {
                    php_dual_ssrf_arg = Some(a0);
                }
                spec
            }
        } else {
            spec
        };
        if let Some(ssrf_a0) = php_dual_ssrf_arg {
            emit_sink_inst(fb, 5, HAZ_SSRF, None, ssrf_a0, span);
        }

        // Precision override 4: Suppress eager `OP_SINK` on Java/Kotlin `File(base, user)` /
        // `Paths.get(base, user)` when immediately chained with `.getCanonicalFile()` / `.normalize()`
        // so a subsequent prefix guard can clear `HAZ_PATH` before actual file I/O sinks!
        let suppress_path_ctor_sink = spec.rule_id == 4
            && fb.suppress_eager_path_ctor_sink
            && catalog::canonical_path_factory_callee(&callee_lower).is_some();

        // Python `pathlib.Path` receiver methods (`p.read_text()`, `p.open("r")`, `p.exists()`)
        let is_py_path_recv_sink = spec.rule_id == 4
            && fb.language == "python"
            && matches!(
                method_name.as_str(),
                "read_text"
                    | "read_bytes"
                    | "write_text"
                    | "write_bytes"
                    | "open"
                    | "exists"
                    | "is_file"
                    | "unlink"
                    | "mkdir"
                    | "iterdir"
                    | "glob"
            );
        if suppress_path_ctor_sink {
            // Skip eager sink emission; fall through to value-returning sink propagation below!
        } else if is_py_path_recv_sink && let Some(rv) = resolved_recv_var {
            emit_sink_inst(
                fb,
                spec.rule_id,
                spec.hazard_mask,
                spec.secondary_lang,
                rv,
                span,
            );
        } else if let Some(pidx) = spec.primary_arg {
            if let Some(&v) = arg_vars.get(pidx) {
                // If an HTTP response / XSS sink receives a lifted callback lambda as its body arg,
                // dispatch the callback with its captured parent registers so sinks inside the
                // callback body are analyzed with exact provenance.
                let callback_stream_lambda =
                    if matches!(fb.language, "java" | "kotlin") && spec.rule_id == 3 && pidx == 0 {
                        fb.tmp_lambda_fn.get(&v).cloned().or_else(|| {
                            arg_texts.first().and_then(|t| {
                                fb.var_lambda_fn
                                    .get(&normalize_var_name(fb.language, t.trim()))
                                    .cloned()
                            })
                        })
                    } else {
                        None
                    };
                if let Some(lname) = callback_stream_lambda {
                    let _ = emit_lifted_lambda_escape_call(fb, &lname, span);
                } else {
                    // Flask `make_response((body, headers))` / `make_response((body, status, headers))`:
                    // only `elem0` is the HTTP response body (XSS sink), never status or headers dict!
                    let sink_v = if fb.language == "python"
                        && spec.rule_id == 3
                        && method_lower == "make_response"
                        && pidx == 0
                        && let Some(items) = fb.var_list_items.get(&v)
                        && let Some(&body_v) = items.first()
                    {
                        body_v
                    } else {
                        v
                    };
                    emit_sink_inst(
                        fb,
                        spec.rule_id,
                        spec.hazard_mask,
                        spec.secondary_lang,
                        sink_v,
                        span,
                    );
                }
            } else if arg_vars.is_empty()
                && let Some(rv) = resolved_recv_var.or_else(|| {
                    recv_str.and_then(|r| {
                        is_simple_ident(r.trim_start_matches('$')).then(|| fb.get_or_alloc_var(r))
                    })
                })
            {
                // 0-arg receiver sink fallback (`URL(t).openConnection()`, `parser.parse()`, etc.)
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    rv,
                    span,
                );
            }
        } else if !arg_vars.is_empty() {
            for &v in &arg_vars {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    v,
                    span,
                );
            }
        } else if let Some(rv) = resolved_recv_var.or_else(|| {
            recv_str.and_then(|r| {
                is_simple_ident(r.trim_start_matches('$')).then(|| fb.get_or_alloc_var(r))
            })
        }) {
            // 0-arg receiver sink (`pb.start()`, `cmd.output()`, `proc.run()`, `url.openConnection()`)
            emit_sink_inst(
                fb,
                spec.rule_id,
                spec.hazard_mask,
                spec.secondary_lang,
                rv,
                span,
            );
        }

        // Emit any additional multi-hazard sink specs (e.g., `AddHeader("Location", x)` emits BOTH
        // Header Injection rule 11 AND Open Redirect rule 12).
        for extra_spec in sink_specs.iter().skip(1) {
            if let Some(pidx) = extra_spec.primary_arg {
                if let Some(&v) = arg_vars.get(pidx) {
                    emit_sink_inst(
                        fb,
                        extra_spec.rule_id,
                        extra_spec.hazard_mask,
                        extra_spec.secondary_lang,
                        v,
                        span,
                    );
                }
            } else {
                for &v in &arg_vars {
                    emit_sink_inst(
                        fb,
                        extra_spec.rule_id,
                        extra_spec.hazard_mask,
                        extra_spec.secondary_lang,
                        v,
                        span,
                    );
                }
            }
        }

        // Builder mutators (`pb.command(cmd)`, `c.arg(cmd)`, `c.args(args)`) also taint receiver var
        if matches!(method_name.as_str(), "arg" | "args" | "command")
            && let Some(r) = recv_str
            && is_simple_ident(r.trim_start_matches('$'))
        {
            let obj_var = fb.get_or_alloc_var(r);
            for &av in &arg_vars {
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: obj_var,
                        src1: obj_var,
                        src2: av,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(obj_var, obj_var, av);
            }
        }

        // Value-returning sink constructors/builders (`new File(x)`, `Paths.get(x)`, `Path(x)`,
        // `Command::new(x)`, `ProcessBuilder(x)`, PHP `unserialize($x)`) propagate their tainted
        // input var downstream instead of returning clean!
        let method_unslashed = method_lower.trim_start_matches('\\');
        if catalog::is_value_returning_sink(&callee_lower, method_unslashed)
            || method_unslashed == "xmldecoder"
        {
            let first_arg_only =
                is_sql_command_ctor(method_unslashed) || method_unslashed == "unserialize";
            let static_path_factory =
                static_path_factory_kind(&callee_lower, recv_str, fb.language);
            let mut acc_opt = if first_arg_only || static_path_factory.is_some() {
                None
            } else {
                recv_expr_var
            };
            let prop_args: &[u16] = if first_arg_only {
                &arg_vars[..arg_vars.len().min(1)]
            } else {
                &arg_vars
            };
            for &av in prop_args {
                acc_opt = Some(match acc_opt {
                    None => av,
                    Some(prev) => {
                        let tmp = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_MERGE,
                                aux: 0,
                                dst: tmp,
                                src1: prev,
                                src2: av,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_merge_metadata(tmp, prev, av);
                        tmp
                    }
                });
            }
            if let Some(acc) = acc_opt {
                if let Some(pf) = static_path_factory {
                    fb.path_vars.insert(acc);
                    let all_clean_const = !arg_vars.is_empty()
                        && arg_vars.iter().enumerate().all(|(idx, &av)| {
                            arg_const_strs.get(idx).and_then(|o| o.as_ref()).is_some()
                                && fb.var_source_mask.get(&av).copied().unwrap_or(0) == 0
                                && !fb.var_param_origin.contains_key(&av)
                        });
                    if all_clean_const
                        && let Some(joined) = join_const_path_segments(&arg_const_strs)
                    {
                        fb.var_const_str.insert(acc, joined);
                    } else if arg_vars.len() >= 2
                        && fb.trusted_non_root_dir_vars.contains(&arg_vars[0])
                        && fb.var_source_mask.get(&arg_vars[0]).copied().unwrap_or(0) == 0
                        && !fb.var_param_origin.contains_key(&arg_vars[0])
                        && arg_vars[1..].iter().enumerate().all(|(rel, &av)| {
                            fb.var_source_mask.get(&av).copied().unwrap_or(0) == 0
                                && !fb.var_param_origin.contains_key(&av)
                                && arg_const_strs
                                    .get(rel + 1)
                                    .and_then(|o| o.as_deref())
                                    .is_some_and(|s| {
                                        is_non_root_path_bytes(&charset::unescape_literal_bytes(s))
                                    })
                        })
                    {
                        fb.trusted_non_root_dir_vars.insert(acc);
                    }
                    let factory_ty = match pf {
                        "paths.get" | "path.of" | "path" => "Path",
                        "file" => "File",
                        _ => "Path",
                    };
                    fb.var_resolved_type.insert(acc, factory_ty.to_string());
                    if let Some(&target_arg) = arg_vars
                        .iter()
                        .rev()
                        .find(|av| !fb.var_const_str.contains_key(av))
                        .or_else(|| arg_vars.first())
                    {
                        fb.record_derived_from(acc, target_arg);
                    }
                } else if method_lower == "path" || method_lower == "file" {
                    fb.path_vars.insert(acc);
                    if let Some(&target_arg) = arg_vars
                        .iter()
                        .rev()
                        .find(|av| !fb.var_const_str.contains_key(av))
                        .or_else(|| arg_vars.first())
                    {
                        fb.record_derived_from(acc, target_arg);
                    }
                }
                return acc;
            }
        }
        let ret_clean = fb.emit_unknown_clean(span);
        if is_c_or_cpp(fb.language) && method_lower == "fopen" {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst: ret_clean,
                    src1: 0,
                    src2: 0,
                    imm: TS_MAYBE_NULL,
                },
                span,
            );
            fb.maybe_null_vars.insert(ret_clean);
            fb.c_ptr_return_vars.insert(ret_clean);
        }
        return ret_clean;
    }

    // 6. Container map/dict/ordered-list/ConfigParser/Properties/ResourceBundle operations
    if callee_lower == "object.assign" && arg_vars.len() >= 2 {
        let target_v = arg_vars[0];
        fb.invalidate_container_immutability(target_v);
        for &src_v in &arg_vars[1..] {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: target_v,
                    src1: target_v,
                    src2: src_v,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(target_v, target_v, src_v);
        }
        return target_v;
    }
    // 6a. Dotted field-access container lookup (`req.variables.get("payload")`, `this.map.get("k")`):
    //     walk `OP_LOAD_KEY` from the root variable along each field segment, then load `arg 0`!
    //     Never intercept HTTP request source containers wrapped on `self`/`this`
    //     (e.g. Python `self.request.args.get(name)` -> `request.args`).
    if let Some(recv) = recv_str
        && catalog::classify_source_expr(fb.language, recv).is_none()
        && {
            let stripped = recv
                .strip_prefix("self.")
                .or_else(|| recv.strip_prefix("this."))
                .or_else(|| recv.strip_prefix("$this->"))
                .unwrap_or(recv);
            catalog::classify_source_expr(fb.language, stripped).is_none()
        }
        && !is_simple_ident(recv.trim_start_matches('$'))
        && matches!(
            method_name.as_str(),
            "get" | "getOrDefault" | "remove" | "at"
        )
        && !arg_nodes.is_empty()
        && recv.contains('.')
        && !recv.contains('(')
        && !recv.contains('[')
    {
        let segs: Vec<&str> = recv.split('.').map(str::trim).collect();
        if segs.len() >= 2
            && segs
                .iter()
                .all(|s| is_simple_ident(s.trim_start_matches('$')))
            && let Some(&root_v) = fb.var_ids.get(&normalize_var_name(fb.language, segs[0]))
        {
            let mut cur_v = root_v;
            for &field_seg in &segs[1..] {
                let next_v = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_LOAD_KEY,
                        aux: 1,
                        dst: next_v,
                        src1: cur_v,
                        src2: 0,
                        imm: fnv1a_56(field_seg.as_bytes()),
                    },
                    span,
                );
                cur_v = next_v;
            }
            let loaded = emit_load_key_node(fb, cur_v, arg_nodes[0], span, depth + 1);
            if method_name == "getOrDefault"
                && let Some(&def_v) = arg_vars.get(1)
                && !fb.var_const_str.contains_key(&def_v)
            {
                let tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: tmp,
                        src1: loaded,
                        src2: def_v,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(tmp, loaded, def_v);
                return tmp;
            }
            return loaded;
        }
    }
    if let Some(recv) = recv_str
        && catalog::classify_source_expr(fb.language, recv).is_none()
        && is_simple_ident(recv.trim_start_matches('$'))
    {
        if method_name == "set" && arg_nodes.len() >= 3 {
            let obj_var = fb.get_or_alloc_var(recv);
            fb.invalidate_container_immutability(obj_var);
            fb.config_parser_vars.insert(obj_var);
            fb.written_prop_objs.insert(obj_var);
            if let Some(Some(opt_k)) = arg_const_strs.get(1) {
                fb.written_prop_keys.insert((obj_var, opt_k.clone()));
            }
            emit_store_key_node(fb, obj_var, arg_nodes[1], arg_vars[2], span, depth + 1);
            return obj_var;
        }
        if (matches!(
            method_name.as_str(),
            "put" | "set" | "setdefault" | "insert"
        ) || (method_name == "setProperty" && !is_static_namespace_receiver(recv)))
            && arg_nodes.len() >= 2
        {
            let obj_var = fb.get_or_alloc_var(recv);
            fb.invalidate_container_immutability(obj_var);
            if let Some(lname) = fb.tmp_lambda_fn.get(&arg_vars[1]).cloned().or_else(|| {
                arg_texts.get(1).and_then(|t| {
                    fb.var_lambda_fn
                        .get(&normalize_var_name(fb.language, t.trim()))
                        .cloned()
                })
            }) {
                let _ = emit_lifted_lambda_escape_call(fb, &lname, span);
            }
            if method_name == "setProperty" {
                fb.written_prop_objs.insert(obj_var);
                if let Some(Some(pk)) = arg_const_strs.first() {
                    fb.written_prop_keys.insert((obj_var, pk.clone()));
                }
            }
            if method_name == "set" && fb.var_list_items.contains_key(&obj_var) {
                if let Some(idx_val) = resolve_const_int_node(fb, arg_nodes[0])
                    && let Some(items) = fb.var_list_items.get_mut(&obj_var)
                    && let Some(resolved) = resolve_list_index(items.len(), idx_val)
                {
                    items[resolved] = arg_vars[1];
                } else {
                    fb.var_list_items.remove(&obj_var);
                }
            }
            emit_store_key_node(fb, obj_var, arg_nodes[0], arg_vars[1], span, depth + 1);
            return obj_var;
        }
        if method_name == "clear" && arg_vars.is_empty() {
            let obj_var = fb.get_or_alloc_var(recv);
            if let Some(items) = fb.var_list_items.get_mut(&obj_var) {
                items.clear();
            }
            return obj_var;
        }
        if method_name == "get" && arg_nodes.len() >= 2 {
            let obj_var = fb.get_or_alloc_var(recv);
            let is_cfg_parser = fb.config_parser_vars.contains(&obj_var)
                || recv_type_opt
                    .as_deref()
                    .is_some_and(|t| t.to_ascii_lowercase().contains("configparser"))
                || recv.to_ascii_lowercase().contains("config")
                || recv.to_ascii_lowercase().contains("parser");
            if is_cfg_parser {
                if let Some(Some(opt_k)) = arg_const_strs.get(1)
                    && !fb.written_prop_keys.contains(&(obj_var, opt_k.clone()))
                {
                    let sec_arg = arg_const_strs.first().and_then(|o| o.as_deref());
                    if let Some(props) = fb.file_ctx.resource_properties
                        && let Some(resolved_val) =
                            lookup_resource_property_ci(props, sec_arg, opt_k)
                    {
                        return fb.emit_const_str(resolved_val, span);
                    }
                    // Fallback default when key is absent from static `.ini`/`.properties`:
                    // supports both keyword `fallback="..."` AND positional 3rd arg!
                    if !fb.written_prop_objs.contains(&obj_var)
                        && let Some(fallback_val) =
                            extract_kwarg_const_str(&arg_texts, &arg_const_strs, fb, "fallback")
                                .or_else(|| arg_const_strs.get(2).and_then(|o| o.clone()))
                    {
                        return fb.emit_const_str(&fallback_val, span);
                    }
                }
                return emit_load_key_node(fb, obj_var, arg_nodes[1], span, depth + 1);
            }
        }
        // Java `ResourceBundle.getString("key")` / `bundle.getString("key")` static resource resolution
        if fb.language == "java"
            && method_name == "getString"
            && let Some(props) = fb.file_ctx.resource_properties
            && let Some(Some(k)) = arg_const_strs.first()
            && let Some(val) = props.get(k)
        {
            return fb.emit_const_str(val, span);
        }
        if matches!(
            method_name.as_str(),
            "get"
                | "getOrDefault"
                | "remove"
                | "pop"
                | "popleft"
                | "pop_front"
                | "pop_back"
                | "shift"
                | "poll"
                | "pollFirst"
                | "pollLast"
                | "peek"
                | "peekFirst"
                | "peekLast"
                | "removeFirst"
                | "removeLast"
                | "dequeue"
                | "at"
        ) || (method_name == "getProperty" && !is_static_namespace_receiver(recv))
        {
            let obj_var = fb.get_or_alloc_var(recv);
            // Java `props.getProperty("key" [, "default"])` static `.properties` resolution
            if method_name == "getProperty"
                && let Some(Some(k)) = arg_const_strs.first()
                && !fb.written_prop_keys.contains(&(obj_var, k.clone()))
            {
                if let Some(props) = fb.file_ctx.resource_properties
                    && let Some(val) = props.get(k)
                {
                    return fb.emit_const_str(val, span);
                }
                if !fb.written_prop_objs.contains(&obj_var)
                    && let Some(Some(def_val)) = arg_const_strs.get(1)
                {
                    return fb.emit_const_str(def_val, span);
                }
            }
            // Exact ordered-list / queue 0-arg pop/shift/poll/peek (`pop`, `popleft`, `shift`, `poll`, `peek`, ...)
            if matches!(
                method_name.as_str(),
                "pop"
                    | "popleft"
                    | "pop_front"
                    | "pop_back"
                    | "shift"
                    | "poll"
                    | "pollFirst"
                    | "pollLast"
                    | "peek"
                    | "peekFirst"
                    | "peekLast"
                    | "removeFirst"
                    | "removeLast"
                    | "dequeue"
            ) && arg_nodes.is_empty()
            {
                let is_peek = matches!(method_name.as_str(), "peek" | "peekFirst" | "peekLast");
                let is_front = matches!(
                    method_name.as_str(),
                    "popleft"
                        | "pop_front"
                        | "shift"
                        | "poll"
                        | "pollFirst"
                        | "peek"
                        | "peekFirst"
                        | "removeFirst"
                        | "dequeue"
                );
                let popped = fb.var_list_items.get_mut(&obj_var).and_then(|items| {
                    if items.is_empty() {
                        None
                    } else if is_peek {
                        if is_front {
                            items.first().copied()
                        } else {
                            items.last().copied()
                        }
                    } else if is_front {
                        Some(items.remove(0))
                    } else {
                        items.pop()
                    }
                });
                let src_v = popped.unwrap_or(obj_var);
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst,
                        src1: src_v,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, src_v);
                if fb.language == "rust"
                    && matches!(method_name.as_str(), "pop" | "pop_front" | "pop_back")
                {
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
                }
                return dst;
            }
            if !arg_nodes.is_empty() {
                // Constant-value allowlist map `.get(key [, default])` / `.getOrDefault(key, default)`:
                // key taint MUST NOT propagate into result!
                if matches!(method_name.as_str(), "get" | "getOrDefault")
                    && fb.const_value_maps.contains(&obj_var)
                {
                    if let Some(&def_v) = arg_vars.get(1) {
                        let dst = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: def_v,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, def_v);
                        return dst;
                    }
                    let clean = fb.emit_unknown_clean(span);
                    if matches!(fb.language, "python" | "java" | "rust") && method_name == "get" {
                        fb.emit(
                            MapleInst {
                                op: OP_TYPESTATE,
                                aux: TS_OP_SET,
                                dst: clean,
                                src1: 0,
                                src2: 0,
                                imm: TS_MAYBE_NULL,
                            },
                            span,
                        );
                        fb.maybe_null_vars.insert(clean);
                    }
                    return clean;
                }
                // Exact ordered-list `.remove(idx)` / `.pop(idx)` (shifts subsequent elements down!)
                if matches!(method_name.as_str(), "remove" | "pop")
                    && fb.var_list_items.contains_key(&obj_var)
                {
                    if let Some(idx_val) = resolve_const_int_node(fb, arg_nodes[0]) {
                        let removed_opt = fb.var_list_items.get_mut(&obj_var).and_then(|items| {
                            resolve_list_index(items.len(), idx_val).map(|r| items.remove(r))
                        });
                        if let Some(removed) = removed_opt {
                            let dst = fb.alloc_tmp();
                            fb.emit(
                                MapleInst {
                                    op: OP_COPY,
                                    aux: 0,
                                    dst,
                                    src1: removed,
                                    src2: 0,
                                    imm: 0,
                                },
                                span,
                            );
                            fb.emit_copy_metadata(dst, removed);
                            return dst;
                        }
                    }
                    // Dynamic/value-based removal invalidates positional tracking (conservative fallback)
                    fb.var_list_items.remove(&obj_var);
                }

                // Exact ordered-list `.get(idx)` / `.at(idx)`
                if matches!(method_name.as_str(), "get" | "at")
                    && let Some(items) = fb.var_list_items.get(&obj_var).cloned()
                    && let Some(idx_val) = resolve_const_int_node(fb, arg_nodes[0])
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

                // Dynamic sequence integer-indexed pop/get/at (`pending.pop(0)`, `list.get(0)`,
                // `arr.at(0)`) where `obj_var` is a dynamically built list/split result (NOT a
                // key-tracked dict and NOT a constant-value map): copy base sequence taint instead
                // of static `OP_LOAD_KEY("0")` which would drop base container taint!
                if matches!(method_name.as_str(), "pop" | "at" | "get")
                    && !fb.var_list_items.contains_key(&obj_var)
                    && !fb.var_dict_entries.contains_key(&obj_var)
                    && !fb.const_value_maps.contains(&obj_var)
                    && resolve_const_int_node(fb, arg_nodes[0]).is_some()
                {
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

                let loaded = emit_load_key_node(fb, obj_var, arg_nodes[0], span, depth + 1);
                // High-precision polyglot nullability (`CWE-476`):
                // - Python 1-arg `dict.get(k)` (no default!)
                // - Java 1-arg `map.get(k)` (not `getOrDefault`, not a List indexed by integer)
                // - Rust `map.get(&k)` / `slice.get(i)` returning `Option`
                let is_java_map_get = fb.language == "java"
                    && method_name == "get"
                    && arg_nodes.len() == 1
                    && !fb.var_list_items.contains_key(&obj_var)
                    && resolve_const_int_node(fb, arg_nodes[0]).is_none()
                    && !recv_type_opt.as_deref().is_some_and(|t| {
                        let tl = t.to_ascii_lowercase();
                        tl.contains("list") || tl.contains("vector") || tl.contains("array")
                    });
                let is_py_dict_get = fb.language == "python"
                    && method_name == "get"
                    && arg_nodes.len() == 1
                    && !fb.var_list_items.contains_key(&obj_var)
                    && !fb.config_parser_vars.contains(&obj_var);
                let is_rust_opt_get = fb.language == "rust" && method_name == "get";
                if is_py_dict_get || is_java_map_get || is_rust_opt_get {
                    fb.emit(
                        MapleInst {
                            op: OP_TYPESTATE,
                            aux: TS_OP_SET,
                            dst: loaded,
                            src1: 0,
                            src2: 0,
                            imm: TS_MAYBE_NULL,
                        },
                        span,
                    );
                    fb.maybe_null_vars.insert(loaded);
                }
                if matches!(method_name.as_str(), "getOrDefault" | "getProperty")
                    && let Some(&def_v) = arg_vars.get(1)
                    && !fb.var_const_str.contains_key(&def_v)
                {
                    let tmp = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_MERGE,
                            aux: 0,
                            dst: tmp,
                            src1: loaded,
                            src2: def_v,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_merge_metadata(tmp, loaded, def_v);
                    return tmp;
                }
                return loaded;
            }
        }
        // C++ `std::string::replace(pos, len, replacement)` mutates receiver in place!
        if fb.language == "cpp" && method_name == "replace" && arg_vars.len() >= 3 {
            let obj_var = fb.get_or_alloc_var(recv);
            fb.invalidate_container_immutability(obj_var);
            fb.invalidate_copy_aliases(obj_var);
            fb.var_const_str.remove(&obj_var);
            let repl_v = arg_vars[2];
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: MERGE_STR_CONCAT,
                    dst: obj_var,
                    src1: obj_var,
                    src2: repl_v,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(obj_var, obj_var, repl_v);
            return obj_var;
        }
        // C++ `std::optional::value_or(fallback)` merges receiver and fallback soundly (`OP_MERGE`)
        if fb.language == "cpp" && method_name == "value_or" && !arg_vars.is_empty() {
            let obj_var = fb.get_or_alloc_var(recv);
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: obj_var,
                    src2: arg_vars[0],
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, obj_var, arg_vars[0]);
            return dst;
        }
        if matches!(
            method_name.as_str(),
            "add"
                | "addAll"
                | "append"
                | "assign"
                | "push"
                | "push_back"
                | "push_front"
                | "unshift"
                | "enqueue"
                | "offer"
                | "update"
                | "extend"
                | "extend_from_slice"
                | "merge"
                | "putAll"
                | "splice"
                | "emplace"
                | "emplace_back"
        ) && !arg_vars.is_empty()
        {
            let obj_var = fb.get_or_alloc_var(recv);
            // Any container mutation invalidates `var_allowlist_charset` & `const_value_maps`!
            fb.invalidate_container_immutability(obj_var);
            // Escaped lambda stored into container (`handlers.push(() => exec(x))`)
            for (aidx, &av) in arg_vars.iter().enumerate() {
                let esc = fb.tmp_lambda_fn.get(&av).cloned().or_else(|| {
                    arg_texts.get(aidx).and_then(|t| {
                        fb.var_lambda_fn
                            .get(&normalize_var_name(fb.language, t.trim()))
                            .cloned()
                    })
                });
                if let Some(lname) = esc {
                    let _ = emit_lifted_lambda_escape_call(fb, &lname, span);
                }
            }
            // Update tracked ordered list items (1-arg append/push or 2-arg Java `list.add(idx, val)`)
            let added_val = if method_name == "add" && arg_vars.len() >= 2 {
                if fb.var_list_items.contains_key(&obj_var) {
                    if let Some(idx_val) = resolve_const_int_node(fb, arg_nodes[0])
                        && idx_val >= 0
                        && let Some(items) = fb.var_list_items.get_mut(&obj_var)
                        && (idx_val as usize) <= items.len()
                    {
                        if items.len() < MAX_LIST_TRACKED_ITEMS {
                            items.insert(idx_val as usize, arg_vars[1]);
                        }
                    } else {
                        fb.var_list_items.remove(&obj_var);
                    }
                }
                arg_vars[1]
            } else {
                if matches!(
                    method_name.as_str(),
                    "update" | "extend" | "merge" | "putAll" | "addAll" | "splice"
                ) {
                    fb.var_list_items.remove(&obj_var);
                } else if let Some(items) = fb.var_list_items.get_mut(&obj_var)
                    && items.len() < MAX_LIST_TRACKED_ITEMS
                {
                    if matches!(method_name.as_str(), "push_front" | "unshift") {
                        items.insert(0, arg_vars[0]);
                    } else {
                        items.push(arg_vars[0]);
                    }
                }
                arg_vars[0]
            };
            let is_str_builder_append = method_name == "append"
                && !fb.var_list_items.contains_key(&obj_var)
                && recv_type_opt.as_deref().is_some_and(|t| {
                    let tl = t.to_ascii_lowercase();
                    tl.contains("stringbuilder") || tl.contains("stringbuffer")
                });
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: if is_str_builder_append {
                        MERGE_STR_CONCAT
                    } else {
                        0
                    },
                    dst: obj_var,
                    src1: obj_var,
                    src2: added_val,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(obj_var, obj_var, added_val);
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
    }

    // 7. Pure taint-preserving stdlib / string / encoding / path / option transformers
    //    and de-sanitizing reversible decoders (`Base64.decodeBase64`, `URLDecoder.decode`, `html.unescape`)
    let is_desan_decoder = catalog::is_desanitizing_decoder(&callee_lower, &method_lower)
        || (method_lower == "decode"
            && recv_type_opt
                .as_deref()
                .is_some_and(|t| t.to_ascii_lowercase().contains("base64")));
    // 6b. Exact Java 16+ `record` component accessor (`box.val()`) AND local anonymous-class
    //     direct field getter (`$box->get()`): load ONLY the exact stored component/field key so
    //     `new Box("safe", raw).a()` stays 100% CLEAN while `new Box("safe", raw).b()` is TAINTED!
    if arg_vars.is_empty()
        && let (Some(rv), Some(rty)) = (resolved_recv_var, &recv_type_opt)
    {
        if fb.language == "java"
            && let Some(comps) = fb.file_ctx.java_record_components.get(rty)
            && comps.iter().any(|c| c == &method_name)
            && !fb
                .file_ctx
                .java_record_overridden_methods
                .contains(&(rty.clone(), method_name.clone()))
        {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_LOAD_KEY,
                    aux: 1,
                    dst,
                    src1: rv,
                    src2: 0,
                    imm: fnv1a_56(method_name.as_bytes()),
                },
                span,
            );
            return dst;
        }
        if let Some(field_name) = fb
            .anon_field_getters
            .get(&(rty.clone(), method_name.clone()))
            .cloned()
        {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_LOAD_KEY,
                    aux: 1,
                    dst,
                    src1: rv,
                    src2: 0,
                    imm: fnv1a_56(field_name.as_bytes()),
                },
                span,
            );
            return dst;
        }
    }

    // 6c. Higher-order `.map(cb)` / `.flatMap(cb)` with an explicit inline lambda or local
    //     closure variable: the output is strictly `cb(rv)`, NOT `rv ⊔ cb(rv)`, so
    //     `Optional.ofNullable(raw).map(v -> "safe")` and `[raw].map(v => "safe")` stay CLEAN!
    if matches!(method_lower.as_str(), "map" | "flatmap" | "flat_map")
        && let (Some(rv), Some(&a0)) = (resolved_recv_var, arg_vars.first())
    {
        let cb_opt = fb.tmp_lambda_fn.get(&a0).cloned().or_else(|| {
            arg_texts.first().and_then(|t| {
                let tn = normalize_var_name(fb.language, t.trim());
                fb.var_lambda_fn.get(&tn).cloned()
            })
        });
        if let Some(lname) = cb_opt {
            let cb_args = js_array_cb_args(fb, &lname, rv, span);
            return emit_direct_callback_call(fb, &lname, &cb_args, span);
        }
    }

    if is_desan_decoder {
        let arg_var = arg_vars.first().copied().or(resolved_recv_var);
        if let Some(av) = arg_var
            && let Some(&pre_encode_var) = fb.encoded_vars.get(&av)
        {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: pre_encode_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, pre_encode_var);
            return dst;
        }
    }
    // Python `str.partition(sep)` / `str.rpartition(sep)`:
    // Returns 3-element tracked tuple `[before, sep, after]`.
    // SOUNDNESS: ONLY narrow `before` on `partition` (and ONLY `after` on `rpartition`) when `sep`
    // is a 1-byte ASCII constant — NEVER both (first vs last split)!
    if fb.language == "python"
        && matches!(method_lower.as_str(), "partition" | "rpartition")
        && arg_vars.len() == 1
        && let Some(rv) = resolved_recv_var
    {
        let sep_var = arg_vars[0];
        let mut before_var = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: before_var,
                src1: rv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(before_var, rv);

        let sep_elem = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: sep_elem,
                src1: sep_var,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(sep_elem, sep_var);

        let mut after_var = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: after_var,
                src1: rv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(after_var, rv);

        if let Some(sep_const) = arg_const_strs[0].as_deref() {
            let unesc = charset::unescape_literal_bytes(sep_const);
            if unesc.len() == 1 && unesc[0] < 128 {
                let cs =
                    MapleCharSet128::ALL.difference(MapleCharSet128::EMPTY.with_byte(unesc[0]));
                let mask_idx = fb.intern_charset_mask(cs);
                let target_ref = if method_lower == "partition" {
                    &mut before_var
                } else {
                    &mut after_var
                };
                let orig = *target_ref;
                let narrowed = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_CHARSET_INTERSECT,
                        aux: 0,
                        dst: narrowed,
                        src1: orig,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
                fb.emit_copy_metadata(narrowed, orig);
                let prev_stripped = fb
                    .var_stripped_chars
                    .get(&orig)
                    .copied()
                    .unwrap_or(MapleCharSet128::EMPTY);
                fb.var_stripped_chars
                    .insert(narrowed, prev_stripped.with_byte(unesc[0]));
                *target_ref = narrowed;
            }
        }

        let tuple_var = fb.emit_unknown_clean(span);
        let elems = [before_var, sep_elem, after_var];
        for (idx, &ev) in elems.iter().enumerate() {
            fb.emit(
                MapleInst {
                    op: OP_STORE_KEY,
                    aux: 1,
                    dst: tuple_var,
                    src1: 0,
                    src2: ev,
                    imm: fnv1a_56(idx.to_string().as_bytes()),
                },
                span,
            );
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: tuple_var,
                    src1: tuple_var,
                    src2: ev,
                    imm: 0,
                },
                span,
            );
        }
        fb.var_list_items
            .insert(tuple_var, vec![before_var, sep_elem, after_var]);
        return tuple_var;
    }

    // PHP `preg_replace` fallback (when `try_lower_charset_strip_call` could NOT prove sound
    // charset narrowing — e.g. positive limit, backrefs `\0`/`$1`, non-const replacement, or
    // non-char-class pattern): propagate taint from BOTH `arg 1` ($replacement) AND `arg 2` ($subject)!
    if matches!(fb.language, "php" | "php_only")
        && callee_lower.trim_start_matches('\\') == "preg_replace"
        && arg_vars.len() >= 3
    {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst,
                src1: arg_vars[1],
                src2: arg_vars[2],
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(dst, arg_vars[1], arg_vars[2]);
        return dst;
    }
    // PHP `preg_split($pattern, $subject, ...)`: propagate taint from `arg 1` ($subject).
    if matches!(fb.language, "php" | "php_only")
        && callee_lower.trim_start_matches('\\') == "preg_split"
        && arg_vars.len() >= 2
    {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: arg_vars[1],
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, arg_vars[1]);
        return dst;
    }

    let shadowed_by_local_fn =
        receiver_opt.is_none() && fb.file_ctx.defined_fns.contains(&method_name);
    if is_desan_decoder
        || (!shadowed_by_local_fn
            && catalog::is_taint_preserving_transformer(
                callee_lower.trim_start_matches('\\'),
                method_lower.trim_start_matches('\\'),
            ))
    {
        let mut res = lower_taint_preserving_transformer(
            fb,
            &method_lower,
            recv_str,
            recv_expr_var,
            &arg_vars,
            &arg_const_strs,
            span,
        );
        // Dispatch any higher-order callbacks attached to the receiver (`JSONDecoder(object_hook=f).decode(x)`)
        // or passed directly (`json.loads(x, object_hook=f)`, `JSON.parse(x, reviver)`).
        res = dispatch_higher_order_callbacks(
            fb,
            &callee_lower,
            &method_lower,
            resolved_recv_var,
            &arg_vars,
            &arg_texts,
            res,
            span,
        );
        // Track relational derivation for path canonicalizers (`Path(bar).resolve()`, `os.path.join(...)`)
        let is_path_canonicalizer = matches!(
            callee_lower.as_str(),
            "path.resolve"
                | "path.normalize"
                | "realpath"
                | "os.path.realpath"
                | "os.path.abspath"
                | "os.path.normpath"
                | "filepath.clean"
                | "filepath.abs"
                | "filepath.evalsymlinks"
                | "fs.realpathsync"
                | "path.getfullpath"
        ) || matches!(
            method_lower.as_str(),
            "normalize"
                | "getcanonicalpath"
                | "getcanonicalfile"
                | "canonicalpath"
                | "canonicalfile"
                | "torealpath"
                | "canonicalize"
                | "standardizedfileurl"
                | "standardized"
        ) || (method_lower == "resolve"
            && (arg_vars.is_empty() || fb.language == "python"));
        if is_path_canonicalizer {
            fb.canonicalized_path_vars.insert(res);
            fb.path_vars.insert(res);
        }
        // Preserve accurate path/file/string resolved types through normalization & conversion methods
        match method_lower.as_str() {
            "toabsolutepath" | "normalize" | "torealpath" | "topath" => {
                fb.path_vars.insert(res);
                fb.var_resolved_type.insert(res, "Path".to_string());
            }
            "getcanonicalfile" | "canonicalfile" | "absolutefile" | "tofile" => {
                fb.path_vars.insert(res);
                fb.var_resolved_type.insert(res, "File".to_string());
            }
            "getcanonicalpath" | "canonicalpath" | "getabsolutepath" | "absolutepath" => {
                fb.path_vars.insert(res);
                fb.var_resolved_type.insert(res, "String".to_string());
            }
            "to_string_lossy" | "to_str" | "to_string" | "as_str" | "display"
                if fb.language == "rust" =>
            {
                // Stringifying a Rust `Path`/`PathBuf` yields a `String`/`&str`, NOT a `Path`!
                // Component-wise `Path::starts_with` MUST NEVER apply to stringified paths!
                fb.path_vars.remove(&res);
                fb.var_resolved_type.insert(res, "String".to_string());
            }
            "standardizedfileurl" | "standardized" => {
                fb.path_vars.insert(res);
                fb.var_resolved_type.insert(res, "URL".to_string());
            }
            "resolve" if !arg_vars.is_empty() => {
                fb.path_vars.insert(res);
                let recv_is_path = resolved_recv_var.is_some_and(|rv| {
                    fb.var_resolved_type
                        .get(&rv)
                        .is_some_and(|t| t.eq_ignore_ascii_case("Path"))
                }) || recv_type_opt
                    .as_deref()
                    .is_some_and(|t| t.eq_ignore_ascii_case("Path"));
                if recv_is_path {
                    fb.var_resolved_type.insert(res, "Path".to_string());
                }
                if let Some(rv) = resolved_recv_var
                    && fb.var_source_mask.get(&rv).copied().unwrap_or(0) == 0
                    && !fb.var_param_origin.contains_key(&rv)
                    && arg_vars.len() == 1
                    && fb.var_source_mask.get(&arg_vars[0]).copied().unwrap_or(0) == 0
                    && !fb.var_param_origin.contains_key(&arg_vars[0])
                    && let Some(seg) = arg_const_strs.first().and_then(|o| o.as_deref())
                    && is_non_root_path_bytes(&charset::unescape_literal_bytes(seg))
                {
                    if let Some(base_cs) = fb.var_const_str.get(&rv).cloned()
                        && let Some(joined) =
                            join_const_path_segments(&[Some(base_cs), Some(seg.to_string())])
                    {
                        fb.var_const_str.insert(res, joined);
                    } else if fb.trusted_non_root_dir_vars.contains(&rv) {
                        fb.trusted_non_root_dir_vars.insert(res);
                    }
                }
            }
            _ => {}
        }
        if matches!(
            callee_lower.as_str(),
            "os.path.join" | "path.join" | "path.combine" | "path.resolve" | "filepath.join"
        ) || is_path_canonicalizer
            || method_lower == "resolve"
        {
            if let Some(&a0) = arg_vars.last()
                && !fb.var_const_str.contains_key(&a0)
            {
                fb.record_derived_from(res, a0);
                fb.path_vars.insert(res);
            } else if let Some(rv) = resolved_recv_var {
                fb.record_derived_from(res, rv);
                fb.path_vars.insert(res);
            } else if let Some(&a0) = arg_vars.last() {
                fb.record_derived_from(res, a0);
                fb.path_vars.insert(res);
            }
        }
        // Apply Plane-1 charset intersection for alphabet-restricting encoders (`b64encode`, etc.)
        // and record `encoded_vars[narrowed] -> pre_encode_var` so reversible decoders restore
        // the exact original taint, `param_tag_bit`, and `MapleCharSet128`.
        if let Some(cs) =
            charset::charset_for_builtin_sanitizer_for_lang(&callee_lower, fb.language)
        {
            let pre_encode = fb.encoded_vars.get(&res).copied().unwrap_or(res);
            let mask_idx = fb.intern_charset_mask(cs);
            let narrowed = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_INTERSECT,
                    aux: 0,
                    dst: narrowed,
                    src1: res,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
            fb.emit_copy_metadata(narrowed, res);
            fb.encoded_vars.insert(narrowed, pre_encode);
            res = narrowed;
        }
        return res;
    }

    // 7b. Hardened/safe XML parsing, YAML/object deserialization, and safe non-eval call forms
    //     (Ruby `instance_eval(&block)`, PHP `assert(bool_expr)`) short-circuit BEFORE Step 8
    //     so MNET speculative inference NEVER overrides explicitly safe language forms!
    if catalog::is_safe_xml_or_deser_call(fb.language, &callee_lower, &arg_texts) {
        let dst = fb.emit_unknown_clean(span);
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_SET,
                dst,
                src1: 0,
                src2: 0,
                imm: TS_DESER_SAFE,
            },
            span,
        );
        fb.set_must_safe(dst, effects::TS_FLAG_DESER_HARDENED);
        return dst;
    }
    if catalog::is_safe_non_sink_call(fb.language, &callee_lower, &method_lower, &arg_texts) {
        return fb.emit_unknown_clean(span);
    }

    // 8. Regular / Inter-procedural Call (`OP_ARG` + `OP_CALL_SUMMARY` + `PendingCallSite`)
    // Hybrid Lambda Lifting:
    //  - If calling a lifted lambda/nested fn directly (`f(args)`), append CURRENT parent
    //    registers for all captured variables (merging overflow into slot 7)!
    //  - If passing a lifted lambda as an argument to another call (HOF escape site), emit a
    //    single synthetic escape call using parent registers at this escape point!
    let lifted_target_info = fb
        .lifted_lambdas
        .get(&callee_raw)
        .cloned()
        .or_else(|| {
            recv_type_opt.as_ref().and_then(|rt| {
                fb.lifted_lambdas
                    .get(&format!("{rt}.{method_name}"))
                    .cloned()
            })
        })
        .or_else(|| {
            receiver_opt
                .is_none()
                .then(|| fb.lifted_lambdas.get(&method_name).cloned())
                .flatten()
        });
    let effective_arg_vars: Vec<u16> = if let Some(info) = lifted_target_info {
        build_lifted_call_args(fb, &arg_vars, &info, span)
    } else {
        for (idx, &av) in arg_vars.iter().enumerate() {
            let esc_lname = fb.tmp_lambda_fn.get(&av).cloned().or_else(|| {
                arg_texts.get(idx).and_then(|t| {
                    let tn = normalize_var_name(fb.language, t.trim());
                    fb.var_lambda_fn.get(&tn).cloned()
                })
            });
            if let Some(lname) = esc_lname {
                let _ = emit_lifted_lambda_escape_call(fb, &lname, span);
            }
        }
        arg_vars.clone()
    };

    let receiver_var = resolved_recv_var.or_else(|| {
        recv_str.and_then(|r| {
            if is_simple_ident(r.trim_start_matches('$')) {
                Some(fb.get_or_alloc_var(r))
            } else {
                None
            }
        })
    });

    // Body-driven in-place class field sanitizer method (`$obj->sanitize()` where the method body
    // unconditionally executes `$this->data = <sanitizer>($this->data)` across all fields of the
    // non-subclassed receiver class): apply the exact `OP_SANITIZE` + `OP_CHARSET_INTERSECT` in
    // place on `receiver_var` so subsequent `$obj->getData()` inherits the exact sanitized taint
    // AND surviving charset (allowing quoted SQL to prove safe while unquoted SQL / XPath / CMDi
    // still fire!).
    let eff_recv_cls = recv_type_opt
        .clone()
        .or_else(|| receiver_var.and_then(|rv| fb.var_resolved_type.get(&rv).cloned()));
    if let Some(rv) = receiver_var
        && let Some(ref cls) = eff_recv_cls
        && let Some(eff) = fb
            .file_ctx
            .class_field_sanitizers
            .get(&(cls.clone(), method_name.clone()))
            .cloned()
        && eff.all_fields_sanitized
    {
        let san_tmp = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst: san_tmp,
                src1: rv,
                src2: 0,
                imm: eff.clear_mask,
            },
            span,
        );
        let final_v = if let Some(cs) = eff.charset {
            let mask_idx = fb.intern_charset_mask(cs);
            let cs_tmp = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_INTERSECT,
                    aux: 0,
                    dst: cs_tmp,
                    src1: san_tmp,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
            cs_tmp
        } else {
            san_tmp
        };
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: rv,
                src1: final_v,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit(
            MapleInst {
                op: OP_STORE_KEY,
                aux: 1,
                dst: rv,
                src1: 0,
                src2: final_v,
                imm: fnv1a_56(eff.field_name.as_bytes()),
            },
            span,
        );
        let prev = fb.var_sanitize_mask.get(&rv).copied().unwrap_or(0);
        fb.var_sanitize_mask.insert(rv, prev | eff.clear_mask);
        if let Some(&sm) = fb.var_source_mask.get(&rv) {
            fb.var_source_mask.insert(rv, sm & !eff.clear_mask);
        }
    }

    let is_c_freeing_call = is_c_or_cpp(fb.language)
        && (fb.file_ctx.c_freeing_fns.contains(&method_name)
            || method_lower.contains("free")
            || method_lower.contains("destroy")
            || method_lower.contains("delete")
            || method_lower.contains("release"));
    let mut arg_param_map = [MAPLE_ARG_NONE; MAPLE_MAX_PARAMS];
    let mut arg_sanitize_mask = 0u64;
    let capped_args = effective_arg_vars.len().min(MAPLE_MAX_PARAMS);
    for (idx, &av) in effective_arg_vars.iter().take(capped_args).enumerate() {
        // In C/C++, passing a struct field (`u->field`, `s.field`), array element (`arr[i]`),
        // pointee (`*pp`), or address (`&x`) to a callee must NOT apply the callee's
        // `param_typestate_out` (e.g. `TS_FREED` from `zfree(u->buf)`) onto the enclosing
        // struct/array variable `u` itself. Copy into a fresh temporary so dataflow taint
        // still propagates identically while `u` stays live.
        let arg_slot = if is_c_or_cpp(fb.language)
            && arg_texts
                .get(idx)
                .is_some_and(|t| !is_simple_ident(t.trim()))
        {
            let tmp = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst: tmp,
                    src1: av,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            tmp
        } else {
            av
        };
        let is_subobject_free_arg = is_c_freeing_call && fb.loaded_field_vars.contains(&av);
        if is_subobject_free_arg {
            // Sub-object free isolation for custom freeing callees (`sdsfree(pass)`, `zfree(u->buf)`):
            // strip `PARAM_TAG_MASK` before passing to the freeing callee so intra-procedural UAF on
            // `pass` still fires without poisoning the enclosing struct parameter `u`'s summary!
            fb.emit(
                MapleInst {
                    op: OP_SANITIZE,
                    aux: 0,
                    dst: arg_slot,
                    src1: arg_slot,
                    src2: 0,
                    imm: maple_abi::PARAM_TAG_MASK,
                },
                span,
            );
        }
        fb.emit(
            MapleInst {
                op: OP_ARG,
                aux: idx as u8,
                dst: 0,
                src1: arg_slot,
                src2: 0,
                imm: 0,
            },
            span,
        );
        if !is_subobject_free_arg && let Some(&p) = fb.var_param_origin.get(&av) {
            arg_param_map[idx] = p;
        }
        if let Some(&sm) = fb.var_sanitize_mask.get(&av) {
            arg_sanitize_mask |= sm;
        }
    }

    let mut ret_var = fb.alloc_tmp();
    let (blk, local_off) = fb.emit(
        MapleInst {
            op: OP_CALL_SUMMARY,
            aux: capped_args as u8,
            dst: ret_var,
            src1: receiver_var.unwrap_or(u16::MAX),
            src2: 0,
            imm: u32::MAX as u64,
        },
        span,
    );

    // In C/C++, passing `&x` to any callee (`swap(&a, &b)`, `strtol(s, &end, 10)`, `asprintf(&buf, ...)`)
    // can reassign/initialize `x`: clear `TS_FREED | TS_MAYBE_NULL | TS_ALLOCATED` and `c_uninit_vars`.
    // Also clear `TS_ALLOCATED` when a local heap pointer is handed off to a freeing/ownership-taking callee.
    if is_c_or_cpp(fb.language) {
        apply_c_addr_of_arg_clears(fb, &arg_texts, span);
        let takes_ownership = fb.file_ctx.c_freeing_fns.contains(&method_name)
            || matches!(
                method_lower.as_str(),
                "free"
                    | "realloc"
                    | "fclose"
                    | "pclose"
                    | "closedir"
                    | "munmap"
                    | "dlclose"
                    | "regfree"
                    | "freeaddrinfo"
                    | "delete"
                    | "push_back"
                    | "emplace_back"
                    | "push_front"
                    | "emplace_front"
                    | "emplace"
                    | "insert"
                    | "reset"
                    | "unique_ptr"
                    | "shared_ptr"
            );
        if takes_ownership {
            for &av in &arg_vars {
                if fb.heap_alloc_vars.contains(&av) {
                    fb.emit(
                        MapleInst {
                            op: OP_TYPESTATE,
                            aux: TS_OP_CLEAR,
                            dst: av,
                            src1: 0,
                            src2: 0,
                            imm: TS_ALLOCATED,
                        },
                        span,
                    );
                }
            }
        }
    }

    let cs_idx = fb.call_sites.len();

    let norm_callee = normalize_var_name(fb.language, &callee_raw);
    let is_local_closure_var = receiver_opt.is_none() && fb.var_ids.contains_key(&norm_callee);
    let allows_bare_upper_ctor = matches!(fb.language, "python" | "cpp" | "kotlin" | "swift");
    let is_ctor_call = (receiver_opt.is_none()
        && (node_text(node).trim_start().starts_with("new ")
            || (allows_bare_upper_ctor
                && method_name
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_uppercase()))))
        || (method_name == "new"
            && recv_str.is_some_and(|r| r.chars().next().is_some_and(|c| c.is_ascii_uppercase())));

    // Closure variable invocation (`val = reader()` where `reader` is a local var carrying captured taint):
    // merge the callable variable's captured taint into `ret_var`!
    if let Some(closure_var) = orig_callee_var
        && (is_local_closure_var || callee_raw.starts_with("__lambda_"))
    {
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst: ret_var,
                src1: ret_var,
                src2: closure_var,
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(ret_var, ret_var, closure_var);
    }
    if let Some(cname) = dynamic_class_ctor {
        fb.var_resolved_type.insert(ret_var, cname);
    }

    // Constructor call (`new Wrapper(arg0)` / `Wrapper(arg0)` / `Wrapper.new(arg0)`):
    // propagate constructor arguments' taint into the constructed object instance `ret_var`!
    // For SQL command constructors (`new SqlCommand(query, conn, tx)`), ONLY arg 0 (`query`)
    // flows into the constructed command object, never `conn` (arg 1) or `tx` (arg 2).
    if is_local_anon_class_ctor && let Some(ref synth_cls) = anon_class_type {
        fb.var_resolved_type.insert(ret_var, synth_cls.clone());
        let anon_fields: Vec<(String, u8)> = fb
            .class_field_flows
            .iter()
            .filter_map(|((cls, field), ff)| {
                (cls == synth_cls)
                    .then_some(ff.from_ctor_param.map(|pi| (field.clone(), pi)))
                    .flatten()
            })
            .collect();
        for (field, pi) in anon_fields {
            if let Some(&av) = arg_vars.get(pi as usize) {
                fb.emit(
                    MapleInst {
                        op: OP_STORE_KEY,
                        aux: 1,
                        dst: ret_var,
                        src1: 0,
                        src2: av,
                        imm: fnv1a_56(field.as_bytes()),
                    },
                    span,
                );
                fb.var_dict_entries
                    .entry(ret_var)
                    .or_default()
                    .push((field, av));
            }
        }
        if fb.language == "java"
            && let Some(anon_body) = anon_body_node
        {
            lower_java_anon_subclass_capture(fb, anon_body, ret_var, span);
        }
    }
    if is_ctor_call || (fb.language == "python" && recv_str.is_some_and(is_pascal_case_ident)) {
        if is_ctor_call {
            fb.var_resolved_type
                .entry(ret_var)
                .or_insert_with(|| method_name.clone());
        }
        // General Python keyword-argument constructor / classmethod factory law:
        // `Cls(field=val)` / `Cls.factory(field=val)` binds `ret.field = val` on unresolved
        // external calls (neutralized by linker if resolved to an internal body!).
        if fb.language == "python" {
            for (idx, atxt) in arg_texts.iter().enumerate() {
                if let Some((kw, _)) = atxt.split_once('=')
                    && let Some(&av) = arg_vars.get(idx)
                {
                    let k = kw.trim();
                    if is_simple_ident(k) {
                        let (sblk, slocal) = fb.emit(
                            MapleInst {
                                op: OP_STORE_KEY,
                                aux: 1,
                                dst: ret_var,
                                src1: 0,
                                src2: av,
                                imm: fnv1a_56(k.as_bytes()),
                            },
                            span,
                        );
                        fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
                        fb.var_dict_entries
                            .entry(ret_var)
                            .or_default()
                            .push((k.to_string(), av));
                    }
                }
            }
        }
        if is_ctor_call
            && fb.language == "java"
            && let Some(comps) = fb.file_ctx.java_record_components.get(&method_name)
        {
            for (cidx, comp_name) in comps.iter().enumerate() {
                if let Some(&av) = arg_vars.get(cidx) {
                    fb.emit(
                        MapleInst {
                            op: OP_STORE_KEY,
                            aux: 1,
                            dst: ret_var,
                            src1: 0,
                            src2: av,
                            imm: fnv1a_56(comp_name.as_bytes()),
                        },
                        span,
                    );
                    fb.var_dict_entries
                        .entry(ret_var)
                        .or_default()
                        .push((comp_name.clone(), av));
                }
            }
        }
    }
    if is_ctor_call && !arg_vars.is_empty() {
        let is_safe_java_process_builder = fb.language == "java"
            && method_name == "ProcessBuilder"
            && arg_texts.len() >= 2
            && arg_const_strs
                .first()
                .and_then(|o| o.as_deref())
                .or_else(|| {
                    arg_texts.first().and_then(|t| {
                        let tr = t.trim();
                        is_quoted_string_literal_text(tr).then(|| tr.trim_matches(['"', '\'']))
                    })
                })
                .is_some_and(|bin| !catalog::is_shell_binary(bin));
        let ctor_args: &[u16] = if is_safe_java_process_builder {
            &[]
        } else if is_sql_command_ctor(&method_lower) {
            &arg_vars[..1]
        } else {
            &arg_vars
        };
        for &av in ctor_args {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: ret_var,
                    src1: ret_var,
                    src2: av,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(ret_var, ret_var, av);
            if !fb.var_const_str.contains_key(&av) && !fb.var_const_int.contains_key(&av) {
                fb.record_derived_from(ret_var, av);
            }
        }
    }

    // Receiver getter/accessor (`wrapper.getTheValue()`, `wrapper.getParam("k")`): propagate
    // receiver's stored field taint (from constructor `this.val = param`) into `ret_var`
    // (stays clean if receiver is clean!).
    let all_args_const_or_empty = arg_vars
        .iter()
        .all(|av| fb.var_const_str.contains_key(av) || fb.var_const_int.contains_key(av));
    let mut emitted_getter_merge = false;
    if (method_lower.starts_with("get")
        || method_lower.starts_with("read")
        || method_lower.starts_with("fetch")
        || matches!(method_lower.as_str(), "param" | "value"))
        && arg_vars.len() <= 2
        && all_args_const_or_empty
        && let Some(rv) = receiver_var
        && recv_str.is_none_or(|r| !is_static_namespace_receiver(r))
    {
        let (sblk, slocal) = fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst: ret_var,
                src1: ret_var,
                src2: rv,
                imm: 0,
            },
            span,
        );
        fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
        emitted_getter_merge = true;
    }

    // Assembly INT8 unseen-API micro-classifier (`mnet`): runs ONLY for calls not matched by
    // deterministic `catalog.rs` tables, tagging all speculative `OP_SOURCE`/`OP_SINK`/`OP_MERGE`
    // instructions so `linker.rs` neutralizes them to `OP_NOP` if the call resolves internally!
    let mnet_role =
        if !is_local_closure_var && !is_ctor_call && !callee_raw.starts_with("__lambda_") {
            apply_mnet_speculative_inference(
                fb,
                cs_idx,
                &method_name,
                recv_str,
                recv_type_opt.as_deref(),
                receiver_var,
                &arg_vars,
                &arg_texts,
                &arg_const_strs,
                ret_var,
                span,
            )
        } else {
            None
        };

    // Sound-by-default receiver-chain propagation for unresolved external method calls
    // (guarded by boolean-predicate & numeric-reducer exclusions + neutralized to `OP_NOP` by
    // `linker.rs` whenever the call resolves to an internal workspace function!).
    let mnet_handled_ret = matches!(
        mnet_role,
        Some(
            mnet::InferredApiRole::Sanitize { .. }
                | mnet::InferredApiRole::GuardPredicate
                | mnet::InferredApiRole::SafeDeserXml
                | mnet::InferredApiRole::SourceHttp
                | mnet::InferredApiRole::SourceEnvFile
                | mnet::InferredApiRole::Propagator
        )
    );
    if !is_local_closure_var
        && !is_ctor_call
        && !emitted_getter_merge
        && !callee_raw.starts_with("__lambda_")
        && !mnet_handled_ret
        && !is_excluded_receiver_chain_method(&method_name, &method_lower)
        && let Some(rv) = receiver_var
        && recv_str.is_none_or(|r| !is_static_namespace_receiver(r))
        && !fb.has_may_unsafe(rv, effects::TS_FLAG_XML_PARSER)
        && !fb.has_must_safe(rv, effects::TS_FLAG_DESER_HARDENED)
    {
        let (sblk, slocal) = fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: ret_var,
                src1: rv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        if let Some(&flags) = fb.var_str_flags.get(&rv) {
            fb.var_str_flags.insert(ret_var, flags);
        }
        fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
    }

    // Polyglot high-precision `TS_MAYBE_NULL` producers (`CWE-476`, `rule_id = 22`):
    // - JS/TS `str.match(re)` / `arr.find(...)`
    // - PHP `->first()`, `->find(...)`, `selectOne(...)`
    // - Python `cursor.fetchone()`, `re.search(...)`, `re.match(...)`
    // - Rust `slice.first()`, `slice.last()`, `iter.next()`, `iter.find(...)`
    let is_polyglot_maybe_null = (matches!(fb.language, "javascript" | "typescript")
        && matches!(method_name.as_str(), "match" | "find")
        && arg_vars.len() == 1
        && receiver_var.is_some())
        || (matches!(fb.language, "php" | "php_only")
            && matches!(method_lower.as_str(), "first" | "find" | "selectone"))
        || (fb.language == "python"
            && (method_name == "fetchone"
                || matches!(callee_lower.as_str(), "re.search" | "re.match")))
        || (fb.language == "rust"
            && receiver_var.is_some()
            && matches!(
                method_name.as_str(),
                "first" | "last" | "next" | "find" | "strip_prefix" | "strip_suffix"
            ));
    if is_polyglot_maybe_null {
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_SET,
                dst: ret_var,
                src1: 0,
                src2: 0,
                imm: TS_MAYBE_NULL,
            },
            span,
        );
        fb.maybe_null_vars.insert(ret_var);
    }

    let receiver_source_call = receiver_var.and_then(|rv| fb.var_from_call.get(&rv).copied());

    fb.call_sites.push(PendingCallSite {
        inst_idx: 0,
        block_idx: blk as u16,
        callee_raw,
        receiver_name: receiver_opt,
        receiver_type: recv_type_opt,
        method_name,
        receiver_var,
        arg_vars: arg_vars.clone(),
        arg_kw_names,
        ret_var,
        arg_param_map,
        arg_sanitize_mask,
        ret_reaches_caller_ret: false,
        start_byte: span.0,
        end_byte: span.1,
        resolved_targets: Vec::new(),
        receiver_source_call,
        speculative_sink_insts: Vec::new(),
    });
    fb.call_locs.push((cs_idx, blk, local_off));
    fb.var_from_call.insert(ret_var, cs_idx);

    // Attach/dispatch higher-order callbacks (`JSONDecoder(object_hook=revive)`, `items.map(handler)`)
    ret_var = dispatch_higher_order_callbacks(
        fb,
        &callee_lower,
        &method_lower,
        receiver_var,
        &arg_vars,
        &arg_texts,
        ret_var,
        span,
    );

    ret_var
}

/// Outlined (`#[inline(never)]`) Java anonymous subclass capture & void-callback lifting
/// so `FnBuilder`'s large struct never inflates `lower_call_expr`'s recursive stack frame.
///
/// General compiler law:
/// - If the anonymous subclass body defines a void/side-effect callback method (no `return <expr>`
///   producing a value), lift that method into `nested_functions` with its captured parent locals
///   so any sink-dispatching caller analyzes the callback body with exact provenance.
/// - Otherwise, collect parent local variables referenced in `return <expr>` statements inside
///   anonymous subclass methods and merge them into `ret_var`.
#[inline(never)]
fn lower_java_anon_subclass_capture(
    fb: &mut FnBuilder<'_>,
    anon_body: NodeRef<'_, '_>,
    ret_var: u16,
    span: (u32, u32),
) {
    let mut methods = Vec::new();
    let mut astack = vec![anon_body];
    while let Some(cur) = astack.pop() {
        if is_function_node("java", cur) {
            if let Some((mname, mparams, Some(mbody))) = extract_function_parts("java", cur) {
                methods.push((cur, mname, mparams, mbody));
            }
            continue;
        }
        push_children_rev(&mut astack, cur);
    }

    // Collect parent locals returned by `return <expr>` statements anywhere in `anon_body`.
    let mut ret_cap_vars: Vec<u16> = Vec::new();
    let mut has_value_return = false;
    let mut rstack = vec![anon_body];
    while let Some(cur) = rstack.pop() {
        if is_return_node(cur) {
            let trimmed = node_text(cur).trim().trim_end_matches(';').trim();
            if trimmed != "return" {
                has_value_return = true;
            }
            for id in collect_free_identifiers_vec(cur) {
                let norm = normalize_var_name("java", &id);
                if let Some(&cv) = fb.var_ids.get(&norm)
                    && !ret_cap_vars.contains(&cv)
                {
                    ret_cap_vars.push(cv);
                }
            }
            continue;
        }
        push_children_rev(&mut rstack, cur);
    }

    if !has_value_return && methods.len() == 1 {
        let (mnode, _mname, mparams, mbody) = methods.into_iter().next().unwrap();
        let lname = format!("__anon_cb_{}_{}", fb.name, fb.nested_functions.len());
        let qualified = match fb.class_name {
            Some(ref c) => format!("{c}.{lname}"),
            None => lname.clone(),
        };
        let param_set: HashSet<String> = mparams
            .iter()
            .map(|(p, _)| normalize_var_name("java", p))
            .collect();
        let mut captured_names = Vec::new();
        for id in collect_free_identifiers_vec(mbody) {
            let norm = normalize_var_name("java", &id);
            if !param_set.contains(&norm)
                && fb.var_ids.contains_key(&norm)
                && !captured_names.contains(&norm)
            {
                captured_names.push(norm);
            }
        }
        let mut child_fb = FnBuilder::new(
            "",
            "java",
            fb.file_id,
            lname.clone(),
            qualified,
            fb.class_name.clone(),
            node_span(mnode),
            false,
            Vec::new(),
            fb.file_ctx,
        );
        child_fb.is_non_public = true;
        child_fb.var_types = fb.var_types.clone();
        child_fb.module_allowlists = fb.collect_named_allowlists();
        child_fb.module_regexes = fb.collect_named_regexes();
        child_fb.seed_params(&mparams, false);
        if !captured_names.is_empty() {
            seed_lifted_captures(
                &mut child_fb,
                mparams.len(),
                &captured_names,
                node_span(mnode),
            );
            fb.lifted_lambdas.insert(
                lname.clone(),
                LiftedLambdaInfo {
                    callee_name: lname.clone(),
                    explicit_params: mparams.len(),
                    captured_names,
                    escaped: false,
                    mutated_after_escape: false,
                },
            );
        }
        lower_stmt(&mut child_fb, mbody, 0);
        let (func, nested, direct) = child_fb.finish(0);
        fb.nested_functions.push(func);
        fb.nested_functions.extend(nested);
        fb.direct_findings.extend(direct);
        fb.tmp_lambda_fn.insert(ret_var, lname);
        return;
    }

    for cv in ret_cap_vars {
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst: ret_var,
                src1: ret_var,
                src2: cv,
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(ret_var, ret_var, cv);
    }
}

// -----------------------------------------------------------------------------
// Concrete Small-String, Base64, Ordered-List & Typestate Helpers
// -----------------------------------------------------------------------------

pub(super) fn resolve_const_int_node(fb: &FnBuilder<'_>, node: NodeRef<'_, '_>) -> Option<i64> {
    let t = node_text(node).trim();
    if let Some(n) = parse_int_or_bool_literal(node.kind(), t) {
        return Some(n);
    }
    if let Some(rest) = t.strip_prefix('-')
        && let Ok(n) = rest.trim().parse::<i64>()
    {
        return Some(-n);
    }
    if is_simple_ident(t.trim_start_matches('$')) {
        let norm = normalize_var_name(fb.language, t);
        if let Some(&v) = fb.var_ids.get(&norm) {
            return fb.var_const_int.get(&v).copied();
        }
    }
    None
}

pub(super) fn resolve_list_index(len: usize, idx: i64) -> Option<usize> {
    let resolved = if idx < 0 {
        (len as i64).checked_add(idx)?
    } else {
        idx
    };
    if resolved >= 0 && (resolved as usize) < len {
        Some(resolved as usize)
    } else {
        None
    }
}

pub(super) fn eval_const_str_index(s: &str, idx: i64) -> Option<String> {
    let chars: Vec<char> = s.chars().collect();
    let pos = resolve_list_index(chars.len(), idx)?;
    Some(chars[pos].to_string())
}

pub(super) fn eval_const_str_slice(s: &str, slice_txt: &str) -> Option<String> {
    let parts: Vec<&str> = slice_txt.split(':').collect();
    if parts.len() < 2 || parts.len() > 3 {
        return None;
    }
    if parts.len() == 3 && !parts[2].trim().is_empty() && parts[2].trim() != "1" {
        return None;
    }
    let chars: Vec<char> = s.chars().collect();
    let len = chars.len() as i64;
    let start = if parts[0].trim().is_empty() {
        0
    } else {
        let raw: i64 = parts[0].trim().parse().ok()?;
        let adj = if raw < 0 { len + raw } else { raw };
        adj.clamp(0, len) as usize
    };
    let end = if parts[1].trim().is_empty() {
        chars.len()
    } else {
        let raw: i64 = parts[1].trim().parse().ok()?;
        let adj = if raw < 0 { len + raw } else { raw };
        adj.clamp(0, len) as usize
    };
    if start > end {
        return Some(String::new());
    }
    Some(chars[start..end].iter().collect())
}

fn base64_encode_bytes(input: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(input.len().div_ceil(3) * 4);
    for chunk in input.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
        let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
        let n = (b0 << 16) | (b1 << 8) | b2;
        out.push(TABLE[((n >> 18) & 63) as usize] as char);
        out.push(TABLE[((n >> 12) & 63) as usize] as char);
        if chunk.len() > 1 {
            out.push(TABLE[((n >> 6) & 63) as usize] as char);
        } else {
            out.push('=');
        }
        if chunk.len() > 2 {
            out.push(TABLE[(n & 63) as usize] as char);
        } else {
            out.push('=');
        }
    }
    out
}

fn base64_decode_str(input: &str) -> Option<String> {
    let mut vals = Vec::with_capacity(input.len());
    for b in input.bytes() {
        if b.is_ascii_whitespace() || b == b'=' {
            continue;
        }
        let v = match b {
            b'A'..=b'Z' => b - b'A',
            b'a'..=b'z' => b - b'a' + 26,
            b'0'..=b'9' => b - b'0' + 52,
            b'+' | b'-' => 62,
            b'/' | b'_' => 63,
            _ => return None,
        };
        vals.push(v);
    }
    let mut bytes = Vec::with_capacity((vals.len() * 3) / 4);
    let mut i = 0;
    while i + 1 < vals.len() {
        let a = vals[i] as u32;
        let b = vals[i + 1] as u32;
        bytes.push(((a << 2) | (b >> 4)) as u8);
        if i + 2 < vals.len() {
            let c = vals[i + 2] as u32;
            bytes.push((((b & 0x0F) << 4) | (c >> 2)) as u8);
            if i + 3 < vals.len() {
                let d = vals[i + 3] as u32;
                bytes.push((((c & 0x03) << 6) | d) as u8);
            }
        }
        i += 4;
    }
    String::from_utf8(bytes).ok()
}

fn try_eval_const_string_call(
    fb: &mut FnBuilder<'_>,
    callee_lower: &str,
    method_lower: &str,
    recv_var: Option<u16>,
    arg_vars: &[u16],
    span: (u32, u32),
) -> Option<u16> {
    // 1. Free-function `len(s)` and C/C++ integer string parsers (`atoi`, `atol`, `std::stoi`)
    if method_lower == "len"
        && recv_var.is_none()
        && let Some(&a0) = arg_vars.first()
        && let Some(s) = fb.var_const_str.get(&a0)
    {
        return Some(fb.emit_const_int(s.chars().count() as i64, span));
    }
    if matches!(
        method_lower,
        "atoi" | "atol" | "atoll" | "stoi" | "stol" | "stoll"
    ) && let Some(&a0) = arg_vars.first()
        && let Some(s) = fb.var_const_str.get(&a0)
    {
        let trimmed = s.trim_start();
        let bytes = trimmed.as_bytes();
        let mut idx = 0usize;
        if idx < bytes.len() && matches!(bytes[idx], b'+' | b'-') {
            idx += 1;
        }
        let digit_start = idx;
        while idx < bytes.len() && bytes[idx].is_ascii_digit() {
            idx += 1;
        }
        if idx > digit_start
            && let Ok(v) = trimmed[..idx].parse::<i64>()
        {
            return Some(fb.emit_const_int(v, span));
        }
    }

    // 2. Base64 encode/decode on concrete string (`<= 128` bytes)
    if matches!(
        method_lower,
        "b64encode" | "encodebase64" | "base64_encode" | "encodetostring" | "btoa"
    ) && let Some(&a0) = arg_vars.first()
        && let Some(s) = fb.var_const_str.get(&a0).cloned()
        && s.len() <= 96
    {
        let encoded = base64_encode_bytes(s.as_bytes());
        return Some(fb.emit_const_str(&encoded, span));
    }
    if (matches!(
        method_lower,
        "b64decode" | "decodebase64" | "base64_decode" | "atob"
    ) || (method_lower == "decode" && callee_lower.contains("base64")))
        && let Some(&a0) = arg_vars.first()
        && let Some(s) = fb.var_const_str.get(&a0).cloned()
        && s.len() <= 172
        && let Some(decoded) = base64_decode_str(&s)
        && decoded.len() <= 128
    {
        return Some(fb.emit_const_str(&decoded, span));
    }
    // `new String(bytes)` on a concrete string/bytes var preserves concrete string value
    if method_lower == "string"
        && recv_var.is_none()
        && let Some(&a0) = arg_vars.first()
        && let Some(s) = fb.var_const_str.get(&a0).cloned()
        && s.len() <= 128
    {
        return Some(fb.emit_const_str(&s, span));
    }

    // 3. Methods on a concrete string receiver `s` (`<= 128` bytes)
    let rv = recv_var?;
    let s = fb.var_const_str.get(&rv).cloned()?;
    if s.len() > 128 {
        return None;
    }

    match method_lower {
        "charat" => {
            let idx = *fb.var_const_int.get(arg_vars.first()?)?;
            let ch = eval_const_str_index(&s, idx)?;
            Some(fb.emit_const_str(&ch, span))
        }
        "substring" | "slice" => {
            let chars: Vec<char> = s.chars().collect();
            let a = *fb.var_const_int.get(arg_vars.first()?)?;
            let start = if a < 0 {
                ((chars.len() as i64) + a).clamp(0, chars.len() as i64) as usize
            } else {
                (a as usize).min(chars.len())
            };
            let end = if let Some(&b_v) = arg_vars.get(1) {
                let b = *fb.var_const_int.get(&b_v)?;
                if b < 0 {
                    ((chars.len() as i64) + b).clamp(0, chars.len() as i64) as usize
                } else {
                    (b as usize).min(chars.len())
                }
            } else {
                chars.len()
            };
            if start <= end {
                let sub: String = chars[start..end].iter().collect();
                Some(fb.emit_const_str(&sub, span))
            } else {
                None
            }
        }
        "substr" => {
            let chars: Vec<char> = s.chars().collect();
            let a = *fb.var_const_int.get(arg_vars.first()?)?;
            let start = (a.max(0) as usize).min(chars.len());
            let count = if let Some(&len_v) = arg_vars.get(1) {
                (*fb.var_const_int.get(&len_v)?).max(0) as usize
            } else {
                chars.len().saturating_sub(start)
            };
            let end = (start + count).min(chars.len());
            let sub: String = chars[start..end].iter().collect();
            Some(fb.emit_const_str(&sub, span))
        }
        "len" | "length" => Some(fb.emit_const_int(s.chars().count() as i64, span)),
        "tolowercase" | "lower" | "to_lowercase" | "lowercase" => {
            Some(fb.emit_const_str(&s.to_lowercase(), span))
        }
        "touppercase" | "upper" | "to_uppercase" | "uppercase" => {
            Some(fb.emit_const_str(&s.to_uppercase(), span))
        }
        "trim" | "strip" | "trimspace" => Some(fb.emit_const_str(s.trim(), span)),
        "getbytes" | "encode" | "decode" | "tostring" | "to_string" => {
            Some(fb.emit_const_str(&s, span))
        }
        "replace" => {
            let old = fb.var_const_str.get(arg_vars.first()?)?.clone();
            let new = fb.var_const_str.get(arg_vars.get(1)?)?.clone();
            let out = s.replace(&old, &new);
            if out.len() <= 128 {
                Some(fb.emit_const_str(&out, span))
            } else {
                None
            }
        }
        "startswith" | "starts_with" => {
            let p = fb.var_const_str.get(arg_vars.first()?)?;
            Some(fb.emit_const_int(i64::from(s.starts_with(p.as_str())), span))
        }
        "endswith" | "ends_with" => {
            let p = fb.var_const_str.get(arg_vars.first()?)?;
            Some(fb.emit_const_int(i64::from(s.ends_with(p.as_str())), span))
        }
        "contains" => {
            let sub = fb.var_const_str.get(arg_vars.first()?)?;
            Some(fb.emit_const_int(i64::from(s.contains(sub.as_str())), span))
        }
        "indexof" | "find" => {
            let sub = fb.var_const_str.get(arg_vars.first()?)?;
            let pos = s.find(sub.as_str()).map(|i| i as i64).unwrap_or(-1);
            Some(fb.emit_const_int(pos, span))
        }
        _ => None,
    }
}

pub(super) fn is_non_local_cleartext_http(url: &str) -> bool {
    let lower = url.trim().to_ascii_lowercase();
    let Some(rest) = lower.strip_prefix("http://") else {
        return false;
    };
    let host = rest.split(['/', ':', '?', '#']).next().unwrap_or("").trim();
    !host.is_empty()
        && !matches!(
            host,
            "localhost" | "127.0.0.1" | "::1" | "[::1]" | "0.0.0.0"
        )
        && !host.ends_with(".local")
        && !host.ends_with(".localhost")
}

/// Case-insensitive + `DEFAULT`-section fallback lookup for Python `ConfigParser` against
/// statically loaded `.ini` / `.properties` files.
fn lookup_resource_property_ci<'a>(
    props: &'a HashMap<String, String>,
    sec_opt: Option<&str>,
    opt_k: &str,
) -> Option<&'a str> {
    if let Some(sec) = sec_opt {
        let exact = format!("{sec}.{opt_k}");
        if let Some(v) = props.get(&exact) {
            return Some(v.as_str());
        }
    }
    if let Some(v) = props.get(opt_k) {
        return Some(v.as_str());
    }
    let default_exact = format!("DEFAULT.{opt_k}");
    if let Some(v) = props.get(&default_exact) {
        return Some(v.as_str());
    }
    let opt_lower = opt_k.to_ascii_lowercase();
    if let Some(sec) = sec_opt {
        let sec_opt_lower = format!("{}.{opt_lower}", sec.to_ascii_lowercase());
        for (k, v) in props {
            if k.to_ascii_lowercase() == sec_opt_lower {
                return Some(v.as_str());
            }
        }
    }
    let default_lower = format!("default.{opt_lower}");
    for (k, v) in props {
        let kl = k.to_ascii_lowercase();
        if kl == opt_lower || kl == default_lower {
            return Some(v.as_str());
        }
    }
    None
}

/// Extracts a Python keyword argument string value such as `fallback='WidgetA'`.
fn extract_kwarg_const_str(
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
    fb: &FnBuilder<'_>,
    kw_name: &str,
) -> Option<String> {
    for (idx, txt) in arg_texts.iter().enumerate() {
        let t = txt.trim();
        if let Some((lhs, rhs)) = t.split_once('=')
            && lhs.trim() == kw_name
            && !rhs.starts_with('=')
        {
            let r = rhs.trim();
            if is_quoted_string_literal_text(r) {
                return Some(unquote_string(r));
            }
            if let Some(s) = arg_const_strs.get(idx).and_then(|o| o.clone()) {
                return Some(s);
            }
            let norm = normalize_var_name(fb.language, r);
            if let Some(&v) = fb.var_ids.get(&norm)
                && let Some(s) = fb.var_const_str.get(&v)
            {
                return Some(s.clone());
            }
        }
    }
    None
}

/// Detects regular expression patterns prone to catastrophic backtracking (ReDoS, CWE-1333),
/// such as nested quantifiers `(a+)+`, `(.*a){2,}`, `([a-z]+)*`, `(\w+)+`, or overlapping
/// alternation under repetition `(a|aa)+`, while avoiding false positives on delimiter-prefixed
/// repetitions like `^[a-z0-9]+(\.[a-z0-9]+)*$`.
pub(super) fn is_redos_pattern(pat: &str) -> bool {
    let trimmed = pat.trim();
    // Strip JS/Ruby `/.../flags` wrapper if present
    let body = if trimmed.starts_with('/') && trimmed.len() >= 2 {
        if let Some(last_slash) = trimmed[1..].rfind('/') {
            &trimmed[1..1 + last_slash]
        } else {
            trimmed
        }
    } else {
        trimmed
    };
    let bytes = body.as_bytes();
    #[derive(Clone, Debug)]
    struct GroupFrame {
        start: usize,
        has_unbounded_quant: bool,
        has_leading_delim: bool,
        saw_atom_before_quant: usize,
        has_pipe: bool,
    }
    let mut stack: Vec<GroupFrame> = Vec::new();
    let mut i = 0usize;
    let mut in_class = false;

    let parse_repeat_quant = |pos: usize| -> Option<(usize, bool)> {
        if pos >= bytes.len() {
            return None;
        }
        match bytes[pos] {
            b'+' | b'*' => Some((pos + 1, true)),
            b'{' => {
                let mut j = pos + 1;
                let mut min_s = String::new();
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    min_s.push(bytes[j] as char);
                    j += 1;
                }
                if min_s.is_empty() || j >= bytes.len() {
                    return None;
                }
                if bytes[j] == b'}' {
                    let m: usize = min_s.parse().unwrap_or(0);
                    return Some((j + 1, m >= 2));
                }
                if bytes[j] == b',' {
                    j += 1;
                    let mut max_s = String::new();
                    while j < bytes.len() && bytes[j].is_ascii_digit() {
                        max_s.push(bytes[j] as char);
                        j += 1;
                    }
                    if j < bytes.len() && bytes[j] == b'}' {
                        let is_rep = if max_s.is_empty() {
                            true
                        } else {
                            max_s.parse::<usize>().unwrap_or(0) >= 2
                        };
                        return Some((j + 1, is_rep));
                    }
                }
                None
            }
            _ => None,
        }
    };

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\\' && i + 1 < bytes.len() {
            let escaped = bytes[i + 1];
            if !in_class && let Some(top) = stack.last_mut() {
                if top.saw_atom_before_quant == 0
                    && !top.has_unbounded_quant
                    && matches!(escaped, b'.' | b'/' | b'-' | b'_' | b':' | b',' | b';')
                {
                    top.has_leading_delim = true;
                }
                top.saw_atom_before_quant += 1;
            }
            i += 2;
            continue;
        }
        if in_class {
            if b == b']' {
                in_class = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'[' => {
                in_class = true;
                if let Some(top) = stack.last_mut() {
                    top.saw_atom_before_quant += 1;
                }
                i += 1;
            }
            b'(' => {
                let mut next = i + 1;
                // Skip non-capturing `(?:` / lookahead `(?=` / `(?!`
                if next + 1 < bytes.len()
                    && bytes[next] == b'?'
                    && matches!(bytes[next + 1], b':' | b'=' | b'!')
                {
                    next += 2;
                }
                stack.push(GroupFrame {
                    start: next,
                    has_unbounded_quant: false,
                    has_leading_delim: false,
                    saw_atom_before_quant: 0,
                    has_pipe: false,
                });
                i = next;
            }
            b'|' => {
                if let Some(top) = stack.last_mut() {
                    top.has_pipe = true;
                }
                i += 1;
            }
            b')' => {
                let close_pos = i;
                i += 1;
                if let Some(frame) = stack.pop() {
                    let group_body = &body[frame.start..close_pos];
                    let has_outer_rep = parse_repeat_quant(i).is_some_and(|(_, rep)| rep);
                    if has_outer_rep {
                        if frame.has_unbounded_quant && !frame.has_leading_delim {
                            return true;
                        }
                        if frame.has_pipe {
                            let alts: Vec<&str> = group_body.split('|').collect();
                            for (ai, a) in alts.iter().enumerate() {
                                for b_alt in alts.iter().skip(ai + 1) {
                                    if !a.is_empty()
                                        && !b_alt.is_empty()
                                        && (a.starts_with(b_alt)
                                            || b_alt.starts_with(a)
                                            || a.contains(".*")
                                            || b_alt.contains(".*"))
                                    {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                    if let Some(parent) = stack.last_mut() {
                        if frame.has_unbounded_quant || has_outer_rep {
                            parent.has_unbounded_quant = true;
                        }
                        parent.saw_atom_before_quant += 1;
                    }
                }
            }
            b'+' | b'*' | b'{' => {
                if let Some((next_pos, is_rep)) = parse_repeat_quant(i) {
                    if is_rep && let Some(top) = stack.last_mut() {
                        top.has_unbounded_quant = true;
                    }
                    i = next_pos;
                } else {
                    i += 1;
                }
            }
            b'/' | b'-' | b':' | b',' | b';' => {
                if let Some(top) = stack.last_mut() {
                    if top.saw_atom_before_quant == 0 && !top.has_unbounded_quant {
                        top.has_leading_delim = true;
                    }
                    top.saw_atom_before_quant += 1;
                }
                i += 1;
            }
            b'^' | b'$' | b'?' => {
                i += 1;
            }
            _ => {
                if let Some(top) = stack.last_mut() {
                    top.saw_atom_before_quant += 1;
                }
                i += 1;
            }
        }
    }
    false
}

pub(super) fn is_safe_non_shell_argv(fb: &FnBuilder<'_>, argv_var: u16) -> bool {
    if let Some(items) = fb.var_list_items.get(&argv_var)
        && let Some(&first_elem) = items.first()
        && let Some(bin) = fb.var_const_str.get(&first_elem)
    {
        return !catalog::is_shell_binary(bin);
    }
    false
}

/// Extracts whether a function/method AST node carries non-public visibility (`private`, `protected`,
/// `fileprivate`, or C/C++ `static` internal linkage) so non-public methods are never treated as
/// uncalled public library API roots.
pub(super) fn extract_is_non_public(language: &str, node: NodeRef<'_, '_>) -> bool {
    let full = node_text(node);
    let header = full
        .split_once('{')
        .map(|(h, _)| h)
        .or_else(|| full.split_once(':').map(|(h, _)| h))
        .unwrap_or(full);
    let before_paren = header.split_once('(').map(|(h, _)| h).unwrap_or(header);
    let sig_line = before_paren
        .lines()
        .rev()
        .find(|l| {
            let t = l.trim();
            !t.is_empty() && !t.starts_with("//") && !t.starts_with('*') && !t.starts_with('#')
        })
        .unwrap_or(before_paren);
    let tokens: Vec<&str> = sig_line
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .filter(|t| !t.is_empty())
        .collect();
    match language {
        "php" | "php_only" | "java" | "csharp" | "typescript" | "javascript" | "kotlin"
        | "swift" => tokens
            .iter()
            .any(|t| matches!(*t, "private" | "protected" | "fileprivate")),
        "c" | "cpp" => tokens.first().is_some_and(|t| *t == "static"),
        _ => false,
    }
}

/// Extracts the keyword/named argument label from a call argument AST node (e.g. Python
/// `fail_silently=fail_silently` -> `Some("fail_silently")`, PHP 8 / Swift `name: val` -> `Some("name")`).
fn extract_call_arg_kw_name(language: &str, arg_node: NodeRef<'_, '_>) -> Option<String> {
    if !matches!(language, "python" | "php" | "php_only" | "kotlin" | "swift") {
        return None;
    }
    let raw = node_text(arg_node).trim();
    if raw.starts_with('*') || raw.starts_with('{') || raw.starts_with('[') || raw.starts_with('(')
    {
        return None;
    }
    let sep = if matches!(language, "php" | "php_only" | "swift") {
        ':'
    } else {
        '='
    };
    let (lhs, rhs) = raw.split_once(sep)?;
    if sep == '='
        && (rhs.starts_with('=') || lhs.ends_with(['!', '<', '>', ':', '+', '-', '*', '/']))
    {
        return None;
    }
    if sep == ':' && rhs.starts_with(':') {
        return None;
    }
    let kw = lhs.trim();
    (is_simple_ident(kw) && !matches!(kw, "true" | "false" | "null" | "None"))
        .then(|| kw.to_string())
}

/// Emits an algebraically re-based charset-stripped value derived from `pre_strip_var` with
/// exact surviving charset `remaining_stripped.complement()`. Used when a chained replacement
/// re-introduces previously stripped bytes or uses a dynamic replacement string so prior
/// `OP_SANITIZE` clears and `OP_CHARSET_INTERSECT` masks are NEVER unsoundly inherited!
fn emit_rebased_charset_strip(
    fb: &mut FnBuilder<'_>,
    pre_strip_var: u16,
    remaining_stripped: MapleCharSet128,
    extra_repl_var: Option<u16>,
    span: (u32, u32),
) -> u16 {
    if remaining_stripped.is_empty() {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: pre_strip_var,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, pre_strip_var);
        fb.var_stripped_chars.remove(&dst);
        fb.var_pre_strip_var.remove(&dst);
        if let Some(rv) = extra_repl_var {
            let merged = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: MERGE_STR_CONCAT,
                    dst: merged,
                    src1: dst,
                    src2: rv,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(merged, dst, rv);
            fb.var_stripped_chars.remove(&merged);
            fb.var_pre_strip_var.remove(&merged);
            return merged;
        }
        return dst;
    }

    let surviving_cs = remaining_stripped.complement();
    let mask_idx = fb.intern_charset_mask(surviving_cs);
    let narrowed = fb.alloc_tmp();
    fb.emit(
        MapleInst {
            op: OP_CHARSET_INTERSECT,
            aux: 0,
            dst: narrowed,
            src1: pre_strip_var,
            src2: 0,
            imm: mask_idx,
        },
        span,
    );
    fb.emit_copy_metadata(narrowed, pre_strip_var);
    fb.var_stripped_chars.insert(narrowed, remaining_stripped);
    fb.var_pre_strip_var.insert(narrowed, pre_strip_var);

    let mut clear_mask = charset::hazards_cleared_by_charset(surviving_cs);
    if remaining_stripped.contains_byte(b'<')
        && remaining_stripped.contains_byte(b'>')
        && remaining_stripped.contains_byte(b'"')
    {
        clear_mask |= HAZ_XSS;
    }
    if clear_mask != 0 {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst,
                src1: narrowed,
                src2: 0,
                imm: clear_mask,
            },
            span,
        );
        fb.emit_copy_metadata(dst, narrowed);
        let prev = fb
            .var_sanitize_mask
            .get(&pre_strip_var)
            .copied()
            .unwrap_or(0);
        fb.var_sanitize_mask.insert(dst, prev | clear_mask);
        return dst;
    }
    narrowed
}

/// Returns the replacement charset with `&` exempted ONLY for genuine HTML entity literals
/// (`&amp;`, `&lt;`, `&gt;`, `&quot;`, `&#39;`, etc. — NOT arbitrary `"&"`).
fn effective_replacement_charset(repl: &str) -> MapleCharSet128 {
    let repl_bytes = charset::unescape_literal_bytes(repl);
    let repl_cs = MapleCharSet128::from_bytes(&repl_bytes);
    if repl.starts_with('&') && repl.ends_with(';') && repl.len() >= 3 {
        repl_cs.difference(MapleCharSet128::EMPTY.with_byte(b'&'))
    } else {
        repl_cs
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn try_lower_charset_strip_call(
    fb: &mut FnBuilder<'_>,
    callee_lower: &str,
    method_lower: &str,
    recv_var: Option<u16>,
    arg_vars: &[u16],
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
    span: (u32, u32),
) -> Option<u16> {
    // 1. JS/TS regex-based HTML entity escape: `s.replace(/[&<>"']/g, ...)` / `s.replace(/[<>]/g, ...)`
    //    Route JS/TS `.replace()` through `charset_for_regex_strip_for_lang(..., require_global_slash = true)`
    //    so single-match `.replace(/[<>]/, "")` without `/g` is REJECTED!
    if method_lower == "replace"
        && arg_vars.len() >= 2
        && let Some(input_var) = recv_var
        && let Some(raw0) = arg_texts.first().map(|s| s.trim())
        && raw0.starts_with('/')
        && let Some(cs) = charset::charset_for_regex_strip_for_lang(raw0, fb.language, true)
    {
        let prev_stripped = fb
            .var_stripped_chars
            .get(&input_var)
            .copied()
            .unwrap_or(MapleCharSet128::EMPTY);
        let pre = fb
            .var_pre_strip_var
            .get(&input_var)
            .copied()
            .unwrap_or(input_var);
        let repl_opt = arg_const_strs.get(1).and_then(|o| o.as_deref());
        let repl_is_const_safe = repl_opt.is_some_and(|r| {
            let repl_bytes = charset::unescape_literal_bytes(r);
            MapleCharSet128::from_bytes(&repl_bytes)
                .difference(cs)
                .is_empty()
        });
        let eff_repl_cs = repl_opt.map(effective_replacement_charset);
        let reintroduces_prior =
            eff_repl_cs.is_some_and(|rcs| !prev_stripped.intersect(rcs).is_empty());
        // For callback replacements like `.replace(/[&<>"']/g, m => entityMap[m])`:
        // if the stripped set removes `<`, `>`, `"`, `'` (HTML escape), clear `HAZ_XSS`!
        let removed = cs.complement();
        let is_html_entity_regex = removed.contains_byte(b'<') && removed.contains_byte(b'>');
        if repl_opt.is_none() && !is_html_entity_regex && !prev_stripped.is_empty() {
            return Some(emit_rebased_charset_strip(
                fb,
                pre,
                MapleCharSet128::EMPTY,
                arg_vars.get(1).copied(),
                span,
            ));
        }
        if reintroduces_prior {
            let rcs = eff_repl_cs.unwrap_or(MapleCharSet128::EMPTY);
            let added = if repl_is_const_safe {
                cs.complement()
            } else {
                MapleCharSet128::EMPTY
            };
            let remaining = prev_stripped.difference(rcs).union(added);
            return Some(emit_rebased_charset_strip(fb, pre, remaining, None, span));
        }
        if repl_is_const_safe || is_html_entity_regex {
            let eff_cs = if is_html_entity_regex && !repl_is_const_safe {
                MapleCharSet128::after_html_escape()
            } else {
                cs
            };
            let mask_idx = fb.intern_charset_mask(eff_cs);
            let narrowed = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_INTERSECT,
                    aux: 0,
                    dst: narrowed,
                    src1: input_var,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
            fb.emit_copy_metadata(narrowed, input_var);
            let cum_stripped = prev_stripped.union(eff_cs.complement());
            fb.var_stripped_chars.insert(narrowed, cum_stripped);
            fb.var_pre_strip_var.insert(narrowed, pre);
            let mut clear_mask = charset::hazards_cleared_by_charset(cum_stripped.complement());
            if is_html_entity_regex {
                clear_mask |= HAZ_XSS;
            }
            if clear_mask != 0 {
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst,
                        src1: narrowed,
                        src2: 0,
                        imm: clear_mask,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, narrowed);
                let prev = fb.var_sanitize_mask.get(&input_var).copied().unwrap_or(0);
                fb.var_sanitize_mask.insert(dst, prev | clear_mask);
                return Some(dst);
            }
            return Some(narrowed);
        }
    }

    // 1b. Symbolic delimiter-doubling escape: `str_replace(D, D . D, $x)` / `x.replace(D, D + D)`
    //     where `D` is a clean delimiter expression (e.g. `$this->escapeChar`).
    let sym_replace_parts = if matches!(method_lower, "str_replace") && arg_vars.len() >= 3 {
        Some((arg_vars[2], arg_texts[0].trim(), arg_texts[1].trim()))
    } else if matches!(callee_lower, "strings.replaceall" | "strings.replace")
        && arg_vars.len() >= 3
    {
        Some((arg_vars[0], arg_texts[1].trim(), arg_texts[2].trim()))
    } else if matches!(method_lower, "replace" | "replaceall" | "gsub") && arg_vars.len() >= 2 {
        recv_var.map(|rv| (rv, arg_texts[0].trim(), arg_texts[1].trim()))
    } else {
        None
    };
    if let Some((subj_var, delim_txt, repl_txt)) = sym_replace_parts
        && !delim_txt.is_empty()
        && !is_quoted_string_literal_text(delim_txt)
        && !delim_txt.contains(['(', ')', ' ', '\t', '\n'])
    {
        let compact_repl: String = repl_txt
            .chars()
            .filter(|c| !c.is_ascii_whitespace())
            .collect();
        let doubled_dot = format!("{delim_txt}.{delim_txt}");
        let doubled_plus = format!("{delim_txt}+{delim_txt}");
        if compact_repl == doubled_dot || compact_repl == doubled_plus {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: subj_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, subj_var);
            fb.var_escaped_delim
                .insert(dst, EscapedDelim::Symbolic(delim_txt.to_string()));
            return Some(dst);
        }
    }

    // PHP `preg_replace($pattern, $replacement, $subject[, $limit])`:
    // Sound charset stripping ONLY when `arg_vars.len() == 3` (or 4th arg is constant `-1`),
    // `arg 0` is a constant char-class strip regex, and `arg 1` is a constant with NO backrefs
    // (`\0`..`\9`, `$0`..`$9`, `${...}`) whose unescaped bytes are ⊆ surviving charset!
    if matches!(fb.language, "php" | "php_only")
        && callee_lower.trim_start_matches('\\') == "preg_replace"
        && arg_vars.len() >= 3
    {
        let input_var = arg_vars[2];
        let prev_stripped = fb
            .var_stripped_chars
            .get(&input_var)
            .copied()
            .unwrap_or(MapleCharSet128::EMPTY);
        let pre = fb
            .var_pre_strip_var
            .get(&input_var)
            .copied()
            .unwrap_or(input_var);
        let unbounded_limit = arg_vars.len() == 3
            || (arg_vars.len() >= 4 && fb.var_const_int.get(&arg_vars[3]) == Some(&-1));
        if unbounded_limit
            && let Some(pat) = arg_const_strs[0].as_deref()
            && let Some(repl) = arg_const_strs[1].as_deref()
            && !php_preg_replacement_has_backref(repl)
            && let Some(cs) = charset::charset_for_regex_strip_for_lang(pat, fb.language, false)
        {
            let repl_bytes = charset::unescape_literal_bytes(repl);
            let repl_cs = MapleCharSet128::from_bytes(&repl_bytes);
            if repl_cs.difference(cs).is_empty() {
                let eff_repl_cs = effective_replacement_charset(repl);
                if !prev_stripped.intersect(eff_repl_cs).is_empty() {
                    let remaining = prev_stripped.difference(eff_repl_cs).union(cs.complement());
                    return Some(emit_rebased_charset_strip(fb, pre, remaining, None, span));
                }
                let mask_idx = fb.intern_charset_mask(cs);
                let narrowed = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_CHARSET_INTERSECT,
                        aux: 0,
                        dst: narrowed,
                        src1: input_var,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
                fb.emit_copy_metadata(narrowed, input_var);
                let cum_stripped = prev_stripped.union(cs.complement());
                fb.var_stripped_chars.insert(narrowed, cum_stripped);
                fb.var_pre_strip_var.insert(narrowed, pre);
                let clear_mask = charset::hazards_cleared_by_charset(cum_stripped.complement());
                if clear_mask != 0 {
                    let dst = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_SANITIZE,
                            aux: 0,
                            dst,
                            src1: narrowed,
                            src2: 0,
                            imm: clear_mask,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(dst, narrowed);
                    let prev = fb.var_sanitize_mask.get(&input_var).copied().unwrap_or(0);
                    fb.var_sanitize_mask.insert(dst, prev | clear_mask);
                    return Some(dst);
                }
                return Some(narrowed);
            }
        }
        // If input had prior stripped chars and `preg_replace` uses dynamic/backref/re-introducing
        // replacement, re-base from `pre` so prior clears cannot leak!
        if !prev_stripped.is_empty() {
            if let Some(repl) = arg_const_strs[1].as_deref()
                && !php_preg_replacement_has_backref(repl)
            {
                let eff_repl_cs = effective_replacement_charset(repl);
                if !prev_stripped.intersect(eff_repl_cs).is_empty() {
                    let remaining = prev_stripped.difference(eff_repl_cs);
                    return Some(emit_rebased_charset_strip(fb, pre, remaining, None, span));
                }
            } else {
                return Some(emit_rebased_charset_strip(
                    fb,
                    pre,
                    MapleCharSet128::EMPTY,
                    Some(arg_vars[1]),
                    span,
                ));
            }
        }
        return None;
    }

    // 1a. Kotlin `s.replace(Regex("..."), repl)` / `s.replace(Regex("""..."""), repl)`:
    //     Kotlin's `String.replace(Regex, String)` replaces ALL matches globally. Strictly require
    //     a single-arg `Regex(lit)` with a proven quoted literal (rejecting `RegexOption.*` or
    //     dynamic patterns) and decode escapes via `unquote_regex_literal_for_lang("kotlin", ...)`.
    let kotlin_inline_regex_pat: Option<String> = if fb.language == "kotlin"
        && method_lower == "replace"
        && arg_vars.len() >= 2
        && let Some(raw0) = arg_texts.first().map(|s| s.trim())
        && let Some(inner) = raw0
            .strip_prefix("Regex(")
            .and_then(|s| s.strip_suffix(')'))
    {
        let inner_t = inner.trim();
        is_quoted_string_literal_text(inner_t)
            .then(|| unquote_regex_literal_for_lang("kotlin", inner_t))
    } else {
        None
    };

    let (input_var, pat_opt, repl_opt, repl_var_opt, is_regex) = if callee_lower == "re.sub"
        && arg_vars.len() >= 3
    {
        (
            arg_vars[2],
            arg_const_strs[0].as_deref(),
            arg_const_strs[1].as_deref(),
            Some(arg_vars[1]),
            true,
        )
    } else if method_lower == "str_replace" && arg_vars.len() >= 3 {
        (
            arg_vars[2],
            arg_const_strs[0].as_deref(),
            arg_const_strs[1].as_deref(),
            Some(arg_vars[1]),
            false,
        )
    } else if matches!(callee_lower, "strings.replaceall" | "strings.replace")
        && arg_vars.len() >= 3
    {
        (
            arg_vars[0],
            arg_const_strs[1].as_deref(),
            arg_const_strs[2].as_deref(),
            Some(arg_vars[2]),
            false,
        )
    } else if matches!(method_lower, "replaceall" | "gsub") && arg_vars.len() >= 2 {
        (
            recv_var?,
            arg_const_strs[0].as_deref(),
            arg_const_strs[1].as_deref(),
            Some(arg_vars[1]),
            true,
        )
    } else if method_lower == "replace" && arg_vars.len() >= 2 && kotlin_inline_regex_pat.is_some()
    {
        (
            recv_var?,
            kotlin_inline_regex_pat.as_deref(),
            arg_const_strs[1].as_deref(),
            Some(arg_vars[1]),
            true,
        )
    } else if method_lower == "replace"
        && arg_vars.len() >= 2
        && matches!(fb.language, "javascript" | "typescript")
        && arg_texts.first().is_some_and(|t| t.trim().starts_with('/'))
    {
        (
            recv_var?,
            arg_texts.first().map(|s| s.trim()),
            arg_const_strs[1].as_deref(),
            Some(arg_vars[1]),
            true,
        )
    } else if method_lower == "replace" && arg_vars.len() >= 2 {
        (
            recv_var?,
            arg_const_strs[0].as_deref(),
            arg_const_strs[1].as_deref(),
            Some(arg_vars[1]),
            false,
        )
    } else {
        return None;
    };

    let prev_stripped = fb
        .var_stripped_chars
        .get(&input_var)
        .copied()
        .unwrap_or(MapleCharSet128::EMPTY);
    let pre = fb
        .var_pre_strip_var
        .get(&input_var)
        .copied()
        .unwrap_or(input_var);

    // Dynamic / non-literal replacement on a previously stripped variable: conservatively
    // re-base from `pre` (with `remaining_stripped = EMPTY` and merging `repl_var`) so prior
    // `OP_SANITIZE` clears and `var_stripped_chars` are NEVER carried over!
    let Some(repl) = repl_opt else {
        if !prev_stripped.is_empty() {
            return Some(emit_rebased_charset_strip(
                fb,
                pre,
                MapleCharSet128::EMPTY,
                repl_var_opt,
                span,
            ));
        }
        return None;
    };

    let repl_bytes = charset::unescape_literal_bytes(repl);
    let repl_cs = MapleCharSet128::from_bytes(&repl_bytes);
    let eff_repl_cs = effective_replacement_charset(repl);

    // 2. Concrete delimiter-doubling & backslash-quote escaping:
    //    `replace("'", "''")`, `replace('"', '""')`, `replace(/"/g, '""')`, `replace('`', '``')`,
    //    `replace("]", "]]")`, `replace("'", "\\'")`, `replace('"', '\\"')`, `replace('`', '\\`')`.
    //    For JS/TS regex literals `/X/g`, STRICTLY require the `/g` flag (rejecting `/X/` without `g`)!
    if let Some(pat) = pat_opt {
        let unwrapped_single_regex_byte: Option<u8> = if is_regex
            && matches!(fb.language, "javascript" | "typescript")
            && pat.starts_with('/')
            && let Some(last_slash) = pat.rfind('/')
            && last_slash > 0
        {
            let flags = &pat[last_slash + 1..];
            let body = &pat[1..last_slash];
            if flags.contains('g') && !flags.contains('x') {
                let bb = body.as_bytes();
                if bb.len() == 1 {
                    Some(bb[0])
                } else if bb.len() == 2 && bb[0] == b'\\' {
                    Some(bb[1])
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        };
        let single_pat_byte: Option<u8> = if !is_regex && pat.len() == 1 {
            Some(pat.as_bytes()[0])
        } else {
            unwrapped_single_regex_byte
        };
        let is_concrete_delim_escape = single_pat_byte.is_some_and(|pb| {
            matches!(pb, b'\'' | b'"' | b'`' | b']')
                && (repl_bytes == [pb, pb]
                    || (matches!(pb, b'\'' | b'"' | b'`') && repl_bytes == [b'\\', pb]))
        });
        if is_concrete_delim_escape && let Some(escaped_byte) = single_pat_byte {
            let cs =
                MapleCharSet128::ALL.difference(MapleCharSet128::EMPTY.with_byte(escaped_byte));
            let mask_idx = fb.intern_charset_mask(cs);
            let narrowed = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_INTERSECT,
                    aux: 0,
                    dst: narrowed,
                    src1: input_var,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
            fb.emit_copy_metadata(narrowed, input_var);
            fb.var_stripped_chars
                .insert(narrowed, prev_stripped.with_byte(escaped_byte));
            fb.var_pre_strip_var.insert(narrowed, pre);
            fb.var_escaped_delim
                .insert(narrowed, EscapedDelim::Byte(escaped_byte));
            return Some(narrowed);
        }

        // 3. Chained HTML entity escape step: `.replace("&", "&amp;")` or `.replace(/&/g, "&amp;")`
        //    preserves prior stripped set without triggering false re-basing on `&`.
        if single_pat_byte == Some(b'&') && repl == "&amp;" {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: input_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, input_var);
            fb.var_stripped_chars
                .insert(dst, prev_stripped.with_byte(b'&'));
            fb.var_pre_strip_var.insert(dst, pre);
            return Some(dst);
        }
    }

    // 4. General single-byte / char-class regex stripping + exact algebraic re-basing on
    //    any replacement that re-introduces previously stripped bytes (even for arbitrary/dynamic `pat`)!
    let cs_now_opt = pat_opt.and_then(|pat| {
        if is_regex {
            let req_global = matches!(fb.language, "javascript" | "typescript" | "ruby")
                && matches!(method_lower, "replace" | "sub");
            charset::charset_for_regex_strip_for_lang(pat, fb.language, req_global).or_else(|| {
                // JS/TS single-literal-char global regex: `.replace(/</g, "&lt;")`, `.replace(/>/g, "&gt;")`
                if matches!(fb.language, "javascript" | "typescript")
                    && pat.starts_with('/')
                    && let Some(last_slash) = pat.rfind('/')
                    && last_slash > 0
                {
                    let flags = &pat[last_slash + 1..];
                    let body = &pat[1..last_slash];
                    if (!req_global || flags.contains('g')) && !flags.contains('x') {
                        let bb = body.as_bytes();
                        let lit_b = if bb.len() == 1
                            && !matches!(bb[0], b'.' | b'^' | b'$' | b'*' | b'+' | b'?' | b'|')
                        {
                            Some(bb[0])
                        } else if bb.len() == 2 && bb[0] == b'\\' && !bb[1].is_ascii_alphanumeric()
                        {
                            Some(bb[1])
                        } else {
                            None
                        };
                        if let Some(b) = lit_b {
                            let mut rem = MapleCharSet128::EMPTY.with_byte(b);
                            if flags.contains('i') && b.is_ascii_alphabetic() {
                                rem = rem.with_byte(b ^ 0x20);
                            }
                            return Some(MapleCharSet128::ALL.difference(rem));
                        }
                    }
                }
                (!req_global)
                    .then(|| charset::charset_for_removed_substring(pat))
                    .flatten()
            })
        } else {
            charset::charset_for_removed_substring(pat)
        }
    });
    let removed_now = match cs_now_opt {
        Some(cs) if repl_cs.difference(cs).is_empty() => cs.complement(),
        _ => MapleCharSet128::EMPTY,
    };

    if !prev_stripped.intersect(eff_repl_cs).is_empty() {
        let remaining_stripped = prev_stripped.difference(eff_repl_cs).union(removed_now);
        return Some(emit_rebased_charset_strip(
            fb,
            pre,
            remaining_stripped,
            None,
            span,
        ));
    }

    if removed_now.is_empty() {
        return None;
    }

    let cs = removed_now.complement();
    let mask_idx = fb.intern_charset_mask(cs);
    let narrowed = fb.alloc_tmp();
    fb.emit(
        MapleInst {
            op: OP_CHARSET_INTERSECT,
            aux: 0,
            dst: narrowed,
            src1: input_var,
            src2: 0,
            imm: mask_idx,
        },
        span,
    );
    fb.emit_copy_metadata(narrowed, input_var);

    // Track cumulative stripped bytes across chained `.replace("\r", "").replace("\n", "")` and
    // `.replace("<", "&lt;").replace(">", "&gt;").replace("\"", "&quot;")`!
    let cum_stripped = prev_stripped.union(removed_now);
    fb.var_stripped_chars.insert(narrowed, cum_stripped);
    fb.var_pre_strip_var.insert(narrowed, pre);

    let mut clear_mask = charset::hazards_cleared_by_charset(cum_stripped.complement());
    if cum_stripped.contains_byte(b'<')
        && cum_stripped.contains_byte(b'>')
        && cum_stripped.contains_byte(b'"')
    {
        clear_mask |= HAZ_XSS;
    }
    if clear_mask != 0 {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst,
                src1: narrowed,
                src2: 0,
                imm: clear_mask,
            },
            span,
        );
        fb.emit_copy_metadata(dst, narrowed);
        let prev = fb.var_sanitize_mask.get(&input_var).copied().unwrap_or(0);
        fb.var_sanitize_mask.insert(dst, prev | clear_mask);
        return Some(dst);
    }

    Some(narrowed)
}

pub(super) fn lower_taint_preserving_transformer(
    fb: &mut FnBuilder<'_>,
    method_lower: &str,
    recv_str: Option<&str>,
    recv_expr_var: Option<u16>,
    arg_vars: &[u16],
    arg_const_strs: &[Option<String>],
    span: (u32, u32),
) -> u16 {
    // Resolve receiver variable (skip static namespaces like `URLDecoder`, `String`, `fmt`, `os.path`)
    let recv_val = if let Some(rv) = recv_expr_var {
        Some(rv)
    } else if let Some(r) = recv_str {
        if let Some(mask) = catalog::classify_source_expr(fb.language, r) {
            let tmp = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: tmp,
                    src1: 0,
                    src2: 0,
                    imm: mask,
                },
                span,
            );
            Some(tmp)
        } else if is_static_namespace_receiver(r) {
            None
        } else if is_quoted_string_literal_text(r) {
            Some(fb.emit_const_str(&unquote_string(r), span))
        } else if let Some((obj_t, field_n)) = decompose_field_lhs(r) {
            if is_static_namespace_receiver(&obj_t) {
                None
            } else {
                let obj_v = fb.get_or_alloc_var(&obj_t);
                let tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_LOAD_KEY,
                        aux: 1,
                        dst: tmp,
                        src1: obj_v,
                        src2: 0,
                        imm: fnv1a_56(field_n.as_bytes()),
                    },
                    span,
                );
                Some(tmp)
            }
        } else if is_simple_ident(r.trim_start_matches('$')) {
            Some(fb.get_or_alloc_var(r))
        } else {
            None
        }
    } else {
        None
    };

    // IR-native list/array string join:
    // - `parts.join(sep)` (JS/TS/Ruby) / `parts.joinToString(sep)` (Kotlin)
    // - `sep.join(parts)` (Python)
    // - `strings.Join(parts, sep)` (Go)
    // - `String.join(sep, parts)` / `string.Join(sep, parts)` (Java/C#)
    // - `implode(sep, parts)` / `implode(parts)` (PHP)
    // Emits standard `OP_MERGE { aux: MERGE_STR_CONCAT }` directly into `fb` so
    // `value_graph::eval_symbolic_string` handles joined lists automatically with zero shadow maps.
    let recv_lower_trim = recv_str.map(|r| r.trim().to_ascii_lowercase());
    let is_path_join = matches!(
        recv_lower_trim.as_deref(),
        Some("os.path" | "path" | "filepath")
    );
    if matches!(method_lower, "join" | "jointostring" | "implode") && !is_path_join {
        let join_plan: Option<(Vec<u16>, Option<u16>)> = if let Some(rv) = recv_val
            && let Some(items) = fb.var_list_items.get(&rv).cloned()
            && !items.is_empty()
        {
            let sep_opt = arg_vars.first().copied().or_else(|| match fb.language {
                "javascript" | "typescript" => Some(fb.emit_const_str(",", span)),
                "kotlin" => Some(fb.emit_const_str(", ", span)),
                _ => None,
            });
            Some((items, sep_opt))
        } else if method_lower == "join"
            && arg_vars.len() == 1
            && let Some(rv) = recv_val
            && !matches!(
                recv_lower_trim.as_deref(),
                Some("strings" | "string" | "system.string")
            )
            && let Some(items) = fb.var_list_items.get(&arg_vars[0]).cloned()
            && !items.is_empty()
        {
            Some((items, Some(rv)))
        } else if arg_vars.len() >= 2
            && let Some(items) = fb.var_list_items.get(&arg_vars[0]).cloned()
            && !items.is_empty()
        {
            Some((items, Some(arg_vars[1])))
        } else if arg_vars.len() >= 2
            && let Some(items) = fb.var_list_items.get(&arg_vars[1]).cloned()
            && !items.is_empty()
        {
            Some((items, Some(arg_vars[0])))
        } else if method_lower == "implode"
            && arg_vars.len() == 1
            && let Some(items) = fb.var_list_items.get(&arg_vars[0]).cloned()
            && !items.is_empty()
        {
            Some((items, None))
        } else {
            None
        };

        if let Some((items, sep_var)) = join_plan {
            let eff_sep =
                sep_var.filter(|sv| !fb.var_const_str.get(sv).is_some_and(|s| s.is_empty()));
            if items.len() == 1 {
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst,
                        src1: items[0],
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, items[0]);
                return dst;
            }
            let mut joined_acc = items[0];
            for &item_v in &items[1..] {
                if let Some(sv) = eff_sep {
                    let tmp = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_MERGE,
                            aux: MERGE_STR_CONCAT,
                            dst: tmp,
                            src1: joined_acc,
                            src2: sv,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_merge_metadata(tmp, joined_acc, sv);
                    joined_acc = tmp;
                }
                let tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: tmp,
                        src1: joined_acc,
                        src2: item_v,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(tmp, joined_acc, item_v);
                joined_acc = tmp;
            }
            return joined_acc;
        }
    }

    // Chained StringBuilder/StringBuffer `.append(x)` also mutates the root builder variable!
    if method_lower == "append"
        && let (Some(r), Some(&av0)) = (recv_str, arg_vars.first())
    {
        let root_ident = r.split(['.', '(', '[']).next().unwrap_or("").trim();
        let norm_root = normalize_var_name(fb.language, root_ident);
        if let Some(&root_var) = fb.var_ids.get(&norm_root) {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: MERGE_STR_CONCAT,
                    dst: root_var,
                    src1: root_var,
                    src2: av0,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(root_var, root_var, av0);
        }
    }

    // Format string from receiver (`"...{}".format(x)`) or first arg (`fmt.Sprintf("...%s", x)`, `format!("...{}", x)`)
    let recv_const_fmt = recv_val.and_then(|v| fb.var_const_str.get(&v).cloned());
    let arg0_const_fmt = arg_const_strs.first().and_then(|o| o.clone());

    let (mut acc, start_idx) = if let Some(rv) = recv_val {
        (rv, 0)
    } else if let Some(&first) = arg_vars.first() {
        (first, 1)
    } else {
        return fb.emit_unknown_clean(span);
    };
    let primary_var = acc;

    // Preserve call origin & sanitize mask for 0-arg or fallback unwrappers (`x.trim()`, `load(x).unwrap_or_default()`)
    let orig_call = fb.var_from_call.get(&acc).copied();
    let orig_san = fb.var_sanitize_mask.get(&acc).copied();

    // Substring/prefix/encoding-preserving unary receiver methods (`s.take(200)`, `s.substring(0, n)`,
    // `s.unicode_normalize(:nfc)`, `s.force_encoding("UTF-8")`): output alphabet is a subset of
    // `recv_val`'s alphabet, so emit `OP_COPY` directly to preserve `OP_CHARSET_INTERSECT` & sanitize state!
    let is_subset_slice_method = recv_val.is_some()
        && matches!(
            method_lower,
            "take"
                | "drop"
                | "substring"
                | "substr"
                | "slice"
                | "unicode_normalize"
                | "force_encoding"
                | "chomp"
                | "chop"
                | "strip"
                | "lstrip"
                | "rstrip"
                | "squeeze"
                | "scrub"
                | "getbytes"
        );

    if arg_vars.len() <= start_idx || is_subset_slice_method {
        // Unary transformer (e.g. `x.trim()`, `String(data)`, `load(x).unwrap_or_default()`, `x.decode()`):
        // emit `OP_COPY` preserving all metadata including `var_from_call` and `var_str_flags`,
        // and link `derived_from` so `new URL(String(data)).hostname` tracks back to `data`.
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
        fb.record_derived_from(dst, primary_var);
        return dst;
    }

    // Python `'{0[key]}'.format(dict_var)` / `'{[key]}'.format(dict_var)` key-sensitive lookup:
    // extract `(arg_idx, key)` pairs from subscript placeholders and emit `OP_LOAD_KEY`!
    let mut format_subscript_vars: Vec<u16> = Vec::new();
    let mut subscripted_arg_indices: HashSet<usize> = HashSet::new();
    if fb.language == "python"
        && method_lower == "format"
        && let Some(ref fs) = recv_const_fmt
        && fs.contains('[')
    {
        let mut rest = fs.as_str();
        let mut auto_idx = 0usize;
        while let Some(open) = rest.find('{') {
            let after_open = &rest[open + 1..];
            if let Some(stripped) = after_open.strip_prefix('{') {
                rest = stripped;
                continue;
            }
            let Some(close) = after_open.find('}') else {
                break;
            };
            let field = &after_open[..close];
            let field_main = field.split([':', '!']).next().unwrap_or(field).trim();
            if let Some(lb) = field_main.find('[')
                && let Some(rb) = field_main[lb + 1..].find(']').map(|o| lb + 1 + o)
            {
                let idx_part = field_main[..lb].trim();
                let arg_idx = if idx_part.is_empty() {
                    let i = auto_idx;
                    auto_idx += 1;
                    i
                } else if let Ok(n) = idx_part.parse::<usize>() {
                    n
                } else {
                    rest = &after_open[close + 1..];
                    continue;
                };
                let key = field_main[lb + 1..rb].trim().trim_matches(['\'', '"']);
                if let Some(&dict_var) = arg_vars.get(arg_idx)
                    && !key.is_empty()
                {
                    let loaded = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_LOAD_KEY,
                            aux: 1,
                            dst: loaded,
                            src1: dict_var,
                            src2: 0,
                            imm: fnv1a_56(key.as_bytes()),
                        },
                        span,
                    );
                    format_subscript_vars.push(loaded);
                    subscripted_arg_indices.insert(arg_idx);
                }
            } else if field_main.is_empty() {
                auto_idx += 1;
            }
            rest = &after_open[close + 1..];
        }
    }

    let extra_all_const = format_subscript_vars.is_empty()
        && arg_vars[start_idx..]
            .iter()
            .all(|av| fb.var_const_str.contains_key(av) || fb.var_const_int.contains_key(av));
    let is_fmt_call = matches!(
        method_lower,
        "format" | "format!" | "sprintf" | "vsprintf" | "fmt"
    );
    let merge_aux = if is_fmt_call || matches!(method_lower, "append" | "concat" | "push_str") {
        MERGE_STR_CONCAT
    } else {
        0
    };
    let fmt_str_opt = if is_fmt_call {
        recv_const_fmt.as_deref().or(arg0_const_fmt.as_deref())
    } else {
        None
    };
    if let Some(fs) = fmt_str_opt
        && format_subscript_vars.is_empty()
    {
        let val_args = if recv_val.is_some() {
            arg_vars
        } else if arg_vars.len() > 1 {
            &arg_vars[1..]
        } else {
            &[]
        };
        let (parts, used_count) = split_format_parts_with_coercion(fb, fs, val_args, span);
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
        acc = fmt_acc;
    } else {
        for (rel_idx, &av) in arg_vars[start_idx..].iter().enumerate() {
            let abs_idx = start_idx + rel_idx;
            if subscripted_arg_indices.contains(&abs_idx) {
                continue;
            }
            let tmp = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: merge_aux,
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
        for loaded_v in format_subscript_vars {
            let tmp = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: merge_aux,
                    dst: tmp,
                    src1: acc,
                    src2: loaded_v,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(tmp, acc, loaded_v);
            acc = tmp;
        }
    }
    if extra_all_const {
        fb.record_derived_from(acc, primary_var);
        if let Some(&orig) = fb.encoded_vars.get(&primary_var) {
            fb.encoded_vars.insert(acc, orig);
        }
    }

    if let Some(oc) = orig_call {
        fb.var_from_call.insert(acc, oc);
    }
    if let Some(os) = orig_san {
        fb.var_sanitize_mask.insert(acc, os);
    }

    // Go free-function `append(slice, x, ...)` preserves tracked ordered list elements on the returned slice.
    if method_lower == "append"
        && recv_val.is_none()
        && arg_vars.len() >= 2
        && let Some(mut items) = fb.var_list_items.get(&arg_vars[0]).cloned()
    {
        for &av in &arg_vars[1..] {
            if items.len() < MAX_LIST_TRACKED_ITEMS {
                items.push(av);
            }
        }
        fb.var_list_items.insert(acc, items);
    }

    acc
}

/// Builds the exact callback argument list for `arr.map(cb)` / `.flatMap(cb)` / `.filter(cb)` /
/// `.forEach(cb)`: in JS/TS, ECMAScript invokes `cb(elem, idx, array)`, so callbacks accepting 3+
/// explicit parameters receive `(rv, clean_idx, rv)` (propagating array taint via param 2 while
/// keeping param 1 `idx` clean!).
fn js_array_cb_args(fb: &mut FnBuilder<'_>, cb_name: &str, rv: u16, span: (u32, u32)) -> Vec<u16> {
    if !matches!(fb.language, "javascript" | "typescript") {
        return vec![rv];
    }
    let explicit_params = fb
        .lifted_lambdas
        .get(cb_name)
        .map(|info| info.explicit_params)
        .or_else(|| {
            fb.nested_functions
                .iter()
                .find(|f| f.name == cb_name)
                .map(|f| f.param_names.len())
        })
        .unwrap_or(1);
    if explicit_params >= 3 {
        let clean_idx = fb.emit_const_int(0, span);
        vec![rv, clean_idx, rv]
    } else if explicit_params == 2 {
        let clean_idx = fb.emit_const_int(0, span);
        vec![rv, clean_idx]
    } else {
        vec![rv]
    }
}

/// Emits `OP_ARG` + `OP_CALL_SUMMARY` + `PendingCallSite` for a direct higher-order callback invocation.
pub(super) fn emit_direct_callback_call(
    fb: &mut FnBuilder<'_>,
    cb_callee: &str,
    payload_args: &[u16],
    span: (u32, u32),
) -> u16 {
    let eff_payload: Vec<u16> = if let Some(info) = fb.lifted_lambdas.get(cb_callee).cloned() {
        build_lifted_call_args(fb, payload_args, &info, span)
    } else {
        payload_args.to_vec()
    };
    let (recv_opt, method_name) = split_callee(cb_callee);
    let recv_type_opt = fb.lookup_var_type(recv_opt.as_deref());
    let receiver_var = recv_opt.as_deref().and_then(|r| {
        if is_simple_ident(r.trim_start_matches('$')) {
            fb.var_ids.get(&normalize_var_name(fb.language, r)).copied()
        } else {
            None
        }
    });
    let mut arg_param_map = [MAPLE_ARG_NONE; MAPLE_MAX_PARAMS];
    let mut arg_sanitize_mask = 0u64;
    let capped = eff_payload.len().min(MAPLE_MAX_PARAMS);
    for (idx, &av) in eff_payload.iter().take(capped).enumerate() {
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
            src1: receiver_var.unwrap_or(u16::MAX),
            src2: 0,
            imm: u32::MAX as u64,
        },
        span,
    );
    let cs_idx = fb.call_sites.len();
    let receiver_source_call = receiver_var.and_then(|rv| fb.var_from_call.get(&rv).copied());
    fb.call_sites.push(PendingCallSite {
        inst_idx: 0,
        block_idx: blk as u16,
        callee_raw: cb_callee.to_string(),
        receiver_name: recv_opt,
        receiver_type: recv_type_opt,
        method_name,
        receiver_var,
        arg_vars: payload_args.to_vec(),
        arg_kw_names: Vec::new(),
        ret_var,
        arg_param_map,
        arg_sanitize_mask,
        ret_reaches_caller_ret: false,
        start_byte: span.0,
        end_byte: span.1,
        resolved_targets: Vec::new(),
        receiver_source_call,
        speculative_sink_insts: Vec::new(),
    });
    fb.call_locs.push((cs_idx, blk, local_off));
    ret_var
}

fn is_callable_callback_ref(fb: &FnBuilder<'_>, raw: &str) -> bool {
    let t = raw.trim();
    if t.is_empty()
        || is_quoted_string_literal_text(t)
        || matches!(
            t,
            "None" | "True" | "False" | "null" | "true" | "false" | "undefined" | "nil"
        )
        || t.chars().next().is_some_and(|c| c.is_ascii_digit())
    {
        return false;
    }
    // Accept simple ident or dotted/scoped `mod.handler` / `self.handler`
    let valid_path = t
        .split(['.', ':'])
        .all(|seg| seg.is_empty() || is_simple_ident(seg.trim_start_matches('$')));
    if !valid_path {
        return false;
    }
    let norm = normalize_var_name(fb.language, t);
    if fb.var_lambda_fn.contains_key(&norm) {
        return true;
    }
    // Reject function parameters (data values) unless explicitly bound to a lambda, while allowing
    // workspace function identifiers even if `lower_expr` provisionally allocated them in `var_ids`.
    t.contains('.') || t.contains("::") || !fb.param_names.iter().any(|p| p == &norm)
}

/// Attaches or dispatches higher-order callbacks such as:
/// - `JSONDecoder(object_hook=_revive_typed).decode(data)` (chained receiver callback)
/// - `json.loads(data, object_hook=_revive_typed)` / `JSON.parse(data, reviver)`
/// - `items.map(handler)` / `items.forEach(handler)` / `map(handler, items)`
#[allow(clippy::too_many_arguments)]
fn dispatch_higher_order_callbacks(
    fb: &mut FnBuilder<'_>,
    callee_lower: &str,
    method_lower: &str,
    receiver_var: Option<u16>,
    arg_vars: &[u16],
    arg_texts: &[String],
    mut ret_var: u16,
    span: (u32, u32),
) -> u16 {
    let mut kwarg_callbacks: Vec<(String, usize)> = Vec::new();
    let mut non_cb_arg_vars: Vec<u16> = Vec::new();

    for (idx, atxt) in arg_texts.iter().enumerate() {
        let mut matched_cb = false;
        if let Some((k, v)) = atxt.split_once('=')
            && !v.starts_with('=')
        {
            let kl = k.trim().to_ascii_lowercase();
            let vr = v.trim();
            let is_cb_key = matches!(
                kl.as_str(),
                "object_hook"
                    | "object_pairs_hook"
                    | "parse_float"
                    | "parse_int"
                    | "parse_constant"
                    | "callback"
                    | "cb"
                    | "handler"
                    | "hook"
                    | "reviver"
                    | "fn"
                    | "func"
                    | "mapper"
                    | "transform"
                    | "default"
                    | "key"
                    | "on_data"
                    | "on_message"
            );
            if is_cb_key {
                if let Some(&av) = arg_vars.get(idx)
                    && let Some(lname) = fb.tmp_lambda_fn.get(&av).cloned()
                {
                    kwarg_callbacks.push((lname, idx));
                    matched_cb = true;
                } else if is_callable_callback_ref(fb, vr) {
                    let norm = normalize_var_name(fb.language, vr);
                    let cb = fb
                        .var_lambda_fn
                        .get(&norm)
                        .cloned()
                        .unwrap_or_else(|| vr.to_string());
                    kwarg_callbacks.push((cb, idx));
                    matched_cb = true;
                }
            }
        }
        if !matched_cb && let Some(&av) = arg_vars.get(idx) {
            non_cb_arg_vars.push(av);
        }
    }

    // 1. Dispatch callbacks attached to the receiver (e.g. `JSONDecoder(object_hook=f).decode(data)`)
    if let Some(rv) = receiver_var
        && let Some(attached) = fb.var_attached_callbacks.get(&rv).cloned()
        && !non_cb_arg_vars.is_empty()
    {
        for cb in attached {
            let cb_ret = emit_direct_callback_call(fb, &cb, &non_cb_arg_vars, span);
            let merged = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: merged,
                    src1: ret_var,
                    src2: cb_ret,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(merged, ret_var, cb_ret);
            ret_var = merged;
        }
    }

    // 2. Kwarg callbacks: if there are data args, invoke immediately; otherwise attach to `ret_var`!
    if !kwarg_callbacks.is_empty() {
        if !non_cb_arg_vars.is_empty() {
            for (cb, _) in kwarg_callbacks {
                let cb_ret = emit_direct_callback_call(fb, &cb, &non_cb_arg_vars, span);
                let merged = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: merged,
                        src1: ret_var,
                        src2: cb_ret,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(merged, ret_var, cb_ret);
                ret_var = merged;
            }
        } else {
            let entry = fb.var_attached_callbacks.entry(ret_var).or_default();
            for (cb, _) in kwarg_callbacks {
                if !entry.contains(&cb) {
                    entry.push(cb);
                }
            }
        }
    }

    // 3. Receiver higher-order collection/promise methods (`items.map(handler)`, `p.then(handler)`)
    if matches!(
        method_lower,
        "map"
            | "flatmap"
            | "flat_map"
            | "foreach"
            | "for_each"
            | "filter"
            | "then"
            | "each"
            | "collect"
            | "transform"
    ) && let (Some(rv), Some(&a0), Some(a0_txt)) =
        (receiver_var, arg_vars.first(), arg_texts.first())
    {
        let cb_opt = fb.tmp_lambda_fn.get(&a0).cloned().or_else(|| {
            if is_callable_callback_ref(fb, a0_txt) {
                let norm = normalize_var_name(fb.language, a0_txt);
                Some(
                    fb.var_lambda_fn
                        .get(&norm)
                        .cloned()
                        .unwrap_or_else(|| a0_txt.trim().to_string()),
                )
            } else {
                None
            }
        });
        if let Some(cb) = cb_opt {
            let cb_args = if matches!(
                method_lower,
                "map" | "flatmap" | "flat_map" | "foreach" | "for_each" | "filter"
            ) {
                js_array_cb_args(fb, &cb, rv, span)
            } else {
                vec![rv]
            };
            let cb_ret = emit_direct_callback_call(fb, &cb, &cb_args, span);
            let merged = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: merged,
                    src1: ret_var,
                    src2: cb_ret,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(merged, ret_var, cb_ret);
            ret_var = merged;
        }
    }

    // 4. Standalone functional calls: `map(handler, items)`, `filter(handler, items)`, `JSON.parse(data, reviver)`
    if matches!(
        callee_lower,
        "map" | "filter" | "reduce" | "functools.reduce" | "array_map" | "array_filter"
    ) && arg_vars.len() >= 2
    {
        let a0 = arg_vars[0];
        let a0_txt = &arg_texts[0];
        let cb_opt = fb.tmp_lambda_fn.get(&a0).cloned().or_else(|| {
            if is_callable_callback_ref(fb, a0_txt) {
                Some(a0_txt.trim().to_string())
            } else {
                None
            }
        });
        if let Some(cb) = cb_opt {
            let cb_ret = emit_direct_callback_call(fb, &cb, &arg_vars[1..], span);
            let merged = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: merged,
                    src1: ret_var,
                    src2: cb_ret,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(merged, ret_var, cb_ret);
            ret_var = merged;
        }
    } else if callee_lower == "json.parse" && arg_vars.len() >= 2 {
        let a1 = arg_vars[1];
        let a1_txt = &arg_texts[1];
        let cb_opt = fb.tmp_lambda_fn.get(&a1).cloned().or_else(|| {
            if is_callable_callback_ref(fb, a1_txt) {
                Some(a1_txt.trim().to_string())
            } else {
                None
            }
        });
        if let Some(cb) = cb_opt {
            let cb_ret = emit_direct_callback_call(fb, &cb, &[arg_vars[0]], span);
            let merged = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: merged,
                    src1: ret_var,
                    src2: cb_ret,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(merged, ret_var, cb_ret);
            ret_var = merged;
        }
    }

    ret_var
}

/// Models higher-order sanitizer mapping calls:
/// - Free-function `map(sanitizer_fn, iter, ...)` / `array_map(sanitizer_fn, iter)` (2+ args)
/// - Method `iter.map(sanitizer_fn)` (1+ args across JS/TS/Ruby/Kotlin/Rust)
///
/// When `sanitizer_fn` is a known builtin sanitizer in `catalog` and/or `charset`, emits
/// `OP_SANITIZE` and/or `OP_CHARSET_INTERSECT` from `iter` into the mapped result.
#[allow(clippy::too_many_arguments)]
pub(super) fn try_lower_higher_order_map_sanitizer(
    fb: &mut FnBuilder<'_>,
    callee_lower: &str,
    method_lower: &str,
    has_receiver: bool,
    resolved_recv_var: Option<u16>,
    recv_str: Option<&str>,
    arg_vars: &[u16],
    arg_texts: &[String],
    span: (u32, u32),
) -> Option<u16> {
    let (fn_raw_text, iter_vars): (&str, Vec<u16>) = if !has_receiver
        && matches!(callee_lower, "map" | "array_map")
        && arg_vars.len() >= 2
        && !arg_texts.is_empty()
    {
        (arg_texts[0].trim(), arg_vars[1..].to_vec())
    } else if has_receiver && method_lower == "map" && !arg_vars.is_empty() && !arg_texts.is_empty()
    {
        let rv = resolved_recv_var.or_else(|| recv_str.map(|r| fb.get_or_alloc_var(r)))?;
        (arg_texts[0].trim(), vec![rv])
    } else {
        return None;
    };

    let fn_unquoted = if is_quoted_string_literal_text(fn_raw_text) {
        unquote_string(fn_raw_text)
    } else {
        fn_raw_text.to_string()
    };
    let fn_clean = fn_unquoted
        .trim()
        .trim_start_matches('&')
        .trim_start_matches("::")
        .trim();
    if fn_clean.is_empty()
        || fn_clean.contains(|c: char| {
            c.is_whitespace() || matches!(c, '(' | ')' | '{' | '}' | '=' | '>' | ',')
        })
    {
        return None;
    }

    let (_, fn_method) = split_callee(fn_clean);
    let fn_lower = fn_clean.to_ascii_lowercase();
    let clear_opt = catalog::classify_sanitizer(fb.language, fn_clean, &fn_method, &[]);
    let cs_opt = charset::charset_for_builtin_sanitizer(&fn_lower);
    if clear_opt.is_none() && cs_opt.is_none() {
        return None;
    }

    let mut input_var = iter_vars[0];
    for &extra in &iter_vars[1..] {
        let merged = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst: merged,
                src1: input_var,
                src2: extra,
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(merged, input_var, extra);
        input_var = merged;
    }

    let prev = fb.var_sanitize_mask.get(&input_var).copied().unwrap_or(0);
    let pre_encode = fb
        .encoded_vars
        .get(&input_var)
        .copied()
        .unwrap_or(input_var);

    let mut cur_var = input_var;
    if let Some(clear_mask) = clear_opt {
        let san_var = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst: san_var,
                src1: cur_var,
                src2: 0,
                imm: clear_mask,
            },
            span,
        );
        if let Some(&p) = fb.var_param_origin.get(&cur_var) {
            fb.var_param_origin.insert(san_var, p);
        }
        fb.var_sanitize_mask.insert(san_var, prev | clear_mask);
        if clear_mask != ALL_INJECTION_HAZ {
            fb.encoded_vars.insert(san_var, pre_encode);
        }
        cur_var = san_var;
    }

    if let Some(cs) = cs_opt {
        let mask_idx = fb.intern_charset_mask(cs);
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_CHARSET_INTERSECT,
                aux: 0,
                dst,
                src1: cur_var,
                src2: 0,
                imm: mask_idx,
            },
            span,
        );
        if let Some(&p) = fb.var_param_origin.get(&cur_var) {
            fb.var_param_origin.insert(dst, p);
        }
        fb.var_sanitize_mask
            .insert(dst, prev | clear_opt.unwrap_or(0));
        if clear_opt != Some(ALL_INJECTION_HAZ) {
            fb.encoded_vars.insert(dst, pre_encode);
        }
        cur_var = dst;
    }

    Some(cur_var)
}

fn is_buffer_target(fb: &FnBuilder<'_>, raw_arg: &str) -> bool {
    let trimmed = raw_arg.trim();
    if trimmed.starts_with('&') {
        return true;
    }
    if let Some(name) = extract_out_param_var(trimmed) {
        if let Some(&v) = fb.var_ids.get(&normalize_var_name(fb.language, &name))
            && fb.buffer_vars.contains(&v)
        {
            return true;
        }
        if let Some(ty) = fb.lookup_var_type(Some(&name)) {
            let tl = ty.to_ascii_lowercase();
            return tl.contains("buffer") || tl.contains("builder") || tl.contains("stringwriter");
        }
    }
    false
}

/// Lowers C/C++/Go pointer & buffer out-param formatters/writers:
/// `snprintf(buf, size, fmt, args...)`, `sprintf(buf, fmt, args...)`,
/// `fmt.Fprintf(&buf, fmt, args...)`, `io.WriteString(&buf, s)`, `buf.WriteString(s)`,
/// `strcpy(buf, src)`, `strcat(buf, src)`.
#[allow(clippy::too_many_arguments)]
fn try_lower_buffer_out_param_call(
    fb: &mut FnBuilder<'_>,
    callee_lower: &str,
    method_lower: &str,
    recv_str: Option<&str>,
    resolved_recv_var: Option<u16>,
    arg_vars: &[u16],
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
    span: (u32, u32),
) -> Option<u16> {
    // 1. C/C++ `snprintf(buf, size, fmt, args...)` / `vsnprintf(buf, size, fmt, ...)`
    if matches!(method_lower, "snprintf" | "vsnprintf" | "_snprintf") && arg_vars.len() >= 3 {
        let buf_name = extract_out_param_var(&arg_texts[0])?;
        let buf_var = fb.get_or_alloc_var(&buf_name);
        fb.buffer_vars.insert(buf_var);
        let saved_stack = fb.stack_array_vars.contains(&buf_var);
        let saved_cap = fb.var_buf_cap.get(&buf_var).copied();
        let saved_bcap = fb.var_buf_byte_cap.get(&buf_var).copied();
        let specs = arg_const_strs
            .get(2)
            .and_then(|o| o.as_deref())
            .map(parse_c_printf_specifiers);
        let num_cs = MapleCharSet128::hex().union(MapleCharSet128::from_bytes(b"xX+-."));
        let mut eff_args = Vec::with_capacity(arg_vars[3..].len());
        for (i, &av) in arg_vars[3..].iter().enumerate() {
            let eff_av = if specs
                .as_ref()
                .and_then(|sp| sp.get(i).copied())
                .unwrap_or(false)
            {
                let san = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: san,
                        src1: av,
                        src2: 0,
                        imm: ALL_INJECTION_HAZ,
                    },
                    span,
                );
                let mask_idx = fb.intern_charset_mask(num_cs);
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
                narrowed
            } else {
                av
            };
            eff_args.push(eff_av);
        }
        let acc = if let Some(Some(fs)) = arg_const_strs.get(2) {
            let (parts, used_count) = split_format_parts(fs, &eff_args);
            let mut fmt_acc = emit_interleaved_str_parts(fb, &parts, span);
            for &extra_v in eff_args.iter().skip(used_count) {
                let next = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: next,
                        src1: fmt_acc,
                        src2: extra_v,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(next, fmt_acc, extra_v);
                fmt_acc = next;
            }
            fmt_acc
        } else {
            let mut acc = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst: acc,
                    src1: arg_vars[2],
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(acc, arg_vars[2]);
            for &eff_av in &eff_args {
                let next = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: next,
                        src1: acc,
                        src2: eff_av,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(next, acc, eff_av);
                acc = next;
            }
            acc
        };
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: buf_var,
                src1: acc,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(buf_var, acc);
        if saved_stack {
            fb.stack_array_vars.insert(buf_var);
        }
        if let Some(c) = saved_cap {
            fb.var_buf_cap.insert(buf_var, c);
        }
        if let Some(bc) = saved_bcap {
            fb.var_buf_byte_cap.insert(buf_var, bc);
        }
        return Some(fb.emit_unknown_clean(span));
    }

    // 2. C/C++ `sprintf(buf, fmt, args...)` / `vsprintf` / `asprintf(&buf, fmt, args...)`
    if (matches!(method_lower, "sprintf" | "vsprintf" | "asprintf")
        && arg_vars.len() >= 2
        && (matches!(fb.language, "c" | "cpp")
            || method_lower == "asprintf"
            || arg_texts[0].trim_start().starts_with('&'))
        && !is_quoted_string_literal_text(&arg_texts[0]))
    {
        let buf_name = extract_out_param_var(&arg_texts[0])?;
        let buf_var = fb.get_or_alloc_var(&buf_name);
        fb.buffer_vars.insert(buf_var);
        let saved_stack = fb.stack_array_vars.contains(&buf_var);
        let saved_cap = fb.var_buf_cap.get(&buf_var).copied();
        let saved_bcap = fb.var_buf_byte_cap.get(&buf_var).copied();
        let specs = arg_const_strs
            .get(1)
            .and_then(|o| o.as_deref())
            .map(parse_c_printf_specifiers);
        let num_cs = MapleCharSet128::hex().union(MapleCharSet128::from_bytes(b"xX+-."));
        let mut eff_args = Vec::with_capacity(arg_vars[2..].len());
        for (i, &av) in arg_vars[2..].iter().enumerate() {
            let eff_av = if specs
                .as_ref()
                .and_then(|sp| sp.get(i).copied())
                .unwrap_or(false)
            {
                let san = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: san,
                        src1: av,
                        src2: 0,
                        imm: ALL_INJECTION_HAZ,
                    },
                    span,
                );
                let mask_idx = fb.intern_charset_mask(num_cs);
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
                narrowed
            } else {
                av
            };
            eff_args.push(eff_av);
        }
        let acc = if let Some(Some(fs)) = arg_const_strs.get(1) {
            let (parts, used_count) = split_format_parts(fs, &eff_args);
            let mut fmt_acc = emit_interleaved_str_parts(fb, &parts, span);
            for &extra_v in eff_args.iter().skip(used_count) {
                let next = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: next,
                        src1: fmt_acc,
                        src2: extra_v,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(next, fmt_acc, extra_v);
                fmt_acc = next;
            }
            fmt_acc
        } else {
            let mut acc = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst: acc,
                    src1: arg_vars[1],
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(acc, arg_vars[1]);
            for &eff_av in &eff_args {
                let next = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: next,
                        src1: acc,
                        src2: eff_av,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(next, acc, eff_av);
                acc = next;
            }
            acc
        };
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: buf_var,
                src1: acc,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(buf_var, acc);
        if saved_stack {
            fb.stack_array_vars.insert(buf_var);
        }
        if let Some(c) = saved_cap {
            fb.var_buf_cap.insert(buf_var, c);
        }
        if let Some(bc) = saved_bcap {
            fb.var_buf_byte_cap.insert(buf_var, bc);
        }
        if method_lower == "asprintf" {
            apply_c_addr_of_arg_clears(fb, arg_texts, span);
        }
        return Some(fb.emit_unknown_clean(span));
    }

    // 3. Go `fmt.Fprintf(&buf, fmt, args...)` / `fmt.Fprint(&buf, ...)` / `fmt.Fprintln(&buf, ...)`
    if matches!(callee_lower, "fmt.fprintf" | "fmt.fprint" | "fmt.fprintln")
        && arg_vars.len() >= 2
        && is_buffer_target(fb, &arg_texts[0])
    {
        let buf_name = extract_out_param_var(&arg_texts[0])?;
        let buf_var = fb.get_or_alloc_var(&buf_name);
        fb.buffer_vars.insert(buf_var);
        if callee_lower == "fmt.fprintf"
            && let Some(Some(fs)) = arg_const_strs.get(1)
        {
            let (parts, used_count) = split_format_parts(fs, &arg_vars[2..]);
            let mut fmt_acc = emit_interleaved_str_parts(fb, &parts, span);
            for &extra_v in arg_vars[2..].iter().skip(used_count) {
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
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: MERGE_STR_CONCAT,
                    dst: buf_var,
                    src1: buf_var,
                    src2: fmt_acc,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(buf_var, buf_var, fmt_acc);
        } else {
            for &av in &arg_vars[1..] {
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: buf_var,
                        src1: buf_var,
                        src2: av,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(buf_var, buf_var, av);
            }
        }
        return Some(fb.emit_unknown_clean(span));
    }

    // 4. `io.WriteString(&buf, s)` / `WriteString(&buf, s)` / `buf.WriteString(s)`
    if method_lower == "writestring" {
        if arg_vars.len() >= 2 && is_buffer_target(fb, &arg_texts[0]) {
            let buf_name = extract_out_param_var(&arg_texts[0])?;
            let buf_var = fb.get_or_alloc_var(&buf_name);
            fb.buffer_vars.insert(buf_var);
            let src_v = arg_vars[1];
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: MERGE_STR_CONCAT,
                    dst: buf_var,
                    src1: buf_var,
                    src2: src_v,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(buf_var, buf_var, src_v);
            return Some(fb.emit_unknown_clean(span));
        }
        if arg_vars.len() == 1
            && let Some(r) = recv_str
            && !matches!(
                r.to_ascii_lowercase().as_str(),
                "w" | "rw" | "res" | "resp" | "response"
            )
            && let Some(buf_var) = resolved_recv_var
        {
            fb.buffer_vars.insert(buf_var);
            let src_v = arg_vars[0];
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: MERGE_STR_CONCAT,
                    dst: buf_var,
                    src1: buf_var,
                    src2: src_v,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(buf_var, buf_var, src_v);
            return Some(fb.emit_unknown_clean(span));
        }
    }

    // 5. C/C++ `strcpy`/`strncpy` and `strcat`/`strncat`
    if matches!(fb.language, "c" | "cpp")
        && matches!(method_lower, "strcpy" | "strncpy" | "strcat" | "strncat")
        && arg_vars.len() >= 2
    {
        let buf_name = extract_out_param_var(&arg_texts[0])?;
        let buf_var = fb.get_or_alloc_var(&buf_name);
        let src_v = arg_vars[1];
        if matches!(method_lower, "strcpy" | "strncpy") {
            let saved_stack = fb.stack_array_vars.contains(&buf_var);
            let saved_cap = fb.var_buf_cap.get(&buf_var).copied();
            let saved_bcap = fb.var_buf_byte_cap.get(&buf_var).copied();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst: buf_var,
                    src1: src_v,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(buf_var, src_v);
            if saved_stack {
                fb.stack_array_vars.insert(buf_var);
            }
            if let Some(c) = saved_cap {
                fb.var_buf_cap.insert(buf_var, c);
            }
            if let Some(bc) = saved_bcap {
                fb.var_buf_byte_cap.insert(buf_var, bc);
            }
        } else {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: MERGE_STR_CONCAT,
                    dst: buf_var,
                    src1: buf_var,
                    src2: src_v,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(buf_var, buf_var, src_v);
        }
        return Some(buf_var);
    }

    None
}

pub(super) fn looks_like_sql_text(s: &str) -> bool {
    let upper = s.to_ascii_uppercase();
    (upper.contains("SELECT ") && upper.contains(" FROM "))
        || upper.contains("INSERT INTO ")
        || (upper.contains("UPDATE ") && upper.contains(" SET "))
        || upper.contains("DELETE FROM ")
}

pub(super) fn looks_like_bash_text(s: &str) -> bool {
    let lower = s.to_ascii_lowercase();
    lower.contains("; ")
        || lower.contains("&&")
        || lower.contains("| ")
        || lower.contains("sh -c")
        || lower.contains("bash -c")
        || lower.contains("rm -")
        || lower.contains("grep ")
        || lower.contains("curl ")
        || lower.contains("wget ")
}

/// Derives domain-specific hazard clear mask and conservative `MapleCharSet128` for a
/// guard predicate classified by `MNET0002` (`MNET_CLS_GUARD_PRED`) or named validator.
pub(super) fn mnet_guard_mask_and_charset(
    callee_lower: &str,
    has_url_arg: bool,
) -> (u64, MapleCharSet128) {
    if has_url_arg
        || callee_lower.contains("url")
        || callee_lower.contains("uri")
        || callee_lower.contains("redirect")
        || callee_lower.contains("host")
        || callee_lower.contains("domain")
        || callee_lower.contains("origin")
        || callee_lower.contains("scheme")
        || callee_lower.contains("ssrf")
    {
        return (
            HAZ_SSRF | HAZ_REDIRECT,
            MapleCharSet128::urlencoded_alphabet().union(MapleCharSet128::from_bytes(b":/?#=&@")),
        );
    }
    if callee_lower.contains("path")
        || callee_lower.contains("file")
        || callee_lower.contains("dir")
    {
        return (
            HAZ_PATH,
            MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"_.-")),
        );
    }
    if callee_lower.contains("html")
        || callee_lower.contains("xss")
        || callee_lower.contains("markup")
    {
        return (HAZ_XSS, MapleCharSet128::after_html_escape());
    }
    if callee_lower.contains("sql")
        || callee_lower.contains("column")
        || callee_lower.contains("table")
    {
        return (
            HAZ_SQLI,
            MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"_-")),
        );
    }
    if callee_lower.contains("cmd") || callee_lower.contains("shell") {
        return (
            HAZ_CMDI,
            MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"_.-/")),
        );
    }
    (
        ALL_INJECTION_HAZ,
        MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"_.-")),
    )
}

/// Selects the primary data input variable for a sanitizer call, skipping leading DB/context
/// handles in C/PHP-style `(conn, input, ...)` APIs such as `PQescapeLiteral(conn, str, len)`.
fn select_sanitizer_input_var(
    arg_vars: &[u16],
    arg_texts: &[String],
    receiver_var: Option<u16>,
    recv_str: Option<&str>,
) -> Option<u16> {
    if arg_vars.len() >= 2
        && let Some(first_txt) = arg_texts.first()
    {
        let norm = first_txt
            .trim()
            .trim_start_matches(['&', '*', '$'])
            .to_ascii_lowercase();
        let leaf = norm.rsplit(['.', ':', '>']).next().unwrap_or(&norm);
        if matches!(
            leaf,
            "conn"
                | "connection"
                | "db"
                | "dbh"
                | "pg"
                | "pgconn"
                | "mysql"
                | "mysqli"
                | "pdo"
                | "link"
                | "ctx"
                | "context"
                | "handle"
                | "session"
                | "client"
        ) {
            return Some(arg_vars[1]);
        }
    }
    arg_vars.first().copied().or_else(|| {
        receiver_var.filter(|_| recv_str.is_none_or(|r| !is_static_namespace_receiver(r)))
    })
}

/// Invokes the embedded INT8 assembly micro-classifier (`mnet::infer_unseen_api`) on calls
/// that did NOT match `catalog.rs`'s deterministic tables, tagging every emitted speculative
/// `OP_SOURCE`/`OP_SINK`/`OP_MERGE`/`OP_SANITIZE`/`OP_CHARSET_INTERSECT`/`OP_TYPESTATE` in
/// `fb.speculative_sink_locs` so `linker.rs` neutralizes them to `OP_NOP` if the call resolves
/// to a defined workspace function!
#[allow(clippy::too_many_arguments)]
pub(super) fn apply_mnet_speculative_inference(
    fb: &mut FnBuilder<'_>,
    cs_idx: usize,
    method_name: &str,
    recv_str: Option<&str>,
    recv_type: Option<&str>,
    receiver_var: Option<u16>,
    arg_vars: &[u16],
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
    ret_var: u16,
    span: (u32, u32),
) -> Option<mnet::InferredApiRole> {
    // Never run unseen external-library MNET speculation on direct internal class-hierarchy calls
    // (`self.foo()`, `$this->foo()`, `super().foo()`, `self::foo()`, `static::foo()`, `parent::foo()`),
    // immediately-invoked anonymous closures (`(function (...) { ... })($arg)`), or Python PascalCase
    // class constructor instantiations (`base.DeserializedObject(...)`), because those are internal
    // OOP methods / closures / constructors rather than external OS/HTTP libraries.
    if !is_simple_ident(method_name.trim_start_matches('\\')) {
        return None;
    }
    if let Some(r) = recv_str
        && matches!(
            r.trim(),
            "self" | "this" | "$this" | "cls" | "super" | "super()" | "parent" | "static"
        )
    {
        return None;
    }
    if fb.language == "python"
        && method_name
            .as_bytes()
            .first()
            .is_some_and(u8::is_ascii_uppercase)
        && method_name.as_bytes().iter().any(u8::is_ascii_lowercase)
    {
        return None;
    }
    // Rust ADT Constructor Law: `Type::Variant(...)` where BOTH the receiver leaf before `::`
    // AND the method leaf are PascalCase (e.g. `Value::String(x)`, `MyEnum::Exec(x)`).
    if fb.language == "rust"
        && is_pascal_case_ident(method_name)
        && recv_str.is_some_and(|r| {
            let leaf = r.trim().rsplit("::").next().unwrap_or("");
            is_pascal_case_ident(leaf)
        })
    {
        return None;
    }

    let mut has_sql_tpl = false;
    let mut has_html_tpl = false;
    let mut has_bash_tpl = false;
    let mut has_url_arg = false;
    let mut has_out_ref = false;

    for (idx, &av) in arg_vars.iter().enumerate() {
        let flags = fb.var_str_flags.get(&av).copied().unwrap_or(0);
        if (flags & STR_FLAG_HINT_SQL) != 0 {
            has_sql_tpl = true;
        }
        if (flags & STR_FLAG_HINT_HTML) != 0 {
            has_html_tpl = true;
        }
        if (flags & STR_FLAG_HINT_BASH) != 0 {
            has_bash_tpl = true;
        }
        if (flags & STR_FLAG_URL_PREFIX) != 0 || fb.url_derived_vars.contains(&av) {
            has_url_arg = true;
        }
        if let Some(Some(cs)) = arg_const_strs.get(idx) {
            let cl = cs.to_ascii_lowercase();
            if cl.starts_with("http://") || cl.starts_with("https://") {
                has_url_arg = true;
            }
        }
        if let Some(atxt) = arg_texts.get(idx) {
            let t = atxt.trim();
            if t.starts_with('&') || t.starts_with("out ") || t.starts_with("ref ") {
                has_out_ref = true;
            }
        }
    }

    let lang = if fb.language == "php_only" {
        "php"
    } else {
        fb.language
    };

    let feat_input = mnet::CallFeatureInput {
        callee_name: method_name,
        receiver_raw: recv_str.unwrap_or(""),
        receiver_type: recv_type.unwrap_or(""),
        arg_count: arg_vars.len(),
        lang,
        has_sql_tpl,
        has_html_tpl,
        has_bash_tpl,
        has_url_arg,
        is_in_condition: fb.in_condition,
        has_out_ref,
    };

    let role = mnet::infer_unseen_api(&feat_input)?;

    match role {
        mnet::InferredApiRole::SourceHttp => {
            let mask = maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ;
            let (sblk, slocal) = fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: ret_var,
                    src1: 0,
                    src2: 0,
                    imm: mask,
                },
                span,
            );
            fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
        }
        mnet::InferredApiRole::SourceEnvFile => {
            let mask = maple_abi::BIT_ENV_VAR | maple_abi::BIT_FILE_INPUT | ALL_INJECTION_HAZ;
            let (sblk, slocal) = fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: ret_var,
                    src1: 0,
                    src2: 0,
                    imm: mask,
                },
                span,
            );
            fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
        }
        mnet::InferredApiRole::Sink {
            rule_id,
            hazard_mask,
            secondary_lang,
        } => {
            // Exclude cookie-setting APIs (`set_cookie`, `setcookie`, `addCookie`) from speculative
            // `header-injection` (`rule_id == 12`) — cookies are audited by `insecure-cookie` (20).
            if rule_id == 12
                && matches!(
                    method_name.to_ascii_lowercase().as_str(),
                    "set_cookie" | "setcookie" | "setrawcookie" | "addcookie" | "add_cookie"
                )
            {
                return Some(role);
            }
            // Respect parameterized-query safety: if arg 0 is a static SQL string literal
            // (e.g. `cursor.execute("SELECT * FROM users WHERE id = ?", (uid,))`) or a
            // non-shell argv list for CMDi, never emit a false speculative sink!
            if rule_id == 1 && arg_const_strs.first().and_then(|o| o.as_deref()).is_some() {
                return Some(role);
            }
            if rule_id == 2
                && let Some(&a0) = arg_vars.first()
                && is_safe_non_shell_argv(fb, a0)
            {
                return Some(role);
            }
            if !arg_vars.is_empty() {
                for &av in arg_vars {
                    if fb.var_const_str.contains_key(&av) || fb.var_const_int.contains_key(&av) {
                        continue;
                    }
                    let (sblk, slocal) =
                        emit_sink_inst(fb, rule_id, hazard_mask, secondary_lang, av, span);
                    fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
                }
            }
            // Zero-Arg Receiver Sink Law: NEVER emit speculative MNet sinks on 0-arg call receivers!
            // Real 0-arg receiver sinks (`pb.start()`, `cmd.output()`, `p.read_text()`) are handled
            // deterministically by `catalog.rs`.
        }
        mnet::InferredApiRole::Propagator => {
            if let Some(rv) = receiver_var
                && recv_str.is_none_or(|r| !is_static_namespace_receiver(r))
            {
                let (sblk, slocal) = fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: ret_var,
                        src1: ret_var,
                        src2: rv,
                        imm: 0,
                    },
                    span,
                );
                fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
                fb.emit_merge_metadata(ret_var, ret_var, rv);
            }
            for &av in arg_vars {
                let (sblk, slocal) = fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: ret_var,
                        src1: ret_var,
                        src2: av,
                        imm: 0,
                    },
                    span,
                );
                fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
                fb.emit_merge_metadata(ret_var, ret_var, av);
            }
        }
        mnet::InferredApiRole::Sanitize {
            clear_hazards,
            charset,
        } => {
            if let Some(input_var) =
                select_sanitizer_input_var(arg_vars, arg_texts, receiver_var, recv_str)
            {
                let tmp = fb.alloc_tmp();
                let (sblk1, slocal1) = fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: tmp,
                        src1: input_var,
                        src2: 0,
                        imm: clear_hazards,
                    },
                    span,
                );
                fb.speculative_sink_locs.push((cs_idx, sblk1, slocal1));

                let mask_idx = fb.intern_charset_mask(charset);
                let (sblk2, slocal2) = fb.emit(
                    MapleInst {
                        op: OP_CHARSET_INTERSECT,
                        aux: 0,
                        dst: ret_var,
                        src1: tmp,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
                fb.speculative_sink_locs.push((cs_idx, sblk2, slocal2));
                if let Some(&p) = fb.var_param_origin.get(&input_var) {
                    fb.var_param_origin.insert(ret_var, p);
                }
            }
        }
        mnet::InferredApiRole::GuardPredicate => {
            // Guard predicates return a clean boolean validation result; path-sensitive
            // `OP_GUARD_SANITIZE` + `OP_CHARSET_GUARD` are emitted on the validated branch
            // inside `extract_guard_sanitizers` / `extract_flat_guard_sanitizers`.
        }
        mnet::InferredApiRole::SafeDeserXml => {
            let (sblk1, slocal1) = fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst: ret_var,
                    src1: 0,
                    src2: 0,
                    imm: TS_DESER_SAFE,
                },
                span,
            );
            fb.speculative_sink_locs.push((cs_idx, sblk1, slocal1));
            fb.set_must_safe(ret_var, effects::TS_FLAG_DESER_HARDENED);

            if let Some(rv) = receiver_var {
                let (sblk2, slocal2) = fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst: rv,
                        src1: 0,
                        src2: 0,
                        imm: TS_XML_UNSAFE,
                    },
                    span,
                );
                fb.speculative_sink_locs.push((cs_idx, sblk2, slocal2));
            }
        }
    }
    Some(role)
}
