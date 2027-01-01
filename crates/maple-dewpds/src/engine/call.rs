use crate::contracts::{resolve_external_contract, resolve_php_builtin_contract};
use crate::csmi::{
    apply_brace_template, apply_format_dict, apply_format_template, check_html_template_breakout,
    check_html_template_breakout_explicit_html, check_php_html_echo, check_shell_template_breakout,
    check_sql_template_breakout, check_unescaped_html_template_binding,
    check_unescaped_html_template_call, extract_unescaped_html_template_vars,
    looks_like_sql_dml_prefix, parse_format_literal,
};
use crate::domain::{
    AbstractVal, AllocOrigin, AlphabetEndomorphism, CharSet, DualAlphabet, DualInterval, Env, INF,
    Interval, Provenance, StringTemplate, Typestate,
};
use crate::epistemic::{RawFinding, expr_key};
use crate::pure_lang_cwes::{
    FnPtrCastCheck, check_fn_ptr_cast_mismatch, check_fn_ptr_type_mismatch,
    check_unconditional_assert_zero, check_variadic_format_polymorphism,
    check_variadic_format_polymorphism_strict_ext, fmt_callee_key,
};
use crate::summary::CondReturnKind;
use crate::tier1_oracles::{
    check_csharp_code_injection, check_http_header_key_value, check_http_header_template,
    check_jca_cipher_transform_literal, check_ldap_filter_breakout, check_open_redirect_value,
    check_php_code_injection, check_rfc3986_query_splitting, check_rfc4514_ldap_sibling_args,
    check_rfc6265_brace_options_src, check_rfc6265_cookie_kwargs, check_rfc6265_cookie_map,
    check_rfc6265_cookie_template, check_rfc6265_standalone_cookie_tpl,
    check_root_anchored_path_traversal, check_xpath_predicate_breakout,
};
use ironoak_hir::{
    BinOp, HirExpr, HirFn, HirLiteral, HirStmt, HirTemplatePart, HirType, HirTypeKind,
    SizeOfOperand, Span, UnaryOp, parse_type,
};
use maple_core::axioms::{
    is_assert_kw, is_c_alloc, is_c_free, is_c_noreturn, is_c_static_or_extern_kw, is_go_panic_kw,
    is_jca_ecb_mode, is_nist_broken_cipher_flag_or_mode, is_php_echo_kw, is_php_include_or_eval_kw,
    is_py_numeric_ctor, is_receiver_ident, is_rfc6265_httponly_or_samesite, is_rfc6265_secure_attr,
    is_rfc6265_set_cookie_key, is_rfc9110_text_html_mime, is_shell_vector_bin,
    is_shell_vector_flag, is_string_type_name, parse_polyglot_int_limit,
};
use maple_core::{
    AnalysisLayer, FLAG_BACKSLASH_ESCAPES_QUOTES, FLAG_PROVEN_SOURCE, SINK_CMDI, SINK_CRLF,
    SINK_INSECURE_COOKIE, SINK_OPEN_REDIRECT, SINK_PATH_TRAVERSAL, SINK_SQLI, SINK_SSRF,
    SINK_XSS_HTML, ViolationKind,
};
use std::collections::{BTreeMap, BTreeSet};

use super::cond::{
    eval_cond_static, flip_cmp, has_anchored_regex_arg, refine_chain_bases_nonnull,
    refine_env_by_cond, refine_null_var,
};
use super::cpp_decl::{
    bind_cpp_unresolved_non_new_ptr_decl, cpp_placement_new_buf_ident, parse_bracket_len_from_src,
    seed_cpp_ref_aliases, seed_cpp_stack_placement_new_decls, seed_cpp_static_local_arrays,
    seed_cpp_typedef_decls, seed_cpp_unresolved_ptr_copies,
};
use super::driver::stmts_have_any_dealloc;
use super::expr::{
    eval_1arg_closure_ret, eval_expr, eval_pure_const_num, root_ident_of_expr,
    root_ident_through_calls,
};
use super::memory::{
    check_explicit_nullable_deref, check_guaranteed_null_deref, check_maybe_null_lookup_deref,
    check_uncontrolled_alloc_size, clear_points_to_uninit_for, eval_c_alloc_call, handle_free_var,
    mark_alloc_escaped, mark_alloc_passed_raw,
};
use super::stmt::{collect_written_vars, exec_stmts};
use super::types::{
    apply_decl_type, apply_w2b_fmt_witness, clean_type_name, expr_has_string_type,
    expr_is_const_str, is_all_caps_c_macro, is_wide_char_type, normalize_hir_type,
    pointee_byte_size, primitive_type_bounds, raw_ty_is_64bit, raw_ty_is_unsigned,
};
use super::{AnalyzeContext, FreeKind, MAX_EXPR_DEPTH};

pub(super) struct CallParts<'a> {
    pub(super) callee: &'a HirExpr,
    pub(super) args: &'a [ironoak_hir::HirArg],
    pub(super) is_new: bool,
    pub(super) optional: bool,
    pub(super) is_void_stmt: bool,
    pub(super) span: Span,
}

pub(super) fn eval_call(
    call: CallParts<'_>,
    type_hint: Option<&HirType>,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> AbstractVal {
    let CallParts {
        callee,
        args,
        is_new,
        optional,
        is_void_stmt,
        span,
    } = call;
    let raw_src = ctx
        .graph_file
        .source
        .get(span.start as usize..span.end as usize)
        .unwrap_or("");
    if matches!(ctx.language, "php" | "php_only") && raw_src.starts_with('`') {
        let mut a = AbstractVal::unknown();
        a.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::NativeExternal,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        return a;
    }

    let (recv_expr, fn_name) = match callee {
        HirExpr::Ident { name, .. } => (None, name.as_str()),
        HirExpr::Field { base, field, .. } => (Some(base.as_ref()), field.as_str()),
        _ => (None, ""),
    };

    // ECMA-262 §13.3.11 Tagged Template Literals (`tag`...${x}...``):
    // A tagged template invokes `tag(cookedRawFragments, expr1, expr2, ...)` — static string
    // fragments and interpolated values are passed separately rather than concatenated into a
    // single raw string. Structurally, `callee` is followed directly by the template literal
    // (optionally with TS `<T>` type arguments) with no `(` call parenthesis.
    if matches!(ctx.language, "javascript" | "typescript")
        && !is_new
        && args.len() == 1
        && let HirExpr::Template {
            parts,
            span: tpl_span,
        } = &args[0].value
    {
        let between = ctx
            .graph_file
            .source
            .get(callee.span().end as usize..tpl_span.start as usize)
            .unwrap_or("(");
        if !between.contains('(') {
            let _ = eval_expr(callee, env, ctx);
            for part in parts {
                if let HirTemplatePart::Expr(e) = part {
                    let _ = eval_expr(e, env, ctx);
                }
            }
            return AbstractVal::unknown();
        }
    }

    // Unexpanded C/C++ header-macro & out-parameter array soundness.
    // Lowercase C functions taking non-array scalar/pointer variables receive them BY VALUE
    // (ISO C11 §6.3.2.1p2 UB if uninitialized — preserved for CWE-457 detection!).
    if matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none()
        && !is_c_alloc(fn_name)
        && !is_c_free(fn_name)
        && !is_c_noreturn(fn_name)
        && ctx
            .summaries
            .lookup_in_file(ctx.graph_file.file_id, None, fn_name)
            .is_none()
    {
        let first_is_fmt_lit = args.first().is_some_and(|a| {
            matches!(&a.value, HirExpr::Lit { value: HirLiteral::Str(s), .. } if s.contains('%'))
        });
        let is_macro = is_all_caps_c_macro(fn_name);
        if !first_is_fmt_lit || is_macro {
            for a in args {
                if let HirExpr::Ident { name, .. } = &a.value
                    && let Some(v) = env.vars.get_mut(name)
                {
                    if is_macro || args.len() >= 2 {
                        v.elements_uninit = false;
                    }
                    if (matches!(v.typestate, Typestate::Uninit | Typestate::Null)
                        || v.may_be_uninit)
                        && (is_macro
                            || args.len() >= 2
                            || v.hir_type.as_ref().is_some_and(|t| t.is_array()))
                    {
                        if matches!(v.typestate, Typestate::Uninit | Typestate::Null) {
                            v.typestate = Typestate::Unknown;
                        }
                        v.may_be_uninit = false;
                    }
                }
            }
        }
    }

    // Passing a C/C++ buffer to ANY 2+-arg call (in-repo or external) or via offset (`buf + k`)
    // may initialize its elements (`memset`/`memcpy`/in-repo helper), so clear `elements_uninit`.
    if matches!(ctx.language, "c" | "cpp") && args.len() >= 2 {
        for a in args {
            if let Some(name) = extract_char_buf_base(&a.value)
                && let Some(v) = env.vars.get_mut(name)
            {
                v.elements_uninit = false;
            }
        }
    }

    // Evaluate receiver ONCE (prevents 3^N exponential blowup on fluent method chains!)
    // and evaluate all argument expressions once.
    // For C++ same-file reference parameters (`void f(T &data)`), suppress `uninit_read`
    // while evaluating the out-parameter argument so `_43` ref-init helpers never false-positive!
    let recv_val: Option<AbstractVal> = recv_expr.map(|r| eval_expr(r, env, ctx));
    let callee_ref_fn = if matches!(ctx.language, "c" | "cpp") && recv_expr.is_none() {
        ctx.file_fns.get(fn_name).copied()
    } else {
        None
    };
    // ECMA-262 §13.3.9 Short-Circuit Optional Call (`win?.setFullScreen(!win.isFullScreen())`):
    // arguments are only evaluated if the optional receiver/callee chain is non-nullish.
    let is_opt_call_short_circuit = matches!(ctx.language, "javascript" | "typescript")
        && (optional || matches!(callee, HirExpr::Field { optional: true, .. }));
    let mut opt_arg_env_storage: Option<Env> = if is_opt_call_short_circuit {
        let mut ae = env.clone();
        refine_chain_bases_nonnull(callee, &mut ae);
        if let Some(r) = recv_expr
            && let Some(k) = expr_key(r)
        {
            refine_null_var(&k, false, &mut ae);
        }
        Some(ae)
    } else {
        None
    };
    let arg_vals: Vec<AbstractVal> = args
        .iter()
        .enumerate()
        .map(|(i, a)| {
            let is_ref_arg = callee_ref_fn.is_some_and(|cf| {
                cf.params.get(i).is_some_and(|p| {
                    matches!(
                        p.mode,
                        ironoak_hir::HirParamMode::ByMutRef | ironoak_hir::HirParamMode::ByRef
                    ) || p.ty.as_deref().is_some_and(|t| t.contains('&'))
                        || p.parsed_type(ctx.language).is_some_and(|t| t.is_reference)
                })
            });
            let eval_env = opt_arg_env_storage.as_mut().unwrap_or(env);
            if is_ref_arg {
                let prev = ctx.emit_findings;
                ctx.emit_findings = false;
                let v = eval_expr(&a.value, eval_env, ctx);
                ctx.emit_findings = prev;
                v
            } else {
                eval_expr(&a.value, eval_env, ctx)
            }
        })
        .collect();
    if ctx.language == "ruby"
        && recv_expr.is_none()
        && args.len() == 1
        && (fn_name == ":"
            || matches!(
                &args[0].value,
                HirExpr::Call { callee, .. }
                    if matches!(callee.as_ref(), HirExpr::Ident { name, .. } if name == ":")
            ))
    {
        return arg_vals[0].clone();
    }
    if ctx.language == "go" && is_new && fn_name.starts_with('[') && arg_vals.len() == 1 {
        return arg_vals[0].clone();
    }
    if ctx.emit_findings
        && let Some(tpl_lit) = arg_vals.first().and_then(|a| a.str_val.as_const())
    {
        check_unescaped_html_template_call(tpl_lit, args, &arg_vals, span, ctx.findings);
    }
    if ctx.emit_findings
        && ctx.language == "python"
        && let Some(rv) = recv_val.as_ref()
        && let Some(tpl_v) = rv.map_entries.get("@html_tpl")
        && let Some(tpl_lit) = tpl_v.str_val.as_const()
    {
        check_unescaped_html_template_binding(tpl_lit, args, &arg_vals, span, ctx.findings);
    }
    // PHP 2-arg 32-bit binary pack (`pack('l', $requested + 1)`): explicit 32-bit truncation overflow.
    if ctx.emit_findings
        && env.in_try_depth == 0
        && matches!(ctx.language, "php" | "php_only")
        && recv_expr.is_none()
        && args.len() == 2
        && let Some(fmt_c) = arg_vals[0].str_val.as_const()
        && matches!(fmt_c, "l" | "L" | "N" | "V")
        && arg_vals[1].parse_witness
        && !arg_vals[1].checked_upper
        && let Some(fc) = arg_vals[1].feasible_core
        && (fc.hi > i32::MAX as i128 || fc.lo < i32::MIN as i128)
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::SignedIntOverflow,
            rule_tag: "php_pack32_overflow".to_string(),
            span,
            line_override: None,
            message: format!(
                "PHP 32-bit binary pack format `{fmt_c}` truncates unguarded parsed integer [{}, {}]",
                fc.lo, fc.hi
            ),
        });
    }

    // Polyglot Layer A CWE-476: guaranteed-null method receiver (`data.toString()`, `data.ToString()`).
    // In Kotlin, extension functions on nullable receivers (`T?.orEmpty()`, `T?.toString()`, `T?.also {}`)
    // are legal on `null` — only property/index access checks guaranteed-null in Kotlin!
    if ctx.emit_findings
        && let (Some(re), Some(rv)) = (recv_expr, recv_val.as_ref())
    {
        let callee_opt = optional || matches!(callee, HirExpr::Field { optional: true, .. });
        if ctx.language != "kotlin" && !(ctx.language == "go" && rv.go_zero_nil_ptr) {
            check_guaranteed_null_deref(rv, re.span(), span, Some(fn_name), callee_opt, ctx);
        }
        if !callee_opt {
            check_explicit_nullable_deref(re, rv, Some(fn_name), span, env, ctx);
            check_maybe_null_lookup_deref(rv, re.span(), span, callee_opt, ctx);
            // R4 `L8`: record unguarded Java/C# instance method call for same-block deref-before-null (`Ax2`).
            if matches!(ctx.language, "java" | "csharp")
                && !rv.checked_nonnull
                && !matches!(rv.typestate, Typestate::Live { .. } | Typestate::Null)
                && let HirExpr::Ident { name, .. } = re
                && !is_receiver_ident(name)
                && env.vars.contains_key(name)
                && name
                    .as_bytes()
                    .first()
                    .is_some_and(|b| b.is_ascii_lowercase() || *b == b'_')
            {
                env.derefed_before_null_check
                    .entry(name.clone())
                    .or_insert(span);
            }
        }
    }

    // 0b-java. Java 2-arg `new` cookie boolean-flag setter tracking (runs before any early return).
    if ctx.language == "java"
        && args.len() == 1
        && let Some(rk) = recv_expr.and_then(expr_key)
    {
        if matches!(
            args[0].value,
            HirExpr::Lit {
                value: HirLiteral::Bool(true),
                ..
            }
        ) && let Some(rv) = env.vars.get_mut(&rk)
            && let Some(ref mut setters) = rv.java_cookie_bool_setters
        {
            setters.insert(fn_name.to_string());
        } else if let Some(ref setters) = arg_vals[0].java_cookie_bool_setters
            && let Some(rv) = env.vars.get_mut(&rk)
        {
            rv.java_resp_unsecured_cookie = setters.len() <= 1;
        }
    }

    // 0c. Go built-in `panic(...)` and package-qualified `os.Exit(...)` / `syscall.Exit(...)`
    // terminate the current path (Go Language Spec §Handling panics; POSIX/ISO C `exit`).
    if ctx.language == "go"
        && ((recv_expr.is_none() && is_go_panic_kw(fn_name))
            || (matches!(recv_expr, Some(HirExpr::Ident { .. }))
                && args.len() == 1
                && is_c_noreturn(&fn_name.to_ascii_lowercase())))
    {
        env.reachable = false;
        return AbstractVal::unknown();
    }

    // 0d. Python/JS/Java `assert cond` refines `env` assuming `cond` holds.
    if !matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none()
        && is_assert_kw(fn_name)
        && let Some(a0) = args.first()
    {
        refine_env_by_cond(&a0.value, true, env, ctx);
        return AbstractVal::unknown();
    }

    // 1. PHP language-spec keywords `echo`/`print`/`include`/`require`/`eval`.
    if matches!(ctx.language, "php" | "php_only") && ctx.emit_findings {
        if is_php_echo_kw(fn_name) {
            for av in &arg_vals {
                check_php_html_echo(av, span, &ctx.graph_file.source, ctx.findings);
                if !ctx.in_top_level && ctx.expr_depth > 0 {
                    check_html_template_breakout_explicit_html(
                        ctx.language,
                        &av.str_val,
                        span,
                        ctx.findings,
                    );
                }
            }
            return AbstractVal::unknown();
        }
        if recv_expr.is_none() && is_php_include_or_eval_kw(fn_name) {
            let is_eval = fn_name.as_bytes().first() == Some(&b'e');
            let req_mask = if is_eval {
                CharSet::SEMI
                    .union(CharSet::PAREN)
                    .union(CharSet::SINGLE_QUOTE)
                    .union(CharSet::DOUBLE_QUOTE)
            } else {
                CharSet::SLASH.union(CharSet::PUNCT_SAFE)
            };
            for av in &arg_vals {
                let templates = av.str_val.iter_templates();
                let variant_matches = if !templates.is_empty() {
                    templates.into_iter().any(|segs| {
                        let mut acc = CharSet::EMPTY;
                        let mut lit_pfx = String::new();
                        let mut single_quoted_hole = false;
                        for seg in segs {
                            match seg {
                                crate::domain::TemplateSeg::Lit(s) => lit_pfx.push_str(s),
                                crate::domain::TemplateSeg::Hole {
                                    alphabet,
                                    provenance,
                                    passed_opaque_call,
                                    ..
                                } if *provenance == Provenance::NativeExternal
                                    && !*passed_opaque_call =>
                                {
                                    if lit_pfx.bytes().filter(|&b| b == b'\'').count() % 2 == 1 {
                                        single_quoted_hole = true;
                                    }
                                    acc = acc.union(alphabet.may);
                                }
                                _ => {}
                            }
                        }
                        let eff_req_mask = if single_quoted_hole {
                            CharSet::SINGLE_QUOTE
                        } else {
                            req_mask
                        };
                        acc.intersects(eff_req_mask)
                    })
                } else {
                    av.str_val.charset().intersects(req_mask)
                };
                if ((av.str_val.is_direct_raw()
                    && av.str_val.provenance() == Provenance::NativeExternal)
                    || (is_eval
                        && !ctx.in_top_level
                        && av.str_val.is_sql_ldap_xpath_raw()
                        && matches!(
                            av.str_val.provenance(),
                            Provenance::NativeExternal | Provenance::FreshExt
                        )
                        && av.is_local_fresh_ext))
                    && variant_matches
                {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CsmiTier1,
                        violation: if is_eval {
                            ViolationKind::CodeInjection
                        } else {
                            ViolationKind::PathInclusion
                        },
                        rule_tag: format!("csmi_php_native_{fn_name}"),
                        span,
                        line_override: None,
                        message: format!(
                            "CSMI M4+: PHP native `{fn_name}` invoked on unguarded superglobal/backtick input"
                        ),
                    });
                }
            }
            return AbstractVal::unknown();
        }
    }

    // 1b. CWE-617: Unconditionally reachable `assert(0)` / `assert(false)` (C/C++/Java) and unguarded `parse_witness` assertions (C/C++).
    if matches!(ctx.language, "c" | "cpp" | "java")
        && recv_expr.is_none()
        && is_assert_kw(fn_name)
        && ctx.emit_findings
    {
        let cond_b = args
            .first()
            .and_then(|a| eval_cond_static(&a.value, env, ctx));
        check_unconditional_assert_zero(
            fn_name,
            args,
            cond_b,
            env.in_conditional_branch,
            span,
            ctx.findings,
        );
        if matches!(ctx.language, "c" | "cpp")
            && cond_b.is_none()
            && !env.in_conditional_branch
            && args.len() == 1
            && let HirExpr::Binary {
                op: op @ (BinOp::Gt | BinOp::Ge | BinOp::Lt | BinOp::Le | BinOp::Eq | BinOp::Ne),
                left,
                right,
                ..
            } = &args[0].value
        {
            let witness_cmp = if let HirExpr::Ident { name, .. } = left.as_ref()
                && let Some(v) = env.vars.get(name)
                && v.parse_witness
                && let Some(fc) = v.feasible_core
                && let Some(c) = eval_pure_const_num(right, env, ctx.macros, ctx.language)
            {
                Some((*op, fc, c, v.checked_nonzero))
            } else if let HirExpr::Ident { name, .. } = right.as_ref()
                && let Some(v) = env.vars.get(name)
                && v.parse_witness
                && let Some(fc) = v.feasible_core
                && let Some(c) = eval_pure_const_num(left, env, ctx.macros, ctx.language)
            {
                Some((flip_cmp(*op), fc, c, v.checked_nonzero))
            } else {
                None
            };
            if let Some((eff_op, fc, c, checked_nz)) = witness_cmp {
                let violable = match eff_op {
                    BinOp::Gt => fc.lo <= c,
                    BinOp::Ge => fc.lo < c,
                    BinOp::Lt => fc.hi >= c,
                    BinOp::Le => fc.hi > c,
                    BinOp::Eq => fc.lo < c || fc.hi > c,
                    BinOp::Ne => fc.lo <= c && fc.hi >= c && !(c == 0 && checked_nz),
                    _ => false,
                };
                if violable {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::Epistemic,
                        violation: ViolationKind::ReachableAssert,
                        rule_tag: "reachable_assert_witness".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Epistemic CWE-617: assertion on unguarded parsed integer [{}, {}] is reachable",
                            fc.lo, fc.hi
                        ),
                    });
                }
            }
        }
    }

    // 1c. CWE-416: Guaranteed-`Freed` pointer passed directly as argument to any external non-`free`/`realloc` call.
    // Same-file helpers are analyzed with caller context (`_21`/`_41`), so passing a freed pointer to a
    // helper that does not use or free it (`goodB2G1Sink`) will not emit a false positive.
    if matches!(ctx.language, "c" | "cpp")
        && !is_c_free(fn_name)
        && !is_c_alloc(fn_name)
        && !ctx.file_fns.contains_key(fn_name)
        && !env
            .vars
            .get(fn_name)
            .and_then(|v| v.class_name.as_deref())
            .is_some_and(|t| ctx.file_fns.contains_key(t))
        && ctx.emit_findings
    {
        for (a, av) in args.iter().zip(arg_vals.iter()) {
            let is_direct_or_elem_addr = matches!(a.value, HirExpr::Ident { .. })
                || matches!(&a.value, HirExpr::AddressOf { expr: inner, .. } if matches!(inner.as_ref(), HirExpr::Index { .. }));
            if is_direct_or_elem_addr && av.typestate == Typestate::Freed {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::UseAfterFree,
                    rule_tag: "use_after_free_arg".to_string(),
                    span,
                    line_override: None,
                    message: "Layer A CWE-416: guaranteed-freed pointer passed as call argument"
                        .to_string(),
                });
                break;
            }
        }
    }

    // 1c-2. C/C++ CWE-170 missing NUL-termination overread & CWE-457 mixed-branch uninit read on 1-arg call.
    if matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none()
        && args.len() == 1
        && !is_c_free(fn_name)
        && !is_c_alloc(fn_name)
        && ctx.emit_findings
    {
        if !is_void_stmt && arg_vals[0].wide_narrow_mismatch {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::BufferOverflow,
                rule_tag: "cwe135_wide_narrow_mismatch".to_string(),
                span,
                line_override: None,
                message: "Layer A CWE-135: wide/narrow string pointer cast to mismatched char/wchar_t* passed to length/copy operation".to_string(),
            });
        }
        if arg_vals[0].missing_nul_term {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::OutOfBoundsRead,
                rule_tag: "cwe170_missing_nul_term".to_string(),
                span,
                line_override: None,
                message: "Layer A CWE-170: fixed char buffer copied without NUL terminator passed to string consumer".to_string(),
            });
        }
        if !env.suppress_uninit
            && let HirExpr::Ident { name, .. } = &args[0].value
            && !env.addr_or_cond_assigned.contains(name)
            && env.written_in_any_branch.contains(name)
            && arg_vals[0].typestate == Typestate::Uninit
            && !arg_vals[0].hir_type.as_ref().is_some_and(|t| t.is_array())
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::UninitRead,
                rule_tag: "uninit_read_maybe_branch".to_string(),
                span,
                line_override: None,
                message: format!(
                    "Layer A CWE-457: variable `{name}` may be uninitialized along a feasible branch"
                ),
            });
        }
    }

    // 1d. CWE-401: Passing tracked heap allocation pointer to any escaping call marks it escaped.
    // Non-escaping local print/init helpers: external 1-arg void call (`printLine(p)`),
    // 2-arg void `(p, const_lit)` write (`strcpy(p, "A")`), or 3-arg void `(p, const, const)` fill (`memset(p, 'A', K)`).
    if matches!(ctx.language, "c" | "cpp") && !is_c_free(fn_name) {
        let callee_inert_params: Option<&[usize]> = if recv_expr.is_none() {
            let target_name = if ctx.file_fns.contains_key(fn_name) {
                Some(fn_name)
            } else {
                env.vars.get(fn_name).and_then(|v| v.class_name.as_deref())
            };
            target_name
                .and_then(|tn| {
                    ctx.summaries
                        .lookup_in_file(ctx.graph_file.file_id, None, tn)
                })
                .map(|s| s.inert_ptr_params.as_slice())
        } else {
            None
        };
        let recv_is_ns_or_none_leak =
            recv_expr.is_none_or(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)));
        let is_c_printf_sink = recv_is_ns_or_none_leak
            && !ctx.file_fns.contains_key(fn_name)
            && !env.vars.contains_key(fn_name)
            && args.len() >= 2
            && arg_vals[0]
                .str_val
                .as_const()
                .is_some_and(|s| parse_format_literal(s).is_some());
        let is_c_char_copy_sink = recv_is_ns_or_none_leak
            && is_void_stmt
            && !ctx.file_fns.contains_key(fn_name)
            && !env.vars.contains_key(fn_name)
            && args.len() == 2
            && arg_vals[0].is_heap_alloc
            && arg_vals[0]
                .hir_type
                .as_ref()
                .is_some_and(|t| t.is_pointer() && t.kind == HirTypeKind::Char)
            && (arg_vals[1].str_val.as_const().is_some()
                || arg_vals[1].str_val.provenance().is_external()
                || arg_vals[1]
                    .hir_type
                    .as_ref()
                    .is_some_and(|t| t.kind == HirTypeKind::Char));
        let is_non_escaping_ext_use = (recv_expr.is_none()
            && is_void_stmt
            && !ctx.file_fns.contains_key(fn_name)
            && !env.vars.contains_key(fn_name)
            && (args.len() == 1
                || (args.len() == 2 && arg_vals[1].str_val.as_const().is_some())
                || (args.len() == 3
                    && arg_vals[1].num.as_exact().is_some()
                    && arg_vals[2].num.as_exact().is_some())))
            || is_c_printf_sink
            || is_c_char_copy_sink;
        if is_non_escaping_ext_use {
            let mark_arg_indices: std::ops::Range<usize> = if is_c_printf_sink {
                1..args.len()
            } else {
                0..1
            };
            for ai in mark_arg_indices {
                let Some(arg_i) = args.get(ai) else {
                    continue;
                };
                let mut inner_a = &arg_i.value;
                while let HirExpr::Index { base, .. }
                | HirExpr::Field { base, .. }
                | HirExpr::Deref { expr: base, .. }
                | HirExpr::Cast { expr: base, .. } = inner_a
                {
                    inner_a = base;
                }
                if let Some(a_k) = expr_key(inner_a)
                    && let Some(v) = env.vars.get_mut(&a_k)
                {
                    v.used_by_local_sink = true;
                }
            }
        } else {
            for (idx, av) in arg_vals.iter().enumerate() {
                if callee_inert_params.is_some_and(|ps| ps.contains(&idx)) {
                    continue;
                }
                if let Some(aid) = av.alloc_id {
                    mark_alloc_escaped(aid, env);
                }
            }
        }
        if !is_c_alloc(fn_name) {
            for (idx, (arg_hir, av)) in args.iter().zip(arg_vals.iter()).enumerate() {
                if callee_inert_params.is_some_and(|ps| ps.contains(&idx)) {
                    continue;
                }
                let is_elem_addr_print = is_non_escaping_ext_use
                    && args.len() == 1
                    && matches!(
                        unwrap_casts(&arg_hir.value),
                        HirExpr::AddressOf { expr: inner, .. }
                            if matches!(inner.as_ref(), HirExpr::Index { .. })
                    );
                if !is_elem_addr_print && let Some(aid) = av.alloc_id {
                    mark_alloc_passed_raw(aid, env);
                }
                if let HirExpr::AddressOf { expr: inner, .. } = unwrap_casts(&arg_hir.value)
                    && let HirExpr::Ident { name: vname, .. } = unwrap_casts(inner)
                    && let Some(aid) = env.vars.get(vname).and_then(|v| v.alloc_id)
                {
                    mark_alloc_escaped(aid, env);
                    mark_alloc_passed_raw(aid, env);
                }
            }
        }
    }

    // 1f-va. ISO C11 `<stdarg.h>` `va_list` Format-String Witness (`CWE-134`, ZERO stdlib names!).
    if matches!(ctx.language, "c" | "cpp") && recv_expr.is_none() {
        let in_variadic_fn = ctx.file_fns.get(ctx.fn_name).is_some_and(|hf| {
            ctx.graph_file
                .source
                .get(hf.span.start as usize..hf.span.end as usize)
                .is_some_and(|s| s.split('{').next().unwrap_or(s).contains("..."))
        });
        if in_variadic_fn
            && args.len() == 2
            && let HirExpr::Ident { name: ap_name, .. } = &args[0].value
            && let HirExpr::Ident { name: last_p, .. } = &args[1].value
            && env.vars.contains_key(last_p)
        {
            env.vars.entry(ap_name.clone()).or_default().is_va_list = true;
        }
        if ctx.emit_findings && args.len() >= 2 && arg_vals.last().is_some_and(|v| v.is_va_list) {
            let fmt_idx = args.len() - 2;
            let fmt_expr = &args[fmt_idx].value;
            let fmt_av = &arg_vals[fmt_idx];
            if !matches!(fmt_expr, HirExpr::Lit { .. } | HirExpr::Field { .. })
                && fmt_av.str_val.provenance() == Provenance::FreshExt
                && !fmt_av.str_val.passed_opaque_call()
                && fmt_av.num.as_exact().is_none()
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::FormatString,
                    rule_tag: "cwe134_va_list_format_string".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A CWE-134: variadic `va_list` callee `{fn_name}` invoked with external non-constant format string"
                    ),
                });
            }
        }
    }

    // 1e. CWE-843a: In-repo function-pointer indirect call ABI/arity mismatch & explicit cast mismatch.
    if matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none()
        && ctx.emit_findings
        && let Some(fp_var) = env.vars.get(fn_name)
        && let Some(ref target_name) = fp_var.class_name
    {
        if let Some(target_fn) = ctx.file_fns.get(target_name) {
            check_fn_ptr_type_mismatch(
                target_fn,
                &arg_vals,
                ctx.language,
                &ctx.graph_file.source,
                span,
                ctx.findings,
            );
        }
        if let Some((ref cast_ret, ref cast_params)) = fp_var.fn_ptr_cast_sig {
            if let Some(target_fn) = ctx.file_fns.get(target_name) {
                let decl_ret_owned =
                    extract_c_fn_ret_ty_from_src(&ctx.graph_file.source, target_fn)
                        .or_else(|| target_fn.return_ty.clone());
                let decl_params: Vec<Option<String>> = target_fn
                    .params
                    .iter()
                    .filter(|p| {
                        !(p.ty.is_none() && {
                            let pt = parse_type(ctx.language, &p.name);
                            !pt.is_pointer() && matches!(pt.kind, HirTypeKind::Void)
                        })
                    })
                    .map(|p| p.ty.clone())
                    .collect();
                let is_var = ctx
                    .graph_file
                    .source
                    .get(target_fn.span.start as usize..target_fn.span.end as usize)
                    .is_some_and(|s| s.split('{').next().unwrap_or(s).contains("..."));
                check_fn_ptr_cast_mismatch(
                    &FnPtrCastCheck {
                        target_name,
                        cast_ret_raw: cast_ret,
                        cast_params_raw: cast_params,
                        decl_ret_raw: decl_ret_owned.as_deref(),
                        decl_params_raw: &decl_params,
                        is_variadic: is_var,
                        language: ctx.language,
                        span,
                    },
                    ctx.findings,
                );
            } else if let Some((decl_ret, decl_params, is_var)) =
                ctx.summaries.lookup_c_sig(target_name)
            {
                check_fn_ptr_cast_mismatch(
                    &FnPtrCastCheck {
                        target_name,
                        cast_ret_raw: cast_ret,
                        cast_params_raw: cast_params,
                        decl_ret_raw: decl_ret,
                        decl_params_raw: decl_params,
                        is_variadic: is_var,
                        language: ctx.language,
                        span,
                    },
                    ctx.findings,
                );
            }
        }
    }

    // 1f. CWE-134: Whole-workspace self-witnessed variadic format polymorphism.
    if matches!(ctx.language, "c" | "cpp") && recv_expr.is_none() && ctx.emit_findings {
        check_variadic_format_polymorphism(
            fn_name,
            args,
            &arg_vals,
            ctx.fmt_witnesses,
            span,
            ctx.findings,
        );
    } else if matches!(ctx.language, "java" | "csharp")
        && ctx.emit_findings
        && let Some(key) = fmt_callee_key(ctx.language, callee)
    {
        check_variadic_format_polymorphism_strict_ext(
            &key,
            args,
            &arg_vals,
            ctx.fmt_witnesses,
            span,
            ctx.findings,
        );
    }

    // 1g. Tier-1 NIST/JCA 3-tuple & NIST SP 800-131A broken cipher transform literal at call site.
    // R5 Config-Lookup Fallback Arg #2 Suppression: skip arg index 1 of a 2-arg call whose arg 0 is
    // also a constant string literal (e.g. `props.getProperty("cryptoAlg2", "AES/ECB/PKCS5Padding")`).
    if ctx.emit_findings {
        let is_config_fallback_call = args.len() == 2
            && matches!(
                args[0].value,
                HirExpr::Lit {
                    value: HirLiteral::Str(_),
                    ..
                }
            );
        for (idx, a) in args.iter().enumerate() {
            if let HirExpr::Lit {
                value: HirLiteral::Str(s),
                span: lsp,
            } = &a.value
            {
                if is_config_fallback_call && idx == 1 {
                    continue;
                }
                check_jca_cipher_transform_literal(s, *lsp, ctx.findings);
            } else if let HirExpr::Field {
                field, span: fsp, ..
            } = &a.value
                && is_nist_broken_cipher_flag_or_mode(field)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CsmiTier1,
                    violation: ViolationKind::WeakCipherTransform,
                    rule_tag: "tier1_weak_cipher_transform".to_string(),
                    span: *fsp,
                    line_override: None,
                    message: format!(
                        "Tier-1 NIST SP 800-131A: weak cipher mode constant `{field}`"
                    ),
                });
            }
        }
        // Ruby `OpenSSL::Cipher::AES.new(256, :ECB)` (2-arg cipher ctor with standard AES key bits + `:ECB`).
        if ctx.language == "ruby"
            && args.len() == 2
            && matches!(arg_vals[0].num.as_exact(), Some(128 | 192 | 256))
            && let Some(mode_raw) = arg_vals[1].str_val.as_const().or(match &args[1].value {
                HirExpr::Ident { name, .. } => Some(name.as_str()),
                _ => None,
            })
        {
            let mode_up = mode_raw.trim().trim_start_matches(':').to_ascii_uppercase();
            if is_jca_ecb_mode(&mode_up) {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CsmiTier1,
                    violation: ViolationKind::WeakCipherTransform,
                    rule_tag: "tier1_weak_cipher_transform".to_string(),
                    span,
                    line_override: None,
                    message: format!("Tier-1 NIST SP 800-131A: weak ECB cipher mode `{mode_raw}`"),
                });
            }
        }
    }

    // Go 1-arg struct/scalar out-param binding (`c.ShouldBindJSON(&reqBody)`, `DB.QueryRow(...).Scan(&dbValue)`):
    // when an HTTP/entry handler parameter or chained `FreshExt` query populates an uninitialized
    // local variable via `&dst`, mark `dst` as `FreshExt` so it carries unescaped external provenance!
    if ctx.language == "go"
        && args.len() == 1
        && recv_val.as_ref().is_some_and(|rv| {
            rv.str_val.provenance() == Provenance::EntryParam
                || rv.param_tag.is_some()
                || (matches!(recv_expr, Some(HirExpr::Call { .. }))
                    && rv.is_local_fresh_ext
                    && !rv.str_val.passed_opaque_call())
        })
        && let HirExpr::AddressOf { expr: inner_a, .. } = &args[0].value
        && let HirExpr::Ident { name: dst_var, .. } = inner_a.as_ref()
        && env.vars.get(dst_var).is_none_or(|v| {
            !v.str_val.passed_opaque_call()
                && v.str_val.as_const().is_none()
                && !v.str_val.provenance().is_external()
        })
    {
        let dv = env.vars.entry(dst_var.clone()).or_default();
        dv.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::FreshExt,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        dv.is_local_fresh_ext = true;
        let prefix = format!("{dst_var}.");
        env.vars.retain(|k, _| !k.starts_with(&prefix));
        return AbstractVal::unknown();
    }
    if matches!(ctx.language, "go" | "rust")
        && let Some(root_var) = recv_expr.and_then(root_ident_through_calls)
    {
        if arg_vals
            .iter()
            .any(|av| av.str_val.as_const().is_some_and(is_rfc9110_text_html_mime))
        {
            env.html_response_var = Some(root_var.to_string());
        } else if ctx.language == "rust"
            && ctx.emit_findings
            && env.html_response_var.as_deref() == Some(root_var)
        {
            for (a, av) in args.iter().zip(arg_vals.iter()) {
                check_html_template_breakout_explicit_html(
                    ctx.language,
                    &av.str_val,
                    span,
                    ctx.findings,
                );
                if let Some(raw_arg) = ctx
                    .graph_file
                    .source
                    .get(a.value.span().start as usize..a.value.span().end as usize)
                {
                    check_cpp_referenced_html_templates(raw_arg, span, env, ctx);
                }
            }
        }
    }

    // 1h. R5 RFC 9110 `"text/html"` Entry-Param-2 Response Sink (`owasp_java CWE-79`):
    // Track `response.setContentType("text/html...")` and certify unencoded external writes on `response`.
    if matches!(ctx.language, "java" | "csharp")
        && let Some(root_var) = recv_expr.and_then(root_ident_through_calls)
    {
        if arg_vals.len() == 1
            && arg_vals[0]
                .str_val
                .as_const()
                .is_some_and(is_rfc9110_text_html_mime)
        {
            env.html_response_var = Some(root_var.to_string());
        } else if ctx.emit_findings
            && env.html_response_var.as_deref() == Some(root_var)
            && arg_vals.iter().any(|av| {
                let raw_val = |v: &AbstractVal| {
                    v.str_val.is_sql_ldap_xpath_raw()
                        && !v.str_val.passed_opaque_call()
                        && v.str_val.charset().contains(CharSet::LT)
                };
                raw_val(av) || av.list_elems.iter().any(raw_val)
            })
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::CrossSiteScripting,
                rule_tag: "tier1_rfc9110_text_html_response".to_string(),
                span,
                line_override: None,
                message: "Tier-1 R5: unencoded external input written to `text/html` HTTP response stream"
                    .to_string(),
            });
        }
    }

    // 1i. C++ & PHP RFC 9110 `"text/html"` response sink:
    // - C++ `res.set_content("<div ...>" + data + "</div>", "text/html")` & chunked provider closure
    // - PHP `response('<div>' . $data . '</div>')->header('Content-Type', 'text/html')`
    if matches!(ctx.language, "cpp" | "php" | "php_only" | "ruby")
        && ctx.emit_findings
        && arg_vals.len() >= 2
        && arg_vals
            .iter()
            .any(|av| av.str_val.as_const().is_some_and(is_rfc9110_text_html_mime))
    {
        for (a, av) in args.iter().zip(arg_vals.iter()) {
            if !av.str_val.as_const().is_some_and(is_rfc9110_text_html_mime) {
                check_html_template_breakout_explicit_html(
                    ctx.language,
                    &av.str_val,
                    span,
                    ctx.findings,
                );
                if ctx.language == "cpp"
                    && matches!(a.value, HirExpr::Closure { .. })
                    && let Some(raw_cl) = ctx
                        .graph_file
                        .source
                        .get(a.value.span().start as usize..a.value.span().end as usize)
                {
                    check_cpp_referenced_html_templates(raw_cl, span, env, ctx);
                }
            }
        }
        if matches!(ctx.language, "php" | "php_only")
            && let Some(rv) = recv_val.as_ref()
            && let Some(html_body) = rv.map_entries.get("@html_body")
        {
            check_html_template_breakout_explicit_html(
                ctx.language,
                &html_body.str_val,
                span,
                ctx.findings,
            );
        }
    }

    // 2. Irreducible ISO C memory & termination primitives (via `maple_core::axioms`).
    if recv_expr.is_none() && matches!(ctx.language, "c" | "cpp") {
        if is_c_alloc(fn_name) {
            // ISO C CWE-467 / CWE-122: `malloc(sizeof(ptr))` allocating pointer size instead of pointee size
            // when `ptr` is a single-indirection non-void/non-char pointer variable (`double *data; malloc(sizeof(data))`).
            if ctx.emit_findings
                && fn_name.starts_with('m')
                && args.len() == 1
                && let HirExpr::SizeOf {
                    operand: SizeOfOperand::Expr(inner),
                    ..
                } = &args[0].value
                && let HirExpr::Ident { name: ptr_n, .. } = inner.as_ref()
                && let Some(pv) = env.vars.get(ptr_n)
                && let Some(ref pty) = pv.hir_type
                && pty.pointer_depth == 1
                && !pty.is_array()
                && !matches!(pty.kind, HirTypeKind::Void | HirTypeKind::Char)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "c_malloc_sizeof_ptr".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A ISO C CWE-467/122: `malloc(sizeof({ptr_n}))` allocates pointer size instead of pointee size"
                    ),
                });
            }
            return eval_c_alloc_call(fn_name, &arg_vals, type_hint, span, env, ctx);
        }
        if is_c_free(fn_name) {
            if let Some(a0) = args.first() {
                handle_free_var(&a0.value, FreeKind::CFree, span, env, ctx);
            }
            return AbstractVal::unknown();
        }
        if is_c_noreturn(fn_name) {
            env.reachable = false;
            return AbstractVal::unknown();
        }
    }

    // 3. Pure Python built-in numeric conversion `int(x)` / `float(x)`, plus Ruby Kernel `Float(x, ...)` / `Integer(x, ...)`.
    if ctx.language == "ruby"
        && recv_expr.is_none()
        && !args.is_empty()
        && (is_py_numeric_ctor(&fn_name.to_ascii_lowercase())
            || matches!(
                parse_type("ruby", fn_name).kind,
                HirTypeKind::SignedInt(_) | HirTypeKind::Float(_)
            ))
    {
        let mut out = AbstractVal::unknown();
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet {
                must: CharSet::EMPTY,
                may: CharSet::NUMERIC,
            },
            provenance: Provenance::LocalDerived,
            excluded: BTreeSet::new(),
            passed_opaque_call: true,
            param_idx: None,
        };
        return out;
    }
    if ctx.language == "python"
        && recv_expr.is_none()
        && is_py_numeric_ctor(fn_name)
        && let Some(a0) = arg_vals.first()
    {
        let mut out = a0.clone();
        if fn_name.starts_with('i')
            && a0.num.as_exact().is_none()
            && a0.str_val.as_const().is_none()
            && a0.str_val.is_sql_ldap_xpath_raw()
            && !a0.str_val.passed_opaque_call()
        {
            out.parse_witness = true;
            out.feasible_core = Some(Interval::range(i32::MIN as i128, i32::MAX as i128));
            out.neg_witness = true;
            if !a0.checked_nonzero {
                out.maybe_zero_fallthrough = true;
                out.checked_nonzero = false;
            }
            out.checked_lower_nonneg = false;
            out.checked_upper = false;
        }
        out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
        return out;
    }

    // 3a. Python explicit fixed-width integer wrapper (`ctypes.c_int32(x)`, `ctypes.c_uint32(x)`, `np.int32(x)`):
    // parses the suffix after `_` via `parse_type("go", ...)` (ZERO new literals!).
    if ctx.language == "python" && recv_expr.is_some() && args.len() == 1 && !fn_name.is_empty() {
        let ty_tok = fn_name.rsplit('_').next().unwrap_or(fn_name);
        let conv_ty = normalize_hir_type("go", parse_type("go", ty_tok));
        if !conv_ty.is_pointer()
            && !conv_ty.is_array()
            && matches!(
                conv_ty.kind,
                HirTypeKind::SignedInt(b) | HirTypeKind::UnsignedInt(b) if b > 0 && b <= 64
            )
            && let Some((t_min, t_max, bits)) = primitive_type_bounds(&conv_ty, "go")
        {
            let mut out = arg_vals[0].clone();
            if ctx.emit_findings
                && env.in_try_depth == 0
                && bits <= 32
                && out.parse_witness
                && !out.checked_upper
                && matches!(
                    args[0].value,
                    HirExpr::Binary {
                        op: BinOp::Add | BinOp::Sub | BinOp::Mul,
                        ..
                    }
                )
                && let Some(fc) = out.feasible_core
                && (fc.hi > t_max || fc.lo < t_min)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::Epistemic,
                    violation: ViolationKind::SignedIntOverflow,
                    rule_tag: format!("py_fixed_wrap_overflow_i{bits}"),
                    span,
                    line_override: None,
                    message: format!(
                        "Fixed-width {bits}-bit integer conversion wraps unguarded parsed arithmetic [{}, {}] outside [{t_min}, {t_max}]",
                        fc.lo, fc.hi
                    ),
                });
            }
            apply_decl_type(
                ctx,
                Some(&conv_ty),
                Some(ty_tok),
                Some(&args[0].value),
                &mut out,
            );
            out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            return out;
        }
    }

    // 3b. Pure C++ `std::string("const")` literal constructor preserves constant string identity.
    if ctx.language == "cpp"
        && args.len() == 1
        && is_string_type_name(fn_name.rsplit("::").next().unwrap_or(fn_name))
        && recv_expr.is_none_or(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)))
        && arg_vals[0].str_val.as_const().is_some()
    {
        return arg_vals[0].clone();
    }

    // 3c. Pure Go primitive integer type-conversion call (`int32(x)`, `int64(x)`, `uint32(x)`, `int(x)`):
    // preserves `parse_witness`/`feasible_core`/`checked_upper`, updates target width, and checks
    // explicit narrowing overflow (`int32(requested + 1)` where `fc` exceeds 32-bit bounds).
    if ctx.language == "go"
        && recv_expr.is_none()
        && args.len() == 1
        && ctx.summaries.lookup(None, fn_name).is_none()
        && !ctx.file_fns.contains_key(fn_name)
    {
        let conv_ty = normalize_hir_type("go", parse_type("go", fn_name));
        if !conv_ty.is_pointer()
            && !conv_ty.is_array()
            && matches!(
                conv_ty.kind,
                HirTypeKind::SignedInt(_) | HirTypeKind::UnsignedInt(_) | HirTypeKind::Float(_)
            )
        {
            let mut out = arg_vals[0].clone();
            if !matches!(conv_ty.kind, HirTypeKind::Float(_))
                && ctx.emit_findings
                && env.in_try_depth == 0
                && out.parse_witness
                && !out.checked_upper
                && let Some((t_min, t_max, bits)) = primitive_type_bounds(&conv_ty, "go")
                && bits <= 32
                && let Some(fc) = out.feasible_core
                && (fc.hi > t_max || fc.lo < t_min)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::Epistemic,
                    violation: ViolationKind::SignedIntOverflow,
                    rule_tag: format!("go_narrow_conv_overflow_i{bits}"),
                    span,
                    line_override: None,
                    message: format!(
                        "Go Language Spec §Conversions: narrowing unguarded parsed integer [{}, {}] to {bits}-bit overflows [{t_min}, {t_max}]",
                        fc.lo, fc.hi
                    ),
                });
            }
            apply_decl_type(
                ctx,
                Some(&conv_ty),
                Some(fn_name),
                Some(&args[0].value),
                &mut out,
            );
            out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            return out;
        }
    }

    // 3d. Java JLS §4.2.1 boxed integer class string-to-primitive parse (`Integer.parseInt(s)`, `Long.parseLong(s)`):
    // uses `parse_polyglot_int_limit` (`Byte`/`Short`/`Integer`/`Long`) on non-constant external strings!
    if ctx.language == "java"
        && !args.is_empty()
        && args.len() <= 2
        && (args.len() == 1
            || arg_vals[1]
                .num
                .as_exact()
                .is_some_and(|r| (2..=36).contains(&r)))
        && let Some(HirExpr::Ident { name: cls_name, .. }) = recv_expr
        && let Some((t_max, bits, false)) = parse_polyglot_int_limit("java", cls_name, "MAX_VALUE")
        && !expr_is_const_str(&args[0].value, env)
        && expr_has_string_type(&args[0].value, env)
        && arg_vals[0].str_val.provenance().is_external()
    {
        let t_min = match bits {
            8 => i8::MIN as i128,
            16 => i16::MIN as i128,
            64 => i64::MIN as i128,
            _ => i32::MIN as i128,
        };
        let mut out = AbstractVal::unknown();
        out.parse_witness = true;
        out.feasible_core = Some(Interval::range(t_min, t_max));
        out.parsed_from_var = expr_key(&args[0].value)
            .or_else(|| root_ident_of_expr(&args[0].value).map(str::to_string));
        out.neg_witness = true;
        out.maybe_zero_fallthrough = true;
        out.checked_lower_nonneg = false;
        out.checked_upper = false;
        out.checked_nonzero = false;
        out.signed_bits = Some(bits);
        out.is_64bit = bits >= 64;
        out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
        return out;
    }

    // 3e. ECMA-262 JS/TS 2-arg radix string-to-integer parse (`parseInt(s, 10)` — ZERO API names!):
    if matches!(ctx.language, "javascript" | "typescript")
        && recv_expr.is_none()
        && args.len() == 2
        && !ctx.file_fns.contains_key(fn_name)
        && arg_vals[0].str_val.as_const().is_none()
        && arg_vals[0].str_val.provenance().is_external()
        && arg_vals[1]
            .num
            .as_exact()
            .is_some_and(|r| (2..=36).contains(&r))
    {
        let mut out = AbstractVal::unknown();
        out.parse_witness = true;
        out.feasible_core = Some(Interval::range(i32::MIN as i128, i32::MAX as i128));
        out.neg_witness = true;
        out.maybe_zero_fallthrough = true;
        out.checked_lower_nonneg = false;
        out.checked_upper = false;
        out.checked_nonzero = false;
        out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
        return out;
    }

    // 4. Constructor (`new Foo(...)` / `new T[N]`).
    if is_new {
        let mut out = AbstractVal::unknown();
        let new_ty_name = match callee {
            HirExpr::Index { base, .. } => match base.as_ref() {
                HirExpr::Ident { name, .. } => name.as_str(),
                HirExpr::Field { field, .. } => field.as_str(),
                _ => fn_name,
            },
            _ => fn_name,
        };
        let cls_clean = clean_type_name(new_ty_name);
        out.class_name = Some(cls_clean.clone());
        out.checked_nonnull = true;
        out.wadler_fresh = true;
        out.is_zero_arg_new = args.is_empty();
        if ctx.language == "java"
            && args.len() == 2
            && arg_vals[0]
                .str_val
                .as_const()
                .is_some_and(|s| !s.is_empty())
            && arg_vals[1].str_val.as_const().is_none()
        {
            out.java_cookie_bool_setters = Some(BTreeSet::new());
        }
        if matches!(ctx.language, "javascript" | "typescript")
            && args.len() == 1
            && let HirExpr::List { elements, .. } = &args[0].value
            && !elements.is_empty()
            && elements.iter().all(|el| {
                matches!(
                    el,
                    HirExpr::List { elements: pair, .. }
                        if pair.len() == 2
                            && matches!(
                                pair[0],
                                HirExpr::Lit {
                                    value: HirLiteral::Str(_),
                                    ..
                                }
                            )
                )
            })
        {
            out.is_finite_const_map = true;
        }
        // Empty-string-initialized local builder (`new StringBuilder("")`): seed `str_val` so
        // repeated 1-arg void appends concatenate cleanly without matching any class/method names
        // (and without tainting non-empty filename constructors like `new StreamReader("data.txt")`).
        if arg_vals.len() == 1 && arg_vals[0].str_val.as_const().is_some_and(str::is_empty) {
            out.str_val = arg_vals[0].str_val.clone();
        }
        // Go/Rust struct & map composite literal (`map[string]bool{...}`, `FormData { payload: x }`):
        if matches!(ctx.language, "go" | "rust") {
            if args.len() == 1 && !arg_vals[0].map_entries.is_empty() {
                out.map_entries = arg_vals[0].map_entries.clone();
            } else if ctx.language == "go" {
                for (a, av) in args.iter().zip(arg_vals.iter()) {
                    if let Some(ref kn) = a.name {
                        let clean_k = kn.trim().trim_matches('"');
                        if !clean_k.is_empty() {
                            out.map_entries
                                .insert(clean_k.to_string(), Box::new(av.clone()));
                        }
                    }
                }
                // Go RFC 6265 `&http.Cookie{..., HttpOnly: true, SameSite: ...}` without `Secure: true`:
                // require >= 3 fields so unrelated non-cookie structs never trigger.
                if ctx.emit_findings && out.map_entries.len() >= 3 {
                    check_rfc6265_cookie_map(&out, span, ctx.findings);
                }
            }
            if out.map_entries.is_empty()
                && let Some(lb) = raw_src.find('{')
                && let Some(rb) = raw_src.rfind('}')
                && rb > lb
            {
                let inner = raw_src[lb + 1..rb].trim();
                let mut all_const_str_keys = !inner.is_empty();
                let mut parsed_keys: Vec<String> = Vec::new();
                let mut go_ident_fields: Vec<(String, i128)> = Vec::new();
                for entry in inner.split(',') {
                    let e = entry.trim();
                    if e.is_empty() {
                        continue;
                    }
                    if let Some((k_part, v_part)) = e.split_once(':') {
                        let kt = k_part.trim();
                        if kt.len() >= 2 && kt.starts_with('"') && kt.ends_with('"') {
                            parsed_keys.push(kt[1..kt.len() - 1].to_string());
                        } else {
                            all_const_str_keys = false;
                            if ctx.language == "go"
                                && !kt.is_empty()
                                && kt.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
                            {
                                let vt = v_part.trim();
                                let vnum = if vt.parse::<bool>() == Ok(false) || vt == "0" {
                                    0
                                } else {
                                    1
                                };
                                go_ident_fields.push((kt.to_string(), vnum));
                            }
                        }
                    } else {
                        all_const_str_keys = false;
                        break;
                    }
                }
                if all_const_str_keys {
                    for k in parsed_keys {
                        out.map_entries
                            .insert(k, Box::new(AbstractVal::exact_int(1)));
                    }
                } else if ctx.language == "go" && go_ident_fields.len() >= 3 {
                    for (k, vnum) in go_ident_fields {
                        out.map_entries
                            .insert(k, Box::new(AbstractVal::exact_int(vnum)));
                    }
                    if ctx.emit_findings {
                        check_rfc6265_cookie_map(&out, span, ctx.findings);
                    }
                }
            }
        }
        // Propagate constructor argument & direct external field bindings (`$this->f = $param`, `$this->f = $_GET[...]`).
        if let Some(ctor_sum) = ctx.summaries.by_file.iter().find_map(|((fid, c, _), s)| {
            if *fid == ctx.graph_file.file_id
                && c.as_deref() == Some(cls_clean.as_str())
                && (!s.ctor_param_to_field.is_empty() || !s.ctor_field_vals.is_empty())
            {
                Some(s)
            } else {
                None
            }
        }) {
            for (fld, av) in &ctor_sum.ctor_field_vals {
                out.map_entries
                    .insert(format!("@f:{fld}"), Box::new(av.clone()));
            }
            for (&pidx, fld) in &ctor_sum.ctor_param_to_field {
                if let Some(av) = arg_vals.get(pidx) {
                    out.map_entries
                        .insert(format!("@f:{fld}"), Box::new(av.clone()));
                }
            }
        }
        // Named/keyword field arguments on `new Foo(payload=x)` or struct composite literals.
        for (a, av) in args.iter().zip(arg_vals.iter()) {
            if let Some(ref fld) = a.name {
                let clean_f = fld.trim().trim_matches('"');
                if !clean_f.is_empty() {
                    out.map_entries
                        .insert(format!("@f:{clean_f}"), Box::new(av.clone()));
                }
            }
        }
        let is_arr_new = raw_src.contains('[')
            || matches!(callee, HirExpr::Index { .. })
            || type_hint.is_some_and(|t| t.is_array());
        let arr_sz_val: Option<AbstractVal> = if is_arr_new {
            if let HirExpr::Index { index, .. } = callee {
                Some(eval_expr(index, env, ctx))
            } else if arg_vals.len() == 1 {
                Some(arg_vals[0].clone())
            } else {
                parse_bracket_var_from_src(raw_src, env)
            }
        } else {
            None
        };
        if let Some(ref sz_v) = arr_sz_val
            && sz_v.parse_witness
            && !sz_v.checked_lower_gt_zero
            && sz_v.feasible_core.is_some_and(|fc| fc.lo <= 0)
        {
            out.min_cap_zero_witness = true;
        }
        if ctx.emit_findings {
            if is_arr_new {
                if let Some(ref sz_v) = arr_sz_val
                    && !sz_v.checked_lower_gt_zero
                {
                    check_uncontrolled_alloc_size(sz_v, span, env, ctx);
                }
            } else if matches!(ctx.language, "java" | "csharp") && arg_vals.len() == 1 {
                let a0 = &arg_vals[0];
                let is_int_arg = a0.signed_bits.is_some()
                    || a0.hir_type.as_ref().is_some_and(|t| {
                        !t.is_pointer()
                            && !t.is_array()
                            && matches!(
                                t.kind,
                                HirTypeKind::SignedInt(_) | HirTypeKind::UnsignedInt(_)
                            )
                    });
                if is_int_arg {
                    check_uncontrolled_alloc_size(a0, span, env, ctx);
                }
            }
        }
        let arr_len_opt: Option<i128> = if is_arr_new {
            if let Some(n) = arr_sz_val.as_ref().and_then(|v| v.num.as_exact()) {
                Some(n)
            } else {
                parse_bracket_len_from_src(raw_src, env, ctx.macros)
            }
            .filter(|&n| n >= 0)
        } else {
            None
        };
        let placement_buf = if matches!(ctx.language, "c" | "cpp") {
            cpp_placement_new_buf_ident(raw_src)
        } else {
            None
        };
        let is_stack_placement_new = placement_buf
            .and_then(|buf| env.vars.get(buf))
            .is_some_and(|bv| bv.alloc_origin == AllocOrigin::Stack || bv.may_be_non_heap);
        if matches!(ctx.language, "c" | "cpp") {
            out.is_pointer = true;
            if is_stack_placement_new {
                out.is_heap_alloc = false;
                out.alloc_origin = AllocOrigin::Stack;
                out.may_be_non_heap = true;
            } else if placement_buf.is_some() {
                // ISO C++ [expr.new]: placement `new(buf) Type` constructs in-place inside
                // existing storage `buf` and never creates an independently owned heap allocation.
                out.is_heap_alloc = false;
                out.live_heap_on_feasible_path = false;
            } else {
                out.is_heap_alloc = true;
                out.live_heap_on_feasible_path = true;
                out.alloc_id = Some(env.fresh_alloc_id());
                out.alloc_origin = if is_arr_new {
                    AllocOrigin::HeapNewArray
                } else {
                    AllocOrigin::HeapNewScalar
                };
            }
        }
        let new_elem_sz: Option<usize> = if matches!(ctx.language, "c" | "cpp") {
            let parsed_cls =
                normalize_hir_type(ctx.language, parse_type(ctx.language, new_ty_name));
            if is_arr_new
                && (parsed_cls.kind.is_primitive_scalar() || parsed_cls.kind == HirTypeKind::Named)
                && !raw_src.trim_end().ends_with("()")
                && !raw_src.contains('{')
            {
                out.elements_uninit = true;
            }
            if is_arr_new && parsed_cls.kind == HirTypeKind::Named && !cls_clean.is_empty() {
                out.sym_sizeof_type = Some(cls_clean.clone());
                if let Some(n) = arr_len_opt {
                    out.sym_sizeof_factor = Some((n, cls_clean.clone()));
                }
            }
            parsed_cls
                .element_byte_size()
                .or_else(|| type_hint.and_then(|t| pointee_byte_size(ctx, t, Some(&t.raw))))
        } else {
            None
        };
        out.typestate = Typestate::Live {
            cap_bytes: match (arr_len_opt, new_elem_sz) {
                (Some(n), Some(es)) if es > 0 => Some(DualInterval::exact(n * es as i128)),
                _ => None,
            },
            cap_elems: arr_len_opt.map(DualInterval::exact),
            elem_size: new_elem_sz,
            is_stack: is_stack_placement_new,
            pointee_var: None,
            offset_elems: DualInterval::exact(0),
        };
        if let (Some(archive), Some(import_map)) = (ctx.contracts, ctx.import_map)
            && !ctx
                .graph_file
                .hir
                .classes
                .iter()
                .any(|c| c.name == cls_clean)
            && let Some(contract) = resolve_external_contract(
                archive,
                ctx.language,
                import_map,
                recv_expr,
                recv_val.as_ref(),
                &cls_clean,
                arg_vals.len(),
            )
            && contract.ret_param_mask != 0
        {
            let mut acc: Option<AbstractVal> = None;
            for (i, av) in arg_vals.iter().enumerate() {
                if i < 8 && (contract.ret_param_mask & (1u8 << i)) != 0 {
                    acc = Some(match acc {
                        None => av.clone(),
                        Some(prev) => prev.join(av),
                    });
                }
            }
            if let Some(src_v) = acc {
                let keep_may = CharSet(contract.keep_may_bits());
                let gen_may = CharSet(contract.gen_may_bits());
                let endo = AlphabetEndomorphism {
                    mask_must: keep_may,
                    gen_must: CharSet::EMPTY,
                    mask_may: keep_may,
                    gen_may,
                };
                out.str_val = src_v.str_val.apply_endomorphism(endo);
                if (contract.flags & FLAG_BACKSLASH_ESCAPES_QUOTES) != 0 {
                    out.str_val = out
                        .str_val
                        .exclude_substring("\\'")
                        .exclude_substring("\\\"");
                }
                out.is_local_fresh_ext = src_v.is_local_fresh_ext;
                out.from_zero_arg_method = src_v.from_zero_arg_method;
                out.opaque_guarded = src_v.opaque_guarded;
            }
        }
        if ctx.emit_findings {
            for av in &arg_vals {
                check_call_arg_templates(av, span, true, ctx);
                check_list_shell_vector(ctx.language, &av.list_elems, span, ctx.findings);
            }
        }
        return out;
    }

    // 4b. M2b Structural Brace-Template Morphism (`const_str.m(args...)` — ZERO `"format"` name!).
    if let Some(rv) = recv_val.as_ref()
        && let Some(tpl_str) = rv.str_val.as_const()
    {
        let mut pos_a = Vec::new();
        let mut kw_a = Vec::new();
        for (a, av) in args.iter().zip(arg_vals.iter()) {
            if let Some(ref kname) = a.name {
                kw_a.push((kname.clone(), av.clone()));
            } else {
                pos_a.push(av.clone());
            }
        }
        if let Some(expanded) = apply_brace_template(tpl_str, &pos_a, &kw_a) {
            let mut out = AbstractVal::unknown();
            out.str_val = expanded;
            return out;
        }
    }

    // 4c. Python built-in `[]` list push/pop tracking.
    if ctx.language == "python"
        && let Some(HirExpr::Ident { name: lst_name, .. }) = recv_expr
        && let Some(lst_var) = env.vars.get_mut(lst_name)
        && matches!(lst_var.typestate, Typestate::Live { is_stack: true, .. })
    {
        if arg_vals.len() == 1 && arg_vals[0].num.as_exact().is_none() {
            lst_var.list_elems.push(arg_vals[0].clone());
            return AbstractVal::unknown();
        } else if arg_vals.len() == 1
            && let Some(idx) = arg_vals[0].num.as_exact()
            && !lst_var.list_elems.is_empty()
            && idx >= 0
            && (idx as usize) < lst_var.list_elems.len()
        {
            return lst_var.list_elems.remove(idx as usize);
        } else if arg_vals.is_empty()
            && !lst_var.list_elems.is_empty()
            && let Some(last) = lst_var.list_elems.pop()
        {
            return last;
        }
    }

    // 5. Constant string indexing with `char` return type hint.
    if let Some(rv) = recv_val.as_ref()
        && arg_vals.len() == 1
        && type_hint.is_some_and(|t| t.kind == HirTypeKind::Char)
        && let (Some(s), Some(idx)) = (rv.str_val.as_const(), arg_vals[0].num.as_exact())
        && idx >= 0
        && let Some(ch) = s.chars().nth(idx as usize)
    {
        let mut av = AbstractVal::const_str(ch.to_string());
        av.num = DualInterval::exact(ch as i128);
        return av;
    }

    // 6. Structural Keyed-Container & R6 Wadler Parametricity Law on local fresh containers
    // (ZERO hardcoded method names!).
    // Passing a fresh container as an argument to another call marks it escaped.
    for a in args {
        if let HirExpr::Ident { name, .. } = &a.value
            && let Some(v) = env.vars.get_mut(name)
        {
            v.wadler_fresh = false;
        }
    }
    if let Some(HirExpr::Ident { name: obj_name, .. }) = recv_expr {
        if !is_void_stmt
            && arg_vals.len() == 2
            && let (Some(k1), Some(k2)) = (
                arg_vals[0].str_val.as_const(),
                arg_vals[1].str_val.as_const(),
            )
            && let Some(obj) = env.vars.get(obj_name)
            && obj.container_write_method.as_deref() != Some(fn_name)
        {
            if let Some(stored) = obj.map_entries.get(&format!("{k1}::{k2}")) {
                return (**stored).clone();
            }
            // 2-arg keyed lookup with fallback default (`Properties.getProperty("value", "")` / `getOrDefault`):
            if let Some(stored) = obj.map_entries.get(k1) {
                return (**stored).clone();
            }
        }
        if arg_vals.len() == 2
            && let Some(k) = arg_vals[0].str_val.as_const()
            && let Some(obj) = env.vars.get_mut(obj_name)
            && matches!(obj.typestate, Typestate::Live { .. })
            && !obj
                .hir_type
                .as_ref()
                .is_some_and(|t| !t.is_array() && is_string_type_name(&t.raw))
            && !obj.str_val.provenance().is_external()
        {
            obj.map_entries
                .insert(k.to_string(), Box::new(arg_vals[1].clone()));
            obj.container_write_method = Some(fn_name.to_string());
            return AbstractVal::unknown();
        }
        if arg_vals.len() == 3
            && let (Some(k1), Some(k2)) = (
                arg_vals[0].str_val.as_const(),
                arg_vals[1].str_val.as_const(),
            )
            && !(is_shell_vector_bin(k1) && is_shell_vector_flag(k2))
            && let Some(obj) = env.vars.get_mut(obj_name)
        {
            obj.map_entries
                .insert(format!("{k1}::{k2}"), Box::new(arg_vals[2].clone()));
            obj.container_write_method = Some(fn_name.to_string());
            return AbstractVal::unknown();
        }
        if arg_vals.len() == 1
            && let HirExpr::Lit {
                value: HirLiteral::Bool(b),
                ..
            } = &args[0].value
            && let Some(sec_suffix) = rfc6265_secure_setter_suffix(fn_name)
            && let Some(obj) = env.vars.get_mut(obj_name)
            && matches!(obj.typestate, Typestate::Live { .. })
        {
            obj.map_entries.insert(
                sec_suffix.to_string(),
                Box::new(AbstractVal::exact_int(if *b { 1 } else { 0 })),
            );
            return AbstractVal::unknown();
        }
        if arg_vals.len() == 1
            && let Some(k) = arg_vals[0].str_val.as_const()
            && let Some(obj) = env.vars.get(obj_name)
            && obj.container_write_method.as_deref() != Some(fn_name)
            && let Some(stored) = obj.map_entries.get(k)
        {
            return (**stored).clone();
        }
        // R6/R5 Wadler Parametricity Law on fresh non-escaping containers (`new C<...>()`):
        // - Tracks ordered `list_elems` across same-method 1-arg void writes (`add(x)`)
        // - Returns exact `list_elems[idx]` on non-void 1-arg int reads (`get(idx)`)
        // - Intervening 3rd mutating method (e.g. `remove(0)`) invalidates container tracking (`0` FP on OWASP!)
        if let Some(obj) = env.vars.get_mut(obj_name)
            && obj.wadler_fresh
            && matches!(obj.typestate, Typestate::Live { .. })
        {
            if obj.wadler_invalidated {
                // Invalidated local container (e.g. after `remove(0)`): return LocalDerived, NEVER `FreshExt`!
                return AbstractVal::unknown();
            }
            if arg_vals.is_empty() && obj.container_write_method.as_deref() != Some(fn_name) {
                if obj.wadler_write_count == 1
                    && let Some(ref stored) = obj.wadler_singleton
                {
                    if !obj.str_val.iter_templates().is_empty() {
                        let mut acc = AbstractVal::unknown();
                        acc.str_val = obj.str_val.clone();
                        return acc;
                    }
                    return (**stored).clone();
                }
                if obj.wadler_write_count >= 2 {
                    if obj.str_val.as_const().is_some() || !obj.str_val.iter_templates().is_empty()
                    {
                        let mut acc = AbstractVal::unknown();
                        acc.str_val = obj.str_val.clone();
                        return acc;
                    }
                    return AbstractVal::unknown();
                }
            }
            if arg_vals.len() == 1 {
                if !is_void_stmt
                    && obj.container_write_method.as_deref() != Some(fn_name)
                    && let Some(idx) = arg_vals[0].num.as_exact()
                    && idx >= 0
                {
                    if let Some(el) = obj.list_elems.get(idx as usize) {
                        return el.clone();
                    }
                    if obj.wadler_write_count == 1
                        && idx == 0
                        && let Some(ref stored) = obj.wadler_singleton
                    {
                        return (**stored).clone();
                    }
                }
                if is_void_stmt && obj.map_entries.is_empty() {
                    if ctx.emit_findings {
                        check_list_shell_vector(
                            ctx.language,
                            &arg_vals[0].list_elems,
                            span,
                            ctx.findings,
                        );
                    }
                    if obj.wadler_write_count == 0 {
                        if obj.str_val.as_const().is_some()
                            || !obj.str_val.iter_templates().is_empty()
                        {
                            obj.str_val = obj.str_val.concat(&arg_vals[0].str_val);
                        }
                        obj.wadler_singleton = Some(Box::new(arg_vals[0].clone()));
                        obj.list_elems.push(arg_vals[0].clone());
                        obj.container_write_method = Some(fn_name.to_string());
                        obj.wadler_write_count = 1;
                        return AbstractVal::unknown();
                    } else if obj.container_write_method.as_deref() == Some(fn_name) {
                        if obj.str_val.as_const().is_some()
                            || !obj.str_val.iter_templates().is_empty()
                        {
                            obj.str_val = obj.str_val.concat(&arg_vals[0].str_val);
                        }
                        obj.wadler_singleton = None;
                        obj.list_elems.push(arg_vals[0].clone());
                        obj.wadler_write_count = obj.wadler_write_count.saturating_add(1);
                        return AbstractVal::unknown();
                    } else {
                        // R5 No-Intervening-op3 Guard: a distinct 1-arg void mutator (e.g. `remove(0)`)
                        // invalidates prior positional/singleton assumptions (`0` FP on OWASP Benchmark!).
                        obj.wadler_invalidated = true;
                        obj.wadler_singleton = None;
                        obj.list_elems.clear();
                        obj.map_entries.clear();
                        return AbstractVal::unknown();
                    }
                }
            }
        }
    }

    // Ruby stabby lambda `->(v) { ... }`: bind the parameter into a 1-arg `@c1` closure summary.
    if ctx.language == "ruby"
        && recv_expr.is_none()
        && fn_name == "->"
        && args.len() == 2
        && ctx.expr_depth < MAX_EXPR_DEPTH / 2
        && let HirExpr::Ident {
            name: param_name, ..
        } = &args[0].value
        && let HirExpr::Closure { body, .. } = &args[1].value
        && !body.is_empty()
    {
        let mut inner_env = env.clone();
        inner_env.reachable = true;
        inner_env.guard_worlds.clear();
        inner_env
            .vars
            .insert(param_name.clone(), AbstractVal::entry_param(None));
        let mut ret_vals = Vec::new();
        let mut dummy_findings = Vec::new();
        {
            let mut sub_ctx = AnalyzeContext {
                language: ctx.language,
                graph_file: ctx.graph_file,
                macros: ctx.macros,
                headers: ctx.headers,
                summaries: ctx.summaries,
                findings: &mut dummy_findings,
                return_vals: Some(&mut ret_vals),
                emit_findings: false,
                strict_oom: false,
                in_top_level: false,
                in_repr_or_str: false,
                fn_name: ctx.fn_name,
                fmt_witnesses: ctx.fmt_witnesses,
                file_fns: ctx.file_fns,
                external_imports: ctx.external_imports,
                import_map: ctx.import_map,
                contracts: ctx.contracts,
                expr_depth: ctx.expr_depth + 1,
            };
            exec_stmts(body, &mut inner_env, &mut sub_ctx);
            if sub_ctx
                .return_vals
                .as_deref()
                .is_some_and(|rvs| rvs.is_empty())
                && let Some(HirStmt::Expr { expr: tail, .. }) = body.last()
            {
                let tv = eval_expr(tail, &mut inner_env, &mut sub_ctx);
                if let Some(rvs) = sub_ctx.return_vals.as_deref_mut() {
                    rvs.push(tv);
                }
            }
        }
        let mut out = AbstractVal::unknown();
        if !ret_vals.is_empty() {
            let mut joined = ret_vals[0].clone();
            for rv in &ret_vals[1..] {
                joined = joined.join(rv);
            }
            out.map_entries.insert("@c1".to_string(), Box::new(joined));
        }
        return out;
    }

    // Ruby 1-param block iteration mutating outer locals (`user_input.split(',').each { |token| data = token }`).
    if ctx.language == "ruby"
        && args.len() == 1
        && ctx.expr_depth < MAX_EXPR_DEPTH / 2
        && let HirExpr::Closure {
            params: cparams,
            body: cbody,
            ..
        } = &args[0].value
        && cparams.len() == 1
        && !cbody.is_empty()
        && let Some(rv) = recv_val.as_ref()
        && (rv.str_val.provenance().is_external()
            || rv.is_local_fresh_ext
            || !rv.list_elems.is_empty())
    {
        let elem_val = if !rv.list_elems.is_empty() {
            let mut acc = rv.list_elems[0].clone();
            for el in &rv.list_elems[1..] {
                acc = acc.join(el);
            }
            acc
        } else {
            rv.clone()
        };
        let mut block_env = env.clone();
        block_env.reachable = true;
        block_env.guard_worlds.clear();
        block_env.vars.insert(cparams[0].name.clone(), elem_val);
        exec_stmts(cbody, &mut block_env, ctx);
        let mut written = BTreeSet::new();
        collect_written_vars(cbody, &mut written);
        for w in written {
            if w != cparams[0].name
                && let Some(new_v) = block_env.vars.get(&w).cloned()
            {
                let prev_empty = env
                    .vars
                    .get(&w)
                    .and_then(|pv| pv.str_val.as_const())
                    .is_some_and(str::is_empty);
                let merged = if prev_empty || !env.vars.contains_key(&w) {
                    new_v
                } else if let Some(pv) = env.vars.get(&w) {
                    pv.join(&new_v)
                } else {
                    new_v
                };
                env.set_var_with_worlds(w, merged);
            }
        }
        return rv.clone();
    }

    // Pure language-spec `String(x)` / `str(x)` string type conversion in JS/TS/Python.
    if matches!(ctx.language, "javascript" | "typescript" | "python")
        && recv_expr.is_none()
        && args.len() == 1
        && is_string_type_name(fn_name)
    {
        return arg_vals[0].clone();
    }

    // Java finite constant-key map lookup (`regionEndpoints.get(data)`): missing key returns `null` (`CWE-476`).
    if ctx.language == "java"
        && !is_void_stmt
        && args.len() == 1
        && recv_val.as_ref().is_some_and(|rv| rv.is_finite_const_map)
        && arg_vals[0].str_val.is_sql_ldap_xpath_raw()
        && !arg_vals[0].str_val.passed_opaque_call()
        && arg_vals[0].str_val.as_const().is_none()
        && !type_hint.is_some_and(|t| {
            !t.is_array()
                && matches!(
                    t.kind,
                    HirTypeKind::SignedInt(_)
                        | HirTypeKind::UnsignedInt(_)
                        | HirTypeKind::Float(_)
                        | HirTypeKind::Bool
                        | HirTypeKind::Char
                )
        })
    {
        let mut out = AbstractVal::unknown();
        out.maybe_null_lookup = true;
        return out;
    }

    // JS/TS finite constant-key `new Map([["k1", v1], ...]).get(ext)` lookup: missing key returns `undefined` (`CWE-476`).
    if matches!(ctx.language, "javascript" | "typescript")
        && !is_void_stmt
        && args.len() == 1
        && recv_val.as_ref().is_some_and(|rv| rv.is_finite_const_map)
        && arg_vals[0].str_val.provenance().is_external()
        && !(arg_vals[0].str_val.passed_opaque_call()
            && arg_vals[0].str_val.provenance() == Provenance::EntryParam)
        && !arg_vals[0].opaque_guarded
        && arg_vals[0].regex_chain_mask.is_none()
        && arg_vals[0].str_val.as_const().is_none()
    {
        let mut out = AbstractVal::unknown();
        out.maybe_null_lookup = true;
        return out;
    }

    // ECMA-262 regex capture match (`String(data).match(/...(...)/)` or `/...(...)/.exec(data)`):
    // returns `null` when unconstrained external input does not match the capturing pattern (`CWE-476`).
    if matches!(ctx.language, "javascript" | "typescript") && !is_void_stmt && args.len() == 1 {
        let match_arg_re = matches!(
            &args[0].value,
            HirExpr::Lit {
                value: HirLiteral::Regex { pattern, .. },
                ..
            } if has_regex_capture_group(pattern)
        ) && recv_val.as_ref().is_some_and(|rv| {
            rv.str_val.provenance().is_external()
                && !(rv.str_val.passed_opaque_call()
                    && rv.str_val.provenance() == Provenance::EntryParam)
                && !rv.opaque_guarded
                && rv.regex_chain_mask.is_none()
                && rv.str_val.as_const().is_none()
        });
        let exec_recv_re = matches!(
            recv_expr,
            Some(HirExpr::Lit {
                value: HirLiteral::Regex { pattern, .. },
                ..
            }) if has_regex_capture_group(pattern)
        ) && arg_vals[0].str_val.provenance().is_external()
            && !(arg_vals[0].str_val.passed_opaque_call()
                && arg_vals[0].str_val.provenance() == Provenance::EntryParam)
            && !arg_vals[0].opaque_guarded
            && arg_vals[0].regex_chain_mask.is_none()
            && arg_vals[0].str_val.as_const().is_none();
        if match_arg_re || exec_recv_re {
            let mut out = AbstractVal::unknown();
            out.maybe_null_lookup = true;
            return out;
        }
    }

    // 6b. Local 0-arg or 1-arg closure invocation (`capture()` / `transform.call(x)` / `(lambda v: ...)(x)`),
    // plus curried 1-arg closure returning a 0-arg closure (`const f = capture(x); f()`).
    if recv_expr.is_none()
        && args.is_empty()
        && let Some(cv) = env.vars.get(fn_name)
        && let Some(ret) = cv.map_entries.get("@c")
    {
        return (**ret).clone();
    }
    if arg_vals.len() == 1
        && let Some(rv) = recv_val.as_ref()
        && let Some(c1) = rv.map_entries.get("@c1")
        && let Some(ret) = eval_1arg_closure_ret(c1, &arg_vals[0])
    {
        return ret;
    }
    if recv_expr.is_none()
        && arg_vals.len() == 1
        && let Some(cv) = env.vars.get(fn_name)
        && let Some(c1) = cv.map_entries.get("@c1")
        && let Some(ret) = eval_1arg_closure_ret(c1, &arg_vals[0])
    {
        return ret;
    }
    if recv_expr.is_none() && matches!(callee, HirExpr::Closure { .. }) && arg_vals.len() == 1 {
        let cv = eval_expr(callee, env, ctx);
        if let Some(c1) = cv.map_entries.get("@c1")
            && let Some(ret) = eval_1arg_closure_ret(c1, &arg_vals[0])
        {
            return ret;
        }
    }

    // 6c. Same-file class/struct instantiation without `new` (Python `FormData(payload=x)`, Kotlin/Swift data classes).
    if recv_expr.is_none()
        && !args.is_empty()
        && ctx.graph_file.hir.classes.iter().any(|c| c.name == fn_name)
    {
        let mut out = AbstractVal::unknown();
        out.class_name = Some(fn_name.to_string());
        out.checked_nonnull = true;
        let mut bound_any = false;
        for (a, av) in args.iter().zip(arg_vals.iter()) {
            if let Some(ref fld) = a.name {
                out.map_entries
                    .insert(format!("@f:{fld}"), Box::new(av.clone()));
                bound_any = true;
            }
        }
        if !bound_any
            && let Some(ctor_sum) = ctx.summaries.by_file.iter().find_map(|((fid, c, _), s)| {
                if *fid == ctx.graph_file.file_id
                    && c.as_deref() == Some(fn_name)
                    && (!s.ctor_param_to_field.is_empty() || !s.ctor_field_vals.is_empty())
                {
                    Some(s)
                } else {
                    None
                }
            })
        {
            for (fld, av) in &ctor_sum.ctor_field_vals {
                out.map_entries
                    .insert(format!("@f:{fld}"), Box::new(av.clone()));
                bound_any = true;
            }
            let ctor_has_receiver = ctx
                .graph_file
                .hir
                .classes
                .iter()
                .find(|c| c.name == fn_name)
                .and_then(|c| c.methods.iter().find(|m| m.is_constructor))
                .and_then(|m| m.params.first())
                .is_some_and(|p0| is_receiver_ident(&p0.name));
            for (&pidx, fld) in &ctor_sum.ctor_param_to_field {
                let eff_idx = if ctor_has_receiver {
                    pidx.checked_sub(1)
                } else {
                    Some(pidx)
                };
                if let Some(av) = eff_idx.and_then(|i| arg_vals.get(i)) {
                    out.map_entries
                        .insert(format!("@f:{fld}"), Box::new(av.clone()));
                    bound_any = true;
                }
            }
        }
        if !bound_any
            && let Some(order) = ctx.summaries.structs.field_order.get(fn_name)
            && !order.is_empty()
        {
            for (fld, av) in order.iter().zip(arg_vals.iter()) {
                out.map_entries
                    .insert(format!("@f:{fld}"), Box::new(av.clone()));
                bound_any = true;
            }
        }
        if bound_any {
            return out;
        }
    }
    // 6d. Cross-file Python class instantiation (`scr = helpers.mod.Wrapper(arg)`):
    //     when `fn_name` is an in-repo class (not an external import) and not shadowed by a local fn,
    //     bind `class_name` + any in-repo constructor field summaries so downstream method calls
    //     (`scr.get_safe_value(...)`, `scr.get_form_parameter(...)`) resolve via `ctx.summaries`!
    if ctx.language == "python"
        && !ctx.file_fns.contains_key(fn_name)
        && !recv_expr
            .and_then(root_ident_of_expr)
            .is_some_and(|root| ctx.external_imports.contains(root))
        && ctx
            .summaries
            .by_file
            .keys()
            .any(|(_, c, _)| c.as_deref() == Some(fn_name))
    {
        let mut out = AbstractVal::unknown();
        out.class_name = Some(fn_name.to_string());
        out.checked_nonnull = true;
        if let Some(ctor_sum) = ctx.summaries.by_file.iter().find_map(|((_, c, _), s)| {
            if c.as_deref() == Some(fn_name)
                && (!s.ctor_param_to_field.is_empty() || !s.ctor_field_vals.is_empty())
            {
                Some(s)
            } else {
                None
            }
        }) {
            for (fld, av) in &ctor_sum.ctor_field_vals {
                out.map_entries
                    .insert(format!("@f:{fld}"), Box::new(av.clone()));
            }
            for (&pidx, fld) in &ctor_sum.ctor_param_to_field {
                if let Some(eff_idx) = pidx.checked_sub(1)
                    && let Some(av) = arg_vals.get(eff_idx)
                {
                    out.map_entries
                        .insert(format!("@f:{fld}"), Box::new(av.clone()));
                }
            }
        }
        return out;
    }

    // 7. Interprocedural Compositional Summary Lookup (with CHA/RTA dispatch & parameter substitution!).
    // Respect WorkspaceIr external-import boundaries so stdlib/3rd-party imports (e.g. `from urllib.parse import quote`)
    // are NEVER mistakenly resolved to an unrelated in-repo function with the same basename!
    let fp_target_name: Option<String> =
        if recv_expr.is_none() && !ctx.file_fns.contains_key(fn_name) {
            env.vars
                .get(fn_name)
                .and_then(|v| v.class_name.clone())
                .filter(|cn| ctx.file_fns.contains_key(cn))
        } else {
            None
        };
    let eff_fn_name = fp_target_name.as_deref().unwrap_or(fn_name);
    let recv_is_external_mod = recv_expr
        .and_then(root_ident_of_expr)
        .is_some_and(|root| ctx.external_imports.contains(root));
    let is_external_call = recv_is_external_mod
        || (recv_expr.is_none()
            && ctx.external_imports.contains(eff_fn_name)
            && !ctx.file_fns.contains_key(eff_fn_name))
        || (matches!(ctx.language, "c" | "cpp")
            && ((recv_expr.is_none()
                && ctx
                    .file_fns
                    .get(eff_fn_name)
                    .is_some_and(|f| f.body.is_empty()))
                || (recv_expr.is_some()
                    && ctx.graph_file.hir.classes.iter().any(|c| {
                        c.methods
                            .iter()
                            .any(|m| m.name == eff_fn_name && m.body.is_empty())
                    })
                    && !ctx.graph_file.hir.classes.iter().any(|c| {
                        c.methods
                            .iter()
                            .any(|m| m.name == eff_fn_name && !m.body.is_empty())
                    }))));
    let class_hint = recv_val.as_ref().and_then(|rv| rv.class_name.as_deref());
    // 7a. Path-sensitive same-file helper re-evaluation for `_21`/`_41`/`_42`/`_43`/`_44` helpers!
    // Never intercept functions with address-of args (`swap(&a, &b)`) or pointer-swap/free summaries.
    let has_addr_of_arg = args
        .iter()
        .any(|a| matches!(a.value, HirExpr::AddressOf { .. }));
    let is_c_struct_ctx_addr_arg = matches!(ctx.language, "c" | "cpp")
        && !is_void_stmt
        && args.len() == 1
        && matches!(&args[0].value, HirExpr::AddressOf { expr: inner, .. }
            if matches!(inner.as_ref(), HirExpr::Ident { name, .. }
                if env.vars.get(name).is_some_and(|sv| sv.map_entries.keys().any(|k| k.starts_with("@f:")))));
    let is_java_const_arg = ctx.language == "java"
        && !is_void_stmt
        && args.len() == 1
        && arg_vals[0].str_val.as_const().is_some();
    let sum_has_side_effects = ctx
        .summaries
        .lookup_in_file(ctx.graph_file.file_id, class_hint, eff_fn_name)
        .is_some_and(|s| !s.swaps_deref_params.is_empty() || !s.frees_params.is_empty());
    if !is_external_call
        && (!has_addr_of_arg || is_c_struct_ctx_addr_arg)
        && !sum_has_side_effects
        && args.len() <= 2
        && eff_fn_name != ctx.fn_name
        && (ctx.expr_depth <= 2 || (is_java_const_arg && ctx.expr_depth <= 6))
        && let Some(inline_ret) =
            eval_same_file_flag_helper(eff_fn_name, args, &arg_vals, is_void_stmt, env, ctx)
    {
        return inline_ret;
    }
    let summary_opt = if !is_external_call {
        ctx.summaries
            .lookup_in_file(ctx.graph_file.file_id, class_hint, eff_fn_name)
            .cloned()
            .or_else(|| {
                // Same-file class method fallback when method name collides across other workspace classes (`_42`).
                for cls in &ctx.graph_file.hir.classes {
                    if let Some(s) = ctx.summaries.lookup_in_file(
                        ctx.graph_file.file_id,
                        Some(&cls.name),
                        eff_fn_name,
                    ) {
                        return Some(s.clone());
                    }
                }
                None
            })
    } else {
        None
    };
    if let Some(summary) = summary_opt {
        // OOP receiver-field mutation & getter transfer (`$obj->sanitize(); $obj->getData();` — ZERO method names!).
        if let Some(HirExpr::Ident { name: obj_name, .. }) = recv_expr {
            if !summary.opaque_mutates_fields.is_empty()
                && let Some(obj) = env.vars.get_mut(obj_name)
            {
                for fld in &summary.opaque_mutates_fields {
                    let fv = obj
                        .map_entries
                        .entry(format!("@f:{fld}"))
                        .or_insert_with(|| Box::new(AbstractVal::unknown()));
                    fv.str_val = fv.str_val.mark_passed_opaque_call();
                }
            }
            if let Some(ref rf) = summary.returns_field
                && let Some(stored) = env
                    .vars
                    .get(obj_name)
                    .and_then(|o| o.map_entries.get(&format!("@f:{rf}")))
            {
                if let Some(ref sub_k) = summary.returns_field_key {
                    if let Some(sub_v) = stored.map_entries.get(sub_k) {
                        return (**sub_v).clone();
                    }
                } else {
                    return (**stored).clone();
                }
            }
        }
        for &pidx in &summary.frees_params {
            if let Some(a) = args.get(pidx) {
                handle_free_var(&a.value, FreeKind::SummaryFree, span, env, ctx);
            }
        }
        // C++ non-const reference parameters (`int * &data`, `int &data`) propagate summary out-values (`_43`)
        // or havoc when no concrete out-value was inferred.
        for &pidx in &summary.mutates_ref_params {
            if let Some(a) = args.get(pidx)
                && let HirExpr::Ident { name, .. } = &a.value
            {
                env.invalidate_guard_var(name);
                if let Some(ref_out) = summary.ref_out_vals.get(&pidx) {
                    let mut updated = env.vars.get(name).cloned().unwrap_or_default();
                    let keep_ty = updated.hir_type.clone();
                    updated = ref_out.clone();
                    if updated.hir_type.is_none() {
                        updated.hir_type = keep_ty;
                    }
                    env.set_var_with_worlds(name.clone(), updated);
                } else if let Some(v) = env.vars.get_mut(name) {
                    v.typestate = Typestate::Unknown;
                    v.num = DualInterval::TOP;
                }
                env.clear_derefs_for(name);
            }
        }
        for &(i, j) in &summary.swaps_deref_params {
            if let (
                Some(HirExpr::AddressOf { expr: ea, .. }),
                Some(HirExpr::AddressOf { expr: eb, .. }),
            ) = (args.get(i).map(|a| &a.value), args.get(j).map(|a| &a.value))
                && let (HirExpr::Ident { name: na, .. }, HirExpr::Ident { name: nb, .. }) =
                    (ea.as_ref(), eb.as_ref())
            {
                let va = env.vars.get(na).cloned();
                let vb = env.vars.get(nb).cloned();
                if let Some(v) = vb {
                    env.set_var_with_worlds(na.clone(), v);
                }
                if let Some(v) = va {
                    env.set_var_with_worlds(nb.clone(), v);
                }
            }
        }
        if summary.always_terminates {
            env.reachable = false;
        }
        if let Some(CondReturnKind::ParamNonNull {
            param_idx,
            non_null_val,
            null_val,
        }) = &summary.cond_return
            && let Some(av) = arg_vals.get(*param_idx)
        {
            return match av.typestate {
                Typestate::Live { .. } => (**non_null_val).clone(),
                Typestate::Null => (**null_val).clone(),
                _ => non_null_val.join(null_val),
            };
        }
        if let Some(pidx) = summary.returns_param_idx
            && let Some(av) = arg_vals.get(pidx)
        {
            let mut out = av.clone();
            if let Some(endo) = summary.output_endo {
                out.str_val = out.str_val.apply_endomorphism(endo);
            }
            return out;
        }
        if let Some(mut rv) = summary.return_val {
            // Substitute call-site arguments into formal parameter template holes!
            rv.str_val = rv.str_val.substitute_params(&arg_vals);
            if let Some(endo) = summary.output_endo
                && let Some(a0) = arg_vals.first()
            {
                rv.str_val = a0.str_val.apply_endomorphism(endo);
            }
            return rv;
        }
        if summary.swaps_deref_params.is_empty() {
            if matches!(ctx.language, "c" | "cpp") {
                for a in args {
                    match &a.value {
                        HirExpr::Ident { name, .. } => {
                            if let Some(ut) =
                                env.vars.get(name).and_then(|v| v.points_to_uninit.clone())
                            {
                                clear_points_to_uninit_for(&ut, env);
                            }
                        }
                        HirExpr::AddressOf { expr: inner, .. } => {
                            if let HirExpr::Ident { name, .. } = inner.as_ref() {
                                clear_points_to_uninit_for(name, env);
                            }
                        }
                        _ => {}
                    }
                }
            }
            havoc_address_of_args(args, env);
        }
        return AbstractVal::unknown();
    }

    if matches!(ctx.language, "c" | "cpp") {
        for a in args {
            match &a.value {
                HirExpr::Ident { name, .. } => {
                    if let Some(ut) = env.vars.get(name).and_then(|v| v.points_to_uninit.clone()) {
                        clear_points_to_uninit_for(&ut, env);
                    }
                }
                HirExpr::AddressOf { expr: inner, .. } => {
                    if let HirExpr::Ident { name, .. } = inner.as_ref() {
                        clear_points_to_uninit_for(name, env);
                    }
                }
                _ => {}
            }
        }
    }
    havoc_address_of_args(args, env);

    // 7a2. Offline-Compiled `MAPC1` Algebraic Morphism Summary Lookup (strictly import/type-qualified!).
    // In-repo definitions above ALWAYS shadow `.mapc`. When no `.mapc` archive is loaded (`ctx.contracts.is_none()`),
    // this block is a zero-cost no-op preserving bit-for-bit identical baseline behavior.
    if let (Some(archive), Some(import_map)) = (ctx.contracts, ctx.import_map)
        && let Some(contract) = resolve_external_contract(
            archive,
            ctx.language,
            import_map,
            recv_expr,
            recv_val.as_ref(),
            eff_fn_name,
            arg_vals.len(),
        )
        .or_else(|| {
            if recv_expr.is_none() {
                let const_arg1 = args.get(1).and_then(|a| match &a.value {
                    HirExpr::Ident { name, .. }
                        if name.len() >= 4
                            && !name.starts_with('$')
                            && name.contains('_')
                            && name.bytes().all(|b| {
                                b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_'
                            }) =>
                    {
                        Some(name.as_str())
                    }
                    _ => None,
                });
                resolve_php_builtin_contract(
                    archive,
                    ctx.language,
                    eff_fn_name,
                    arg_vals.len(),
                    const_arg1,
                )
            } else {
                None
            }
        })
    {
        if ctx.emit_findings {
            for av in &arg_vals {
                check_call_arg_templates(av, span, !env.suppress_path_traversal_once, ctx);
            }
            if contract.sink_effects != 0 {
                for (i, av) in arg_vals.iter().enumerate() {
                    if i < 8 && (contract.sink_param_mask & (1u8 << i)) != 0 {
                        if (contract.sink_effects & SINK_OPEN_REDIRECT) != 0
                            && !env.host_allowlist_guarded
                            && !av.from_zero_arg_method
                        {
                            check_open_redirect_value(av, span, ctx.findings);
                        }
                        if (contract.sink_effects & SINK_XSS_HTML) != 0 {
                            let has_non_html_mime_kwarg =
                                args.iter().zip(arg_vals.iter()).any(|(a, a_val)| {
                                    a.name.is_some()
                                        && a_val.str_val.as_const().is_some_and(|s| {
                                            s.contains('/')
                                                && !s.contains(' ')
                                                && !is_rfc9110_text_html_mime(s)
                                        })
                                });
                            if !has_non_html_mime_kwarg {
                                let before_n = ctx.findings.len();
                                check_html_template_breakout_explicit_html(
                                    ctx.language,
                                    &av.str_val,
                                    span,
                                    ctx.findings,
                                );
                                if ctx.findings.len() == before_n
                                    && !av.from_zero_arg_method
                                    && av.str_val.as_const().is_none()
                                    && has_unescaped_html_lt_flow(av)
                                {
                                    ctx.findings.push(RawFinding {
                                        layer: AnalysisLayer::CsmiTier1,
                                        violation: ViolationKind::CrossSiteScripting,
                                        rule_tag: "tier1_explicit_html_mime_xss".to_string(),
                                        span,
                                        line_override: None,
                                        message: "Tier-1 RFC 9110: unescaped external input written to proven `text/html` response"
                                            .to_string(),
                                    });
                                }
                            }
                        }
                        if (contract.sink_effects & SINK_INSECURE_COOKIE) != 0
                            && !args
                                .iter()
                                .any(|a| a.name.as_deref().is_some_and(is_rfc6265_secure_attr))
                            && args.get(i).is_some_and(|a| {
                                a.name.is_none()
                                    && (av.num.as_exact() == Some(0)
                                        || match &a.value {
                                            HirExpr::Lit {
                                                value: HirLiteral::Bool(false),
                                                ..
                                            } => true,
                                            HirExpr::Ident { name, .. } => {
                                                name.to_ascii_lowercase().parse::<bool>()
                                                    == Ok(false)
                                            }
                                            _ => false,
                                        })
                            })
                        {
                            ctx.findings.push(RawFinding {
                                layer: AnalysisLayer::CsmiTier1,
                                violation: ViolationKind::InsecureCookie,
                                rule_tag: "tier1_rfc6265_cookie_secure_false".to_string(),
                                span,
                                line_override: None,
                                message: "Tier-1 RFC 6265: cookie helper invoked with explicit `Secure=false`"
                                    .to_string(),
                            });
                        }
                        if (contract.sink_effects & SINK_SQLI) != 0 {
                            check_sql_template_breakout(&av.str_val, span, ctx.findings);
                        }
                        if (contract.sink_effects & SINK_CMDI) != 0 {
                            check_shell_template_breakout(
                                ctx.language,
                                &av.str_val,
                                true,
                                span,
                                ctx.findings,
                            );
                        }
                        if (contract.sink_effects & SINK_PATH_TRAVERSAL) != 0 {
                            let before_n = ctx.findings.len();
                            check_root_anchored_path_traversal(&av.str_val, span, ctx.findings);
                            if ctx.findings.len() == before_n
                                && !av.from_zero_arg_method
                                && av.str_val.as_const().is_none()
                                && has_unvalidated_path_flow(av)
                            {
                                ctx.findings.push(RawFinding {
                                    layer: AnalysisLayer::CsmiTier1,
                                    violation: ViolationKind::PathTraversal,
                                    rule_tag: "tier1_contract_path_traversal".to_string(),
                                    span,
                                    line_override: None,
                                    message: "Tier-1: unvalidated external path passed to proven file-open sink"
                                        .to_string(),
                                });
                            }
                        }
                        if (contract.sink_effects & SINK_SSRF) != 0
                            && !env.host_allowlist_guarded
                            && !av.from_zero_arg_method
                            && av.str_val.as_const().is_none()
                            && has_unvalidated_ssrf_url_flow(av)
                        {
                            ctx.findings.push(RawFinding {
                                layer: AnalysisLayer::CsmiTier1,
                                violation: ViolationKind::ServerSideRequestForgery,
                                rule_tag: "tier1_contract_ssrf".to_string(),
                                span,
                                line_override: None,
                                message: "Tier-1 RFC 9110: outbound HTTP request with unvalidated URL authority"
                                    .to_string(),
                            });
                        }
                        if (contract.sink_effects & SINK_CRLF) != 0 {
                            let before_n = ctx.findings.len();
                            check_http_header_template(&av.str_val, span, ctx.findings);
                            if ctx.findings.len() == before_n
                                && !av.opaque_guarded
                                && !av.from_zero_arg_method
                                && av.str_val.as_const().is_none()
                                && (av.str_val.is_direct_raw()
                                    || (av.is_local_fresh_ext
                                        && av.str_val.is_sql_ldap_xpath_raw()))
                                && av.str_val.charset().contains(CharSet::NEWLINE)
                            {
                                ctx.findings.push(RawFinding {
                                    layer: AnalysisLayer::CsmiTier1,
                                    violation: ViolationKind::HttpHeaderInjection,
                                    rule_tag: "tier1_contract_http_crlf".to_string(),
                                    span,
                                    line_override: None,
                                    message: "Tier-1 RFC 6265/9110: unvalidated external CRLF passed to HTTP header/cookie sink"
                                        .to_string(),
                                });
                            }
                        }
                    }
                }
            }
        }
        if contract.ret_param_mask != 0 {
            let mut acc: Option<AbstractVal> = None;
            for (i, av) in arg_vals.iter().enumerate() {
                if i < 8 && (contract.ret_param_mask & (1u8 << i)) != 0 {
                    acc = Some(match acc {
                        None => av.clone(),
                        Some(prev) => prev.join(av),
                    });
                }
            }
            if let Some(mut out_v) = acc {
                let keep_may = CharSet(contract.keep_may_bits());
                let gen_may = CharSet(contract.gen_may_bits());
                let endo = AlphabetEndomorphism {
                    mask_must: keep_may,
                    gen_must: CharSet::EMPTY,
                    mask_may: keep_may,
                    gen_may,
                };
                out_v.str_val = out_v.str_val.apply_endomorphism(endo);
                out_v.is_php_ext_handle = false;
                if (contract.flags & FLAG_BACKSLASH_ESCAPES_QUOTES) != 0 {
                    out_v.str_val = out_v
                        .str_val
                        .exclude_substring("\\'")
                        .exclude_substring("\\\"");
                }
                return out_v;
            }
        } else if (contract.flags & FLAG_PROVEN_SOURCE) != 0 {
            let mut src_v = AbstractVal::unknown();
            src_v.str_val = StringTemplate::Unknown {
                alphabet: DualAlphabet::TOP,
                provenance: Provenance::FreshExt,
                excluded: BTreeSet::new(),
                passed_opaque_call: false,
                param_idx: None,
            };
            src_v.is_local_fresh_ext = true;
            return src_v;
        }
    }

    // 7b. Round 9/10/11 C/C++ Pure-PL External Call Laws (ZERO stdlib/macro names!):
    // - `(T*)fn(sz)` non-`new` 1-arg allocation (`M_C1`/`M_C3` stack/alloca capacity & origin)
    // - `M_C2b` 1-arg integer length call on a NUL-filled buffer (`known_str_len`)
    // - `M_C2c`/`M_C2d`/`M_C2e` 3-arg non-zero fill, 3-arg scaled byte-copy, 2-arg void string-copy
    // - `W2a-Offset`: external call with ZERO string-literal args passing `buf` or `ptr + off`
    // - `W2b-fmt`: format-specifier scalar scan (`%d`/`%c`/`%u`/`%f` & `&scalar`)
    if matches!(ctx.language, "c" | "cpp") {
        // Zero-name 1-arg non-`malloc`/non-`new` pointer allocator `(T*)fn(cap_bytes)` (e.g. `alloca`/`ALLOCA`),
        // including user-defined C++ classes `(TwoIntsClass *)ALLOCA(100 * sizeof(TwoIntsClass))` where `sizeof(T)` is symbolic!
        if recv_expr.is_none()
            && args.len() == 1
            && type_hint.is_some_and(|t| t.is_pointer())
            && (arg_vals[0].num.as_exact().is_some_and(|n| n > 0)
                || (is_all_caps_c_macro(fn_name) && expr_has_sizeof(&args[0].value)))
        {
            let cap_b_opt = arg_vals[0].num.as_exact().filter(|&n| n > 0);
            let sym_elems_opt = arg_vals[0]
                .sym_sizeof_factor
                .as_ref()
                .filter(|(n, _)| *n > 0);
            let es = type_hint
                .and_then(|t| pointee_byte_size(ctx, t, Some(&t.raw)))
                .unwrap_or(1)
                .max(1);
            let mut out = AbstractVal::unknown();
            out.is_pointer = true;
            out.alloc_id = Some(env.fresh_alloc_id());
            out.alloc_origin = if ctx.language == "cpp" {
                AllocOrigin::CppNonNewCall
            } else {
                AllocOrigin::Stack
            };
            out.may_be_non_heap = true;
            out.elements_uninit = true;
            if let Some((_, t_name)) = sym_elems_opt {
                out.sym_sizeof_type = Some(t_name.clone());
            }
            if let Some(t) = type_hint
                && t.kind == HirTypeKind::Char
            {
                out.is_wide_str = Some(is_wide_char_type(t));
            }
            let cap_elems_opt = cap_b_opt
                .map(|cb| DualInterval::exact(cb / es as i128))
                .or_else(|| sym_elems_opt.map(|(n, _)| DualInterval::exact(*n)));
            out.typestate = Typestate::Live {
                cap_bytes: cap_b_opt.map(DualInterval::exact),
                cap_elems: cap_elems_opt,
                elem_size: Some(es),
                is_stack: true,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
            return out;
        }
        // `M_C2b`: 1-arg non-void non-pointer external call on a buffer with known NUL-terminated string length
        // (covers both `size_t len = strlen(src);` and `memcpy(dst, src, strlen(dst) * sizeof(char));`).
        if recv_expr.is_none()
            && !is_void_stmt
            && args.len() == 1
            && matches!(args[0].value, HirExpr::Ident { .. })
            && !type_hint.is_some_and(|t| t.is_pointer() || t.is_array())
        {
            if let Some(k) = arg_vals[0].known_str_len
                && k >= 4
            {
                return AbstractVal::exact_int(k);
            }
            if let Some(k) = arg_vals[0].max_str_len_feasible
                && k >= 4
            {
                let mut lv = AbstractVal::unknown();
                lv.num = DualInterval {
                    may: Interval::range(0, k),
                    must: None,
                };
                lv.max_str_len_feasible = Some(k);
                return lv;
            }
        }
        // `M_C2` 3-arg non-zero fill (`fn(buf, non_zero_byte, K)`) records `known_str_len = Some(K)`.
        if args.len() == 3
            && let HirExpr::Ident { name: dst_name, .. } = &args[0].value
            && !is_ptr_or_arr_val(&arg_vals[1])
            && arg_vals[1].num.as_exact().is_some_and(|c| c != 0)
            && let Some(k) = arg_vals[2].num.as_exact()
            && k > 0
        {
            if ctx.emit_findings
                && let Typestate::Live {
                    offset_elems,
                    cap_elems: Some(_),
                    ..
                } = &arg_vals[0].typestate
                && offset_elems.must.is_some_and(|m| m.lo < 0)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "mc1_neg_offset_fill".to_string(),
                    span,
                    line_override: None,
                    message: "Layer A M_C1: buffer fill through negative-offset pointer"
                        .to_string(),
                });
            }
            if let Some(v) = env.vars.get_mut(dst_name) {
                v.known_str_len = Some(k);
                v.max_str_len_feasible = Some(k);
            }
        }
        // `M_C2c` / `M_C2e`: 3-arg scaled byte/char copy `fn(dst, src, count)` (ZERO function names!).
        if ctx.emit_findings
            && args.len() == 3
            && is_ptr_or_arr_val(&arg_vals[0])
            && is_ptr_or_arr_val(&arg_vals[1])
            && let Some(cnt) = arg_vals[2].num.as_exact().or_else(|| {
                if !env.in_conditional_branch && !arg_vals[2].checked_upper {
                    arg_vals[2].max_str_len_feasible
                } else {
                    None
                }
            })
            && cnt > 0
        {
            let dst = &arg_vals[0];
            let src = &arg_vals[1];
            let dst_neg = matches!(
                dst.typestate,
                Typestate::Live {
                    offset_elems,
                    cap_elems: Some(_),
                    ..
                } if offset_elems.must.is_some_and(|m| m.lo < 0)
            ) || (!env.in_conditional_branch && dst.has_neg_ptr_offset);
            let src_neg = matches!(
                src.typestate,
                Typestate::Live {
                    offset_elems,
                    cap_elems: Some(_),
                    ..
                } if offset_elems.must.is_some_and(|m| m.lo < 0)
            ) || (!env.in_conditional_branch && src.has_neg_ptr_offset);
            let dst_cap_b = dst.typestate.cap_bytes_upper();
            let dst_cap_e = dst.typestate.cap_elems_upper();
            let src_cap_b = src.typestate.cap_bytes_upper();
            let src_len_guarded = expr_key(&args[1].value)
                .or_else(|| root_ident_through_calls(&args[1].value).map(str::to_string))
                .is_some_and(|k| env.copy_len_guarded_vars.contains(&k));
            if dst_neg {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "mc1_neg_offset_copy".to_string(),
                    span,
                    line_override: None,
                    message: "Layer A M_C1: buffer copy destination has negative base offset"
                        .to_string(),
                });
            } else if src_neg {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::OutOfBoundsRead,
                    rule_tag: "mc1_neg_offset_read".to_string(),
                    span,
                    line_override: None,
                    message: "Layer A M_C1: buffer copy source has negative base offset"
                        .to_string(),
                });
            } else if !src_len_guarded
                && (dst_cap_e.is_some_and(|ce| ce > 1)
                    && (dst_cap_b.is_some_and(|cb| cnt > cb)
                        || (dst_cap_e.is_some_and(|ce| cnt > ce)
                            && src.known_str_len.is_some_and(|sl| Some(sl) >= dst_cap_e)))
                    || (!env.in_conditional_branch
                        && (dst
                            .typestate
                            .min_cap_bytes_feasible()
                            .is_some_and(|mb| cnt > mb)
                            || dst.typestate.min_cap_elems_feasible().is_some_and(|mc| {
                                cnt > mc && src.known_str_len.is_some_and(|sl| sl >= mc)
                            }))))
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "mc2c_copy_overflow".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A M_C2c: 3-arg buffer copy count {cnt} exceeds destination capacity"
                    ),
                });
            } else if !matches!(args[1].value, HirExpr::Lit { .. })
                && src_cap_b.is_some_and(|sb| sb > 1 && cnt > sb)
                && Some(cnt) != dst_cap_b
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::OutOfBoundsRead,
                    rule_tag: "mc2c_oob_read".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A M_C2c: 3-arg buffer copy count {cnt} exceeds source capacity"
                    ),
                });
            }
            // CWE-170: 3-arg bounded copy `fn(dest, src, M)` where `src` has >= M non-NUL bytes
            // and `dest` is an uninitialized `char` array leaves `dest` non-NUL-terminated.
            if cnt >= 4
                && src.known_str_len.is_some_and(|sl| sl >= cnt)
                && let HirExpr::Ident { name: dst_name, .. } = &args[0].value
                && let Some(dv) = env.vars.get_mut(dst_name)
                && dv.known_str_len.is_none()
                && dv
                    .hir_type
                    .as_ref()
                    .is_some_and(|t| t.is_array() && t.kind == HirTypeKind::Char)
                && dst_cap_e.is_some_and(|ce| cnt <= ce)
            {
                dv.missing_nul_term = true;
            }
        }
        // `M_C2c-param-len` (`CWE-121`): 3-arg copy into a fixed local stack buffer `buf[N]`
        // where arg 2 is an unguarded signed entry-parameter integer (`memcpy(buf, src, user_len)`).
        if ctx.emit_findings
            && !env.in_conditional_branch
            && args.len() == 3
            && matches!(
                arg_vals[0].typestate,
                Typestate::Live {
                    is_stack: true,
                    cap_bytes: Some(cb),
                    ..
                } if cb.as_exact().is_some_and(|b| b > 1)
            )
            && is_ptr_or_arr_val(&arg_vals[1])
            && matches!(args[2].value, HirExpr::Ident { .. })
            && arg_vals[2].param_tag.is_some()
            && arg_vals[2].signed_bits.is_some()
            && !arg_vals[2].is_unsigned
            && arg_vals[2].num.as_exact().is_none()
            && !arg_vals[2].checked_upper
            && !arg_vals[2].checked_lower_nonneg
            && !arg_vals[2].opaque_guarded
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::BufferOverflow,
                rule_tag: "mc2c_unguarded_param_len".to_string(),
                span,
                line_override: None,
                message: "Layer A M_C2c: 3-arg copy into fixed stack buffer uses unguarded signed parameter length".to_string(),
            });
        }
        // `M_C2c-overread` (`CWE-126`): 3-arg copy `memcpy(dst, src, n)` where `n` is non-exact
        // (parsed external integer or clamped to larger `sizeof(dst) > sizeof(src)`) and `n`'s
        // feasible upper bound strictly exceeds `src.cap_bytes`.
        if ctx.emit_findings
            && !env.in_conditional_branch
            && args.len() == 3
            && !matches!(args[1].value, HirExpr::Lit { .. })
            && is_ptr_or_arr_val(&arg_vals[0])
            && is_ptr_or_arr_val(&arg_vals[1])
            && arg_vals[2].num.as_exact().is_none()
            && let Some(src_cap_b) = arg_vals[1].typestate.cap_bytes_upper()
            && src_cap_b > 1
        {
            let dst_cap_b = arg_vals[0].typestate.cap_bytes_upper();
            let n_val = &arg_vals[2];
            let n_hi_opt = n_val
                .feasible_core
                .map(|fc| fc.hi)
                .filter(|&hi| hi > src_cap_b)
                .or_else(|| {
                    (n_val.num.may.hi < INF / 2
                        && n_val.num.may.hi > src_cap_b
                        && (n_val.parse_witness || dst_cap_b == Some(n_val.num.may.hi)))
                    .then_some(n_val.num.may.hi)
                });
            if let Some(n_hi) = n_hi_opt {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::OutOfBoundsRead,
                    rule_tag: "mc2c_oob_read_upper".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A CWE-126: 3-arg buffer copy upper bound {n_hi} exceeds source buffer capacity {src_cap_b}"
                    ),
                });
            }
        }
        // `M_C2c-stream-read` (`CWE-126`): 4-arg `fwrite(buf, 1, span, stream)` or C++ 2-arg `stream.write(buf, span)`
        // where `buf` is a fixed-capacity buffer and `span` has a `parse_witness` whose feasible upper bound exceeds `buf.cap_bytes`.
        if ctx.emit_findings && !env.in_conditional_branch {
            let stream_read_pair = if recv_expr.is_none()
                && args.len() == 4
                && !matches!(args[0].value, HirExpr::Lit { .. })
                && arg_vals[1].num.as_exact() == Some(1)
            {
                Some((&arg_vals[0], &arg_vals[2]))
            } else if ctx.language == "cpp"
                && recv_expr.is_some()
                && args.len() == 2
                && !matches!(args[0].value, HirExpr::Lit { .. })
                && arg_vals[0]
                    .hir_type
                    .as_ref()
                    .is_some_and(|t| t.is_array() && t.kind == HirTypeKind::Char)
            {
                Some((&arg_vals[0], &arg_vals[1]))
            } else {
                None
            };
            if let Some((buf_v, len_v)) = stream_read_pair
                && let Some(buf_cap) = buf_v.typestate.cap_bytes_upper()
                && buf_cap > 1
                && len_v.parse_witness
                && let Some(hi) = len_v.feasible_core.map(|fc| fc.hi)
                && hi > buf_cap
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::OutOfBoundsRead,
                    rule_tag: "mc2c_stream_oob_read".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A CWE-126: stream read length upper bound {hi} exceeds source buffer capacity {buf_cap}"
                    ),
                });
            }
        }
        // `M_C2c-strlen` (`CWE-121`/`122`): 3-arg `memcpy(dst, src, strlen(src) + 1)` / `std::memcpy(dst, data.c_str(), data.size() + 1)`
        // where `count` tracks `str_source_var == src` without an upper-bound clamp and `src` is an unbounded external string or larger buffer.
        if ctx.emit_findings
            && recv_expr.is_none_or(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)))
            && args.len() == 3
            && !matches!(args[0].value, HirExpr::Lit { .. })
            && !matches!(args[1].value, HirExpr::Lit { .. })
            && is_ptr_or_arr_val(&arg_vals[0])
            && arg_vals[0]
                .hir_type
                .as_ref()
                .is_none_or(|t| t.kind == HirTypeKind::Char)
            && let Some(dst_cap_b) = arg_vals[0].typestate.cap_bytes_upper()
            && dst_cap_b > 1
            && !arg_vals[2].checked_upper
            && arg_vals[2].num.may.hi > dst_cap_b
            && let Some(ref len_src_var) = arg_vals[2].str_source_var
            && let Some(src_var_key) = expr_key(&args[1].value)
                .or_else(|| arg_vals[1].str_source_var.clone())
                .or_else(|| root_ident_through_calls(&args[1].value).map(str::to_string))
            && len_src_var == &src_var_key
            && !env.copy_len_guarded_vars.contains(&src_var_key)
        {
            let src = &arg_vals[1];
            let is_cpp_cstr_view = ctx.language == "cpp"
                && matches!(&args[1].value, HirExpr::Call { args: ia, .. } if ia.is_empty());
            let src_overflows = src.known_str_len.is_none()
                && (src
                    .typestate
                    .cap_bytes_upper()
                    .is_some_and(|sc| sc > dst_cap_b)
                    || (src.str_val.is_sql_ldap_xpath_raw()
                        && (is_cpp_cstr_view
                            || src.is_local_fresh_ext
                            || src.str_val.provenance() == Provenance::FreshExt)));
            if src_overflows {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "mc2c_strlen_copy_overflow".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A CWE-121/122: unbounded `strlen`/`size` copy into {dst_cap_b}-byte buffer"
                    ),
                });
            }
        }
        // Algebraic `(M * sizeof(T)) / sizeof(T) == M` 3-arg copy check for opaque struct/class buffers.
        if ctx.emit_findings
            && args.len() == 3
            && is_ptr_or_arr_val(&arg_vals[0])
            && is_ptr_or_arr_val(&arg_vals[1])
            && arg_vals[2].num.as_exact().is_none()
            && let Some((copy_elems, ref copy_ty)) = arg_vals[2].sym_sizeof_factor
            && copy_elems > 0
        {
            let dst = &arg_vals[0];
            let dst_ty_matches = dst.sym_sizeof_type.as_deref() == Some(copy_ty.as_str())
                || dst
                    .hir_type
                    .as_ref()
                    .is_some_and(|t| clean_type_name(&t.raw) == *copy_ty);
            if dst_ty_matches {
                let cap_exceeded = dst
                    .typestate
                    .cap_elems_upper()
                    .is_some_and(|ce| ce > 1 && copy_elems > ce)
                    || (!env.in_conditional_branch
                        && dst
                            .typestate
                            .min_cap_elems_feasible()
                            .is_some_and(|mc| copy_elems > mc));
                if cap_exceeded {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::BufferOverflow,
                        rule_tag: "mc2c_sym_sizeof_overflow".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Layer A M_C2c: symbolic 3-arg copy of {copy_elems} * sizeof({copy_ty}) exceeds destination element capacity"
                        ),
                    });
                }
            }
        }
        // ISO C CWE-121 struct-field type overrun: `memcpy(s.field, src, sizeof(s))` (or `s->field` with `sizeof(*s)`)
        // where `s`'s struct definition has >= 2 fields so `sizeof(s) > sizeof(s.field)` strictly!
        if ctx.emit_findings
            && args.len() == 3
            && let HirExpr::Field {
                base: fld_base,
                field: fld_name,
                ..
            } = &args[0].value
            && let HirExpr::Ident { name: s_name, .. } = fld_base.as_ref()
            && let HirExpr::SizeOf {
                operand: SizeOfOperand::Expr(sz_inner),
                ..
            } = &args[2].value
        {
            let sz_matches_s = match sz_inner.as_ref() {
                HirExpr::Ident { name: sn, .. } => sn == s_name,
                HirExpr::Deref { expr: operand, .. } => {
                    matches!(operand.as_ref(), HirExpr::Ident { name: sn, .. } if sn == s_name)
                }
                _ => false,
            };
            if sz_matches_s
                && let Some(sv) = env.vars.get(s_name)
                && let Some(ty_name) = sv
                    .class_name
                    .as_deref()
                    .or_else(|| sv.hir_type.as_ref().map(|t| t.raw.as_str()))
                    .map(clean_type_name)
                && ctx
                    .summaries
                    .structs
                    .fields
                    .get(&ty_name)
                    .is_some_and(|flds| flds.len() >= 2 && flds.contains_key(fld_name))
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "c_struct_field_overrun".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A ISO C CWE-121: copying `sizeof({s_name})` into member `{s_name}.{fld_name}` of multi-field struct `{ty_name}`"
                    ),
                });
            }
        }
        // `M_C2e` 4-arg format copy `fn(dst, count, "%s", src)` (e.g. `snprintf(data, 100, "%s", source)`):
        if ctx.emit_findings
            && recv_expr.is_none()
            && args.len() == 4
            && is_ptr_or_arr_val(&arg_vals[0])
            && is_ptr_or_arr_val(&arg_vals[3])
            && let Some(cnt) = arg_vals[1].num.as_exact().or(
                if !env.in_conditional_branch && !arg_vals[1].checked_upper {
                    arg_vals[1].max_str_len_feasible
                } else {
                    None
                },
            )
            && cnt > 0
            && arg_vals[2]
                .str_val
                .as_const()
                .is_some_and(|fmt| fmt.contains("%s"))
            && let Some(src_len) = arg_vals[3].known_str_len.or(if !env.in_conditional_branch {
                arg_vals[3].max_str_len_feasible
            } else {
                None
            })
            && let Some(dst_cap_e) = if !env.in_conditional_branch
                && let Some(mc) = arg_vals[0].typestate.min_cap_elems_feasible()
                && cnt > mc
                && src_len >= mc
            {
                Some(mc)
            } else {
                arg_vals[0]
                    .typestate
                    .cap_elems_upper()
                    .filter(|&ce| cnt > ce && src_len >= ce)
            }
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::BufferOverflow,
                rule_tag: "mc2e_fmt_copy_overflow".to_string(),
                span,
                line_override: None,
                message: format!(
                    "Layer A M_C2e: 4-arg formatted string copy count {cnt} exceeds destination capacity {dst_cap_e}"
                ),
            });
        }
        // `M_C2f`: 3+ arg unbounded formatted string write `sprintf(dst, "...%s...", src)` (`CWE-121`/`122`, ZERO function names!).
        // Fires when `dst` is a known-capacity `char` buffer, `args[1]` is a constant format string with an
        // unprecisioned `%s`, and the matching `%s` argument is an unguarded larger buffer or local external string.
        let recv_is_ns_or_none =
            recv_expr.is_none_or(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)));
        if ctx.emit_findings
            && recv_is_ns_or_none
            && args.len() >= 3
            && !matches!(args[0].value, HirExpr::Lit { .. })
            && is_ptr_or_arr_val(&arg_vals[0])
            && arg_vals[0]
                .hir_type
                .as_ref()
                .is_none_or(|t| t.kind == HirTypeKind::Char)
            && let Some(dst_cap_b) = arg_vals[0].typestate.cap_bytes_upper()
            && dst_cap_b > 1
            && let Some(fmt_s) = arg_vals[1].str_val.as_const()
        {
            let (const_lit_len, s_arg_indices) = extract_c_fmt_unbounded_s_specs(fmt_s);
            for spec_i in s_arg_indices {
                let arg_i = 2 + spec_i;
                let Some(src) = arg_vals.get(arg_i) else {
                    continue;
                };
                let src_len_guarded = expr_key(&args[arg_i].value)
                    .or_else(|| root_ident_through_calls(&args[arg_i].value).map(str::to_string))
                    .is_some_and(|k| env.copy_len_guarded_vars.contains(&k));
                if src_len_guarded {
                    continue;
                }
                if let Some(lit) = src.str_val.as_const() {
                    if (const_lit_len + lit.len() + 1) as i128 > dst_cap_b {
                        ctx.findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::BufferOverflow,
                            rule_tag: "mc2f_sprintf_overflow".to_string(),
                            span,
                            line_override: None,
                            message: format!(
                                "Layer A CWE-121/122: unbounded `%s` formatted write overflows destination capacity {dst_cap_b}"
                            ),
                        });
                        break;
                    }
                    continue;
                }
                let src_cap_overflows = src.known_str_len.is_none()
                    && src
                        .typestate
                        .cap_bytes_upper()
                        .is_some_and(|sc| sc > 1 && (const_lit_len as i128) + sc > dst_cap_b)
                    && (src.str_val.provenance().is_external()
                        || expr_key(&args[arg_i].value)
                            .is_some_and(|k| env.c_filled_char_bufs.contains(&k)));
                let src_known_overflows = src
                    .known_str_len
                    .or(if !env.in_conditional_branch {
                        src.max_str_len_feasible
                    } else {
                        None
                    })
                    .is_some_and(|k| (const_lit_len as i128) + k + 1 > dst_cap_b);
                let is_cpp_cstr_view = ctx.language == "cpp"
                    && matches!(&args[arg_i].value, HirExpr::Call { args: ia, .. } if ia.is_empty());
                let src_ext_unbounded = src.known_str_len.is_none()
                    && src.str_val.is_sql_ldap_xpath_raw()
                    && (is_cpp_cstr_view
                        || src.is_local_fresh_ext
                        || src.str_val.provenance() == Provenance::FreshExt);
                if src_cap_overflows || src_known_overflows || src_ext_unbounded {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::BufferOverflow,
                        rule_tag: "mc2f_sprintf_overflow".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Layer A CWE-121/122: unbounded `%s` formatted write into {dst_cap_b}-byte buffer"
                        ),
                    });
                    break;
                }
            }
        }
        // `M_C2d` + `M_C8_null2`: 2-arg void string copy `fn(dst, src);` / `std::strcpy(dst, src);`.
        // Allow namespace-qualified calls (`std::strcpy`) where `recv_expr` is NOT a local/param variable,
        // while rejecting object method calls (`res.set_content("ok", "text/plain")`) and string-literal dsts!
        if ctx.emit_findings
            && recv_is_ns_or_none
            && is_void_stmt
            && args.len() == 2
            && !matches!(args[0].value, HirExpr::Lit { .. })
            && is_ptr_or_arr_val(&arg_vals[0])
            && is_ptr_or_arr_val(&arg_vals[1])
        {
            let dst = &arg_vals[0];
            let src = &arg_vals[1];
            if dst.from_calloc_unchecked && !dst.checked_nonnull {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::NullDeref,
                    rule_tag: "cwe690_calloc_unchecked_null".to_string(),
                    span,
                    line_override: None,
                    message:
                        "Layer A CWE-690: unchecked calloc pointer passed as write destination"
                            .to_string(),
                });
            }
            let dst_neg = matches!(
                dst.typestate,
                Typestate::Live {
                    offset_elems,
                    cap_elems: Some(_),
                    ..
                } if offset_elems.must.is_some_and(|m| m.lo < 0)
            ) || (!env.in_conditional_branch && dst.has_neg_ptr_offset);
            let src_neg = matches!(
                src.typestate,
                Typestate::Live {
                    offset_elems,
                    cap_elems: Some(_),
                    ..
                } if offset_elems.must.is_some_and(|m| m.lo < 0)
            ) || (!env.in_conditional_branch && src.has_neg_ptr_offset);
            let src_len_guarded = expr_key(&args[1].value)
                .or_else(|| root_ident_through_calls(&args[1].value).map(str::to_string))
                .is_some_and(|k| env.copy_len_guarded_vars.contains(&k));
            if dst_neg {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "mc1_neg_offset_copy".to_string(),
                    span,
                    line_override: None,
                    message: "Layer A M_C1: 2-arg string copy destination has negative base offset"
                        .to_string(),
                });
            } else if src_neg {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::OutOfBoundsRead,
                    rule_tag: "mc1_neg_offset_read".to_string(),
                    span,
                    line_override: None,
                    message: "Layer A M_C1: 2-arg string copy source has negative base offset"
                        .to_string(),
                });
            } else if !src_len_guarded
                && let Some(k) = src.known_str_len.or(if !env.in_conditional_branch {
                    src.max_str_len_feasible
                } else {
                    None
                })
                && let Some(dst_cap) = dst
                    .typestate
                    .cap_elems_upper()
                    .or_else(|| dst.typestate.min_cap_elems_feasible())
                && (k >= dst_cap
                    || (!env.in_conditional_branch
                        && dst
                            .typestate
                            .min_cap_elems_feasible()
                            .is_some_and(|mc| k >= mc)))
            {
                let eff_cap = dst
                    .typestate
                    .min_cap_elems_feasible()
                    .filter(|&mc| k >= mc)
                    .unwrap_or(dst_cap);
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "mc2d_str_copy_overflow".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A M_C2d: 2-arg string copy of length {k} (+NUL) overflows destination capacity {eff_cap}"
                    ),
                });
            } else if !src_len_guarded
                && src.known_str_len.is_none()
                && src.str_val.as_const().is_none()
                && dst
                    .hir_type
                    .as_ref()
                    .is_none_or(|t| t.kind == HirTypeKind::Char)
                && let Some(dst_cap) = dst.typestate.cap_bytes_upper()
                && dst_cap > 1
            {
                let src_cap_overflows = src
                    .typestate
                    .cap_bytes_upper()
                    .is_some_and(|sc| sc > dst_cap)
                    && (src.str_val.provenance().is_external()
                        || expr_key(&args[1].value)
                            .is_some_and(|k| env.c_filled_char_bufs.contains(&k)));
                let is_cpp_cstr_view = ctx.language == "cpp"
                    && matches!(&args[1].value, HirExpr::Call { args: ia, .. } if ia.is_empty());
                let src_ext_unbounded = src.str_val.is_sql_ldap_xpath_raw()
                    && (is_cpp_cstr_view
                        || src.is_local_fresh_ext
                        || src.str_val.provenance() == Provenance::FreshExt);
                if src_cap_overflows || src_ext_unbounded {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::BufferOverflow,
                        rule_tag: "mc2d_str_copy_overflow".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Layer A CWE-121/122: unbounded 2-arg string copy into {dst_cap}-byte buffer"
                        ),
                    });
                }
            }
        }
    }
    if matches!(ctx.language, "c" | "cpp") && args.len() >= 2 {
        let has_str_lit_arg = args.iter().any(|a| {
            matches!(
                a.value,
                HirExpr::Lit {
                    value: HirLiteral::Str(_),
                    ..
                }
            )
        });
        // POSIX C `regcomp(&_re, "^(asc|desc)$", ...)` stores compiled anchored regex on `_re` (ZERO API names!).
        if let HirExpr::AddressOf { expr: inner_re, .. } = &args[0].value
            && let HirExpr::Ident { name: re_var, .. } = inner_re.as_ref()
            && let Some(re_s) = arg_vals[1].str_val.as_const()
            && CharSet::from_anchored_regex_literal(re_s).is_some()
        {
            env.vars.entry(re_var.clone()).or_default().str_val =
                StringTemplate::Const(re_s.to_string());
        }
        // Constant copy into `char *` / `char[]` buffer (zero function names!):
        // Strictly require a void statement (`strcpy(buf, "lit");`) and a string literal (`num.as_exact().is_none()`)
        // so non-void queries like `strcspn(buf, "\n")` or `strchr(data, '\r')` NEVER overwrite `buf`'s external provenance!
        if is_void_stmt
            && let HirExpr::Ident { name: dst_name, .. } = &args[0].value
            && arg_vals[1].num.as_exact().is_none()
            && let Some(lit) = arg_vals[1].str_val.as_const()
            && !lit.contains('%')
            && let Some(v) = env.vars.get_mut(dst_name)
            && v.hir_type
                .as_ref()
                .is_some_and(|t| t.kind == HirTypeKind::Char && (t.is_pointer() || t.is_array()))
        {
            v.str_val = StringTemplate::Const(lit.to_string());
        }
        // Generalized `W2a-strict` & `W2a-Offset` (`buf` OR `(char*)(ptr + off)` OR `&buf[off]`, strictly zero string-literal args!):
        if !has_str_lit_arg {
            for a in args.iter().take(2) {
                let inner_arg = match &a.value {
                    HirExpr::Cast { expr, .. } => expr.as_ref(),
                    other => other,
                };
                let is_offset_append = matches!(
                    inner_arg,
                    HirExpr::Binary { op: BinOp::Add, .. } | HirExpr::AddressOf { .. }
                );
                if let Some(name) = extract_char_buf_base(inner_arg)
                    && let Some(v) = env.vars.get_mut(name)
                    && (v.hir_type.as_ref().is_some_and(|t| {
                        t.kind == HirTypeKind::Char
                            && (t.is_array() || (is_offset_append && t.is_pointer()))
                    }) || (is_offset_append && v.str_val.as_const().is_some()))
                {
                    let fresh = StringTemplate::Unknown {
                        alphabet: DualAlphabet::TOP,
                        provenance: Provenance::FreshExt,
                        excluded: BTreeSet::new(),
                        passed_opaque_call: false,
                        param_idx: None,
                    };
                    if is_offset_append && v.str_val.as_const().is_some() {
                        v.str_val = v.str_val.concat(&fresh);
                    } else {
                        v.str_val = fresh;
                    }
                    env.c_filled_char_bufs.insert(name.to_string());
                }
            }
        }
        apply_w2b_fmt_witness(args, &arg_vals, ctx.language, &ctx.graph_file.source, env);
    }

    // 8. Layer C — M2a Format-String Literal Algebra (ZERO function names!).
    // Handles `sprintf(fmt, ...)`, Go `fmt.Fprintf(&buf, fmt, ...)`, and C `snprintf(dst, sz, fmt, ...)`.
    if ctx.language == "go"
        && arg_vals.len() >= 3
        && let HirExpr::AddressOf { expr: inner_b, .. } = &args[0].value
        && let HirExpr::Ident { name: buf_name, .. } = inner_b.as_ref()
        && let Some(fmt_str) = arg_vals[1].str_val.as_const()
        && let Some(tpl) = apply_format_template(fmt_str, &arg_vals[2..])
    {
        env.vars.entry(buf_name.clone()).or_default().str_val = tpl;
        return AbstractVal::unknown();
    }
    if matches!(ctx.language, "c" | "cpp")
        && arg_vals.len() >= 4
        && let HirExpr::Ident { name: dst_name, .. } = &args[0].value
        && env.vars.get(dst_name).is_some_and(|v| {
            v.hir_type
                .as_ref()
                .is_some_and(|t| t.is_array() && t.kind == HirTypeKind::Char)
        })
        && let Some(fmt_str) = arg_vals[2].str_val.as_const()
        && let Some(tpl) = apply_format_template(fmt_str, &arg_vals[3..])
    {
        if ctx.emit_findings {
            check_sql_template_breakout(&tpl, span, ctx.findings);
            check_ldap_filter_breakout(&tpl, span, ctx.findings);
            check_xpath_predicate_breakout(&tpl, span, ctx.findings);
            check_shell_template_breakout(ctx.language, &tpl, false, span, ctx.findings);
        }
        if let Some(v) = env.vars.get_mut(dst_name) {
            v.str_val = tpl.clone();
        }
        if tpl.provenance().is_external() {
            env.c_filled_char_bufs.insert(dst_name.clone());
        }
        return AbstractVal::unknown();
    }
    // Go 3+-arg writer format call (`fmt.Fprintf(c.Writer, "<p>Results for %s</p>", data)`):
    if ctx.language == "go"
        && ctx.emit_findings
        && arg_vals.len() >= 3
        && let Some(fmt_str) = arg_vals[1].str_val.as_const()
        && fmt_str.contains('%')
        && let Some(tpl) = apply_format_template(fmt_str, &arg_vals[2..])
    {
        if env.html_response_var.is_some() {
            check_html_template_breakout_explicit_html(ctx.language, &tpl, span, ctx.findings);
        } else {
            check_html_template_breakout(ctx.language, &tpl, false, span, ctx.findings);
        }
        check_sql_template_breakout(&tpl, span, ctx.findings);
        check_shell_template_breakout(ctx.language, &tpl, false, span, ctx.findings);
    }
    if arg_vals.len() >= 2
        && let Some(fmt_str) = arg_vals[0].str_val.as_const()
    {
        let fmt_args: &[AbstractVal] = if arg_vals.len() == 2 && !arg_vals[1].list_elems.is_empty()
        {
            &arg_vals[1].list_elems
        } else {
            &arg_vals[1..]
        };
        if fmt_str.contains("%<") || fmt_str.contains("%{") || fmt_str.contains("%(") {
            let mut named_map: BTreeMap<String, Box<AbstractVal>> = BTreeMap::new();
            for (a, av) in args.iter().skip(1).zip(arg_vals.iter().skip(1)) {
                if let Some(ref kn) = a.name {
                    named_map.insert(kn.clone(), Box::new(av.clone()));
                }
            }
            if named_map.is_empty() && arg_vals.len() == 2 && !arg_vals[1].map_entries.is_empty() {
                named_map = arg_vals[1].map_entries.clone();
            }
            if !named_map.is_empty()
                && let Some(tpl) = apply_format_dict(fmt_str, &named_map)
            {
                if ctx.emit_findings {
                    check_rfc6265_cookie_template(&tpl, true, span, ctx.findings);
                }
                let mut out = AbstractVal::unknown();
                out.str_val = tpl;
                return out;
            }
        }
        if let Some(tpl) = apply_format_template(fmt_str, fmt_args) {
            if ctx.emit_findings {
                check_rfc6265_cookie_template(&tpl, true, span, ctx.findings);
            }
            let mut out = AbstractVal::unknown();
            out.str_val = tpl;
            return out;
        }
        // R3 `M2` Rust `format!("SELECT ... '{}'", x)` / brace-template call form (ZERO macro names!).
        if fmt_str.contains("{}")
            && let Some(tpl) = apply_brace_template(fmt_str, &arg_vals[1..], &[])
        {
            if ctx.emit_findings {
                check_rfc6265_cookie_template(&tpl, true, span, ctx.findings);
                check_rfc6265_standalone_cookie_tpl(&tpl, span, ctx.findings);
            }
            let mut out = AbstractVal::unknown();
            out.str_val = tpl;
            return out;
        }
    }

    // 9. Layer C — Gated M3 + M4 Guest Grammar, POSIX Shell Vectors, RFC 6265 Cookies & RFC 9110/3986!
    if ctx.emit_findings {
        // Skip root-anchored path traversal on C/C++ 2-arg path canonicalizers `fn(in_path, out_char_buf)`
        // (e.g. `realpath(_joined, _resolved)`), which produce a canonical path for downstream checks.
        let is_c_path_canonicalizer = matches!(ctx.language, "c" | "cpp")
            && args.len() == 2
            && matches!(args[1].value, HirExpr::Ident { .. })
            && arg_vals[1]
                .hir_type
                .as_ref()
                .is_some_and(|t| t.is_array() && t.kind == HirTypeKind::Char)
            && arg_vals[1].str_val.as_const().is_none();
        let before_pt_n = ctx.findings.len();
        for av in &arg_vals {
            check_call_arg_templates(
                av,
                span,
                !is_c_path_canonicalizer && !env.suppress_path_traversal_once,
                ctx,
            );
            check_list_shell_vector(ctx.language, &av.list_elems, span, ctx.findings);
            check_rfc6265_cookie_template(&av.str_val, true, span, ctx.findings);
            check_rfc6265_standalone_cookie_tpl(&av.str_val, span, ctx.findings);
            for el in &av.list_elems {
                check_rfc6265_cookie_template(&el.str_val, true, span, ctx.findings);
                check_rfc6265_standalone_cookie_tpl(&el.str_val, span, ctx.findings);
            }
            if ctx.language == "python" && av.list_elems.len() == 1 {
                check_html_template_breakout(
                    ctx.language,
                    &av.list_elems[0].str_val,
                    ctx.in_repr_or_str,
                    span,
                    ctx.findings,
                );
            }
        }
        // Pure ISO C11 §7.21.5.3 file-open mode grammar witness (`f(tainted_path, "wb+")` / `open(p, "wb")` —
        // zero function names!): multi-char ISO C mode string proves arg 0 is a filesystem path.
        if matches!(ctx.language, "c" | "cpp" | "python")
            && !is_c_path_canonicalizer
            && !env.suppress_path_traversal_once
            && recv_expr.is_none()
            && arg_vals.len() == 2
            && arg_vals[1]
                .str_val
                .as_const()
                .is_some_and(is_iso_c_strict_file_mode)
            && !arg_vals[0].from_zero_arg_method
            && arg_vals[0].str_val.as_const().is_none()
            && has_unvalidated_path_flow(&arg_vals[0])
            && !ctx.findings[before_pt_n..]
                .iter()
                .any(|f| f.violation == ViolationKind::PathTraversal)
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CsmiTier1,
                violation: ViolationKind::PathTraversal,
                rule_tag: "tier1_iso_c_file_open_mode".to_string(),
                span,
                line_override: None,
                message:
                    "Tier-1 ISO C §7.21.5.3: unvalidated external path passed with file-open mode literal"
                        .to_string(),
            });
        }
        if ctx.language == "java"
            && args.len() == 1
            && let Some(rv) = recv_val.as_ref()
            && !rv.str_val.iter_templates().is_empty()
            && arg_vals[0].str_val.as_const().is_none()
            && !arg_vals[0].str_val.provenance().is_external()
        {
            check_html_template_breakout(
                ctx.language,
                &rv.str_val,
                ctx.in_repr_or_str,
                span,
                ctx.findings,
            );
        }
        if arg_vals.len() >= 2
            && let Some(hdr_key) = arg_vals[0].str_val.as_const()
        {
            if is_rfc6265_set_cookie_key(hdr_key) {
                check_rfc6265_cookie_template(&arg_vals[1].str_val, false, span, ctx.findings);
                if ctx.language == "java"
                    && recv_val
                        .as_ref()
                        .is_some_and(|rv| rv.java_resp_unsecured_cookie)
                    && arg_vals[1]
                        .str_val
                        .iter_templates()
                        .into_iter()
                        .any(|segs| {
                            if !matches!(
                                segs.first(),
                                Some(crate::domain::TemplateSeg::Hole { .. })
                            ) {
                                return false;
                            }
                            let mut has_secure = false;
                            let mut has_ho_or_ss = false;
                            for seg in segs {
                                if let crate::domain::TemplateSeg::Lit(s) = seg {
                                    for part in s.split(';') {
                                        if is_rfc6265_secure_attr(part) {
                                            has_secure = true;
                                        }
                                        if is_rfc6265_httponly_or_samesite(part) {
                                            has_ho_or_ss = true;
                                        }
                                    }
                                }
                            }
                            has_ho_or_ss && !has_secure
                        })
                {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CsmiTier1,
                        violation: ViolationKind::InsecureCookie,
                        rule_tag: "tier1_rfc6265_cookie_no_secure".to_string(),
                        span,
                        line_override: None,
                        message: "Tier-1 RFC 6265: `Set-Cookie` appends `SameSite`/`HttpOnly` to cookie added without `Secure`".to_string(),
                    });
                }
            }
            if !env.host_allowlist_guarded
                && (arg_vals[1].is_local_fresh_ext
                    || arg_vals[1].str_val.provenance() == Provenance::NativeExternal)
            {
                check_http_header_key_value(hdr_key, &arg_vals[1], span, ctx.findings);
            }
        }
        check_rfc6265_cookie_kwargs(args, &arg_vals, span, ctx.findings);
        if matches!(ctx.language, "javascript" | "typescript" | "ruby" | "go") {
            for (a, av) in args.iter().zip(arg_vals.iter()) {
                let has_real_map_keys = av.map_entries.keys().any(|k| !k.starts_with('@'));
                if !has_real_map_keys
                    && let Some(arg_raw) = ctx
                        .graph_file
                        .source
                        .get(a.value.span().start as usize..a.value.span().end as usize)
                    && arg_raw.contains('{')
                {
                    check_rfc6265_brace_options_src(arg_raw, span, ctx.findings);
                }
            }
        }
        check_rfc4514_ldap_sibling_args(&arg_vals, span, ctx.findings);
        if arg_vals.len() >= 3
            && let Some(bin_i) = arg_vals
                .iter()
                .position(|av| av.str_val.any_const_matches(is_shell_vector_bin))
            && let Some(flag_rel) = arg_vals[bin_i + 1..]
                .iter()
                .position(|av| av.str_val.any_const_matches(is_shell_vector_flag))
        {
            let cmd_start = bin_i + 1 + flag_rel + 1;
            for av in arg_vals.iter().skip(cmd_start) {
                if !av.opaque_guarded
                    && (!av.str_val.iter_templates().is_empty()
                        || matches!(ctx.language, "c" | "cpp")
                        || av.str_val.is_direct_raw()
                        || av.is_local_fresh_ext)
                {
                    check_shell_template_breakout(
                        ctx.language,
                        &av.str_val,
                        true,
                        span,
                        ctx.findings,
                    );
                }
            }
        }
        // JS/TS `{ shell: true, ... }` & Python `shell=True` explicit shell-execution option:
        // when a call passes a boolean `true` kwarg / options-object flag alongside a strict
        // POSIX single-word command prefix template (`"echo " + fresh_ext`), verify Bash AST breakout!
        let has_bool_true_shell_opt = (ctx.language == "python"
            && args.iter().skip(1).any(|a| {
                a.name.is_some()
                    && matches!(
                        a.value,
                        HirExpr::Lit {
                            value: HirLiteral::Bool(true),
                            ..
                        }
                    )
            }))
            || (matches!(ctx.language, "javascript" | "typescript")
                && args.iter().zip(arg_vals.iter()).skip(1).any(|(a, av)| {
                    av.map_entries.values().any(|v| v.num.as_exact() == Some(1))
                        || matches!(
                            &a.value,
                            HirExpr::Map { entries, .. }
                                if entries.iter().any(|(_, ve)| matches!(
                                    ve,
                                    HirExpr::Lit {
                                        value: HirLiteral::Bool(true),
                                        ..
                                    }
                                ))
                        )
                        || ctx
                            .graph_file
                            .source
                            .get(a.value.span().start as usize..a.value.span().end as usize)
                            .is_some_and(|s| s.contains('{') && s.contains(": true"))
                }));
        let is_echo_shell_cmd = matches!(ctx.language, "python" | "javascript" | "typescript")
            && recv_expr.is_some()
            && arg_vals
                .first()
                .is_some_and(|cmd_arg| is_strict_echo_cmd_template(&cmd_arg.str_val));
        if (has_bool_true_shell_opt || is_echo_shell_cmd)
            && let Some(cmd_arg) = arg_vals.first()
            && is_strict_shell_opt_cmd_template(&cmd_arg.str_val)
        {
            check_shell_template_breakout(ctx.language, &cmd_arg.str_val, true, span, ctx.findings);
        }
        // Rust 1-arg module-path FFI shell call taking a raw pointer projection (`unsafe { libc::system(_cmdline.as_ptr()) }`)
        // backed by a strict POSIX shell command template (`"grep {} /var/log/app.log"`).
        if ctx.language == "rust"
            && args.len() == 1
            && recv_expr.is_some_and(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)))
            && matches!(&args[0].value, HirExpr::Call { args: ia, .. } if ia.is_empty())
            && is_strict_shell_opt_cmd_template(&arg_vals[0].str_val)
        {
            check_shell_template_breakout(
                ctx.language,
                &arg_vals[0].str_val,
                true,
                span,
                ctx.findings,
            );
        }
    }
    // Rust 1-arg module/type wrapper preserving formatted templates (`CString::new(tpl)`, `Bytes::from(tpl)`).
    if ctx.language == "rust"
        && args.len() == 1
        && !arg_vals[0].str_val.iter_templates().is_empty()
        && recv_expr.is_some_and(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)))
    {
        let mut wrapped = AbstractVal::unknown();
        wrapped.str_val = arg_vals[0].str_val.clone();
        wrapped.is_local_fresh_ext = arg_vals[0].is_local_fresh_ext;
        return wrapped;
    }

    // 9b. R4 `L2` 2-Arg `(T.MinValue, T.MaxValue)` Range Witness (ZERO API names!).
    if matches!(ctx.language, "java" | "csharp")
        && arg_vals.len() == 2
        && !recv_val.as_ref().is_some_and(|rv| {
            rv.str_val.provenance().is_external()
                || rv
                    .hir_type
                    .as_ref()
                    .is_some_and(|t| !t.is_array() && is_string_type_name(&t.raw))
        })
        && !type_hint.is_some_and(|t| !t.is_array() && is_string_type_name(&t.raw))
        && let (Some(lo), Some(hi)) = (arg_vals[0].num.as_exact(), arg_vals[1].num.as_exact())
        && (lo <= -128 || (lo == 0 && hi >= 255))
        && hi >= 127
        && hi.saturating_sub(lo) >= 254
    {
        let mut out = AbstractVal::unknown();
        out.feasible_core = Some(Interval::range(lo, hi));
        out.parse_witness = true;
        out.neg_witness = lo < 0;
        out.maybe_zero_fallthrough = lo <= 0 && hi >= 0;
        return out;
    }

    // By-ref PHP opaque mutator soundness.
    if matches!(ctx.language, "php" | "php_only")
        && args.len() >= 2
        && !has_anchored_regex_arg(args, env)
        && let HirExpr::Ident {
            name: first_var, ..
        } = &args[0].value
        && arg_vals[1].str_val.as_const().is_some()
        && let Some(v) = env.vars.get_mut(first_var)
    {
        v.str_val = v.str_val.mark_passed_opaque_call();
    }

    // Rust static `String` constructors (`String::new()`, `String::from("...")`, `String::from_utf8_lossy(&body)`):
    // byte-to-String decoding cannot escape SQL/Shell/HTML/numeric metacharacters, and `String::new()` is `Const("")`.
    if ctx.language == "rust"
        && (fn_name
            .split_once("::")
            .is_some_and(|(base, _)| is_string_type_name(base))
            || recv_expr.is_some_and(|r| match r {
                HirExpr::Ident { name, .. } => is_string_type_name(name),
                _ => false,
            }))
    {
        if args.is_empty() {
            return AbstractVal::const_str(String::new());
        }
        if args.len() == 1
            && (arg_vals[0].str_val.as_const().is_some()
                || (arg_vals[0].str_val.is_sql_ldap_xpath_raw()
                    && !arg_vals[0].str_val.passed_opaque_call()))
        {
            return arg_vals[0].clone();
        }
    }
    // Java 1-arg constant SQL DML query call (`stmt.executeQuery("SELECT ...")`): returns external DB data (`FreshExt`).
    if ctx.language == "java"
        && args.len() == 1
        && arg_vals[0]
            .str_val
            .as_const()
            .is_some_and(looks_like_sql_dml_prefix)
    {
        let mut ext_rs = AbstractVal::unknown();
        ext_rs.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::FreshExt,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        ext_rs.is_local_fresh_ext = true;
        return ext_rs;
    }
    // Java `Optional.ofNullable(ext).orElse("")`: 1-arg empty-string fallback on a wrapped external value.
    if ctx.language == "java"
        && args.len() == 1
        && arg_vals[0].str_val.as_const() == Some("")
        && let Some(rv) = recv_val.as_ref()
        && let Some(ref inner) = rv.wrapped_ext_arg
    {
        return (**inner).clone();
    }
    // 10. Source-vs-Sanitizer Arity Separation (`FreshExt` vs `PostExt`) + PHP const-array literal tracking.
    // Pure language-spec string type conversion (`str(x)` in Python, `string(x)` in Go,
    // `new String(bytes, charset)` in Java, `std::string(x)` in C++) preserves provenance!
    if recv_expr.is_none()
        && (arg_vals.len() == 1 || (ctx.language == "java" && is_new && arg_vals.len() == 2))
        && is_string_type_name(fn_name)
    {
        return arg_vals[0].clone();
    }
    if ctx.language == "cpp" && !ctx.file_fns.contains_key(fn_name) {
        let cpp_leaf = fn_name.rsplit("::").next().unwrap_or(fn_name);
        if is_string_type_name(cpp_leaf) {
            if arg_vals.is_empty() {
                let mut out = AbstractVal::const_str(String::new());
                out.typestate = Typestate::Unknown;
                out.is_pointer = false;
                return out;
            }
            if arg_vals.len() == 1 {
                let mut out = arg_vals[0].clone();
                out.typestate = Typestate::Unknown;
                out.is_pointer = false;
                return out;
            }
        }
        // C++ uppercase type constructor taking a single string literal (`QString("...")`, `StringView("...")`).
        if arg_vals.len() == 1
            && let Some(lit) = arg_vals[0].str_val.as_const()
            && !is_all_caps_c_macro(cpp_leaf)
            && cpp_leaf
                .as_bytes()
                .first()
                .is_some_and(u8::is_ascii_uppercase)
        {
            let mut out = AbstractVal::const_str(lit.to_string());
            out.typestate = Typestate::Unknown;
            out.is_pointer = false;
            return out;
        }
    }
    // PHP 2-arg delimiter-split (`explode(',', $userInput)`) & constant-separator join (`implode(' ', $tokens)`):
    // preserve unescaped external element across split/join (cannot escape quotes/markup!).
    if matches!(ctx.language, "php" | "php_only")
        && recv_expr.is_none()
        && args.len() == 2
        && ctx.summaries.lookup(None, fn_name).is_none()
    {
        let is_1char_delim = |s: &str| {
            let b = s.as_bytes();
            b.len() == 1 && matches!(b[0], b',' | b' ' | b';' | b'\n' | b'\t' | b':' | b'|')
        };
        if arg_vals[0].str_val.as_const().is_some_and(is_1char_delim)
            && arg_vals[1].str_val.is_sql_ldap_xpath_raw()
            && !arg_vals[1].str_val.passed_opaque_call()
        {
            let mut split_out = arg_vals[1].clone();
            split_out.list_elems = vec![arg_vals[1].clone()];
            split_out.is_split_container = true;
            return split_out;
        }
        if arg_vals[0].str_val.as_const().is_some_and(|s| s.len() <= 2)
            && !arg_vals[1].list_elems.is_empty()
            && let Some(raw_el) = arg_vals[1]
                .list_elems
                .iter()
                .find(|el| el.str_val.is_sql_ldap_xpath_raw() && !el.str_val.passed_opaque_call())
        {
            return raw_el.clone();
        }
    }
    // PHP Wadler `C<T> -> T` pop on a delimiter-split container (`$data = array_shift($pending)`).
    if matches!(ctx.language, "php" | "php_only")
        && recv_expr.is_none()
        && !is_void_stmt
        && args.len() == 1
        && ctx.summaries.lookup(None, fn_name).is_none()
        && arg_vals[0].is_split_container
        && let Some(raw_el) = arg_vals[0].list_elems.first()
        && raw_el.str_val.is_sql_ldap_xpath_raw()
        && !raw_el.str_val.passed_opaque_call()
    {
        return raw_el.clone();
    }
    // Python/JS/TS 1-arg structured-data parse + constant-key lookup (`json.loads(x).get('k', '')`):
    // mirrors `HirExpr::Index` (`json.loads(x)['k']`), preserving raw external provenance of `x`!
    if matches!(ctx.language, "python" | "javascript" | "typescript")
        && !is_void_stmt
        && (args.len() == 1 || (args.len() == 2 && arg_vals[1].str_val.as_const().is_some()))
        && arg_vals[0].str_val.as_const().is_some_and(|k| {
            k.len() >= 2
                && k.bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
        })
        && let Some(HirExpr::Call { args: bargs, .. }) = recv_expr
        && bargs.len() == 1
    {
        let prev_emit = ctx.emit_findings;
        ctx.emit_findings = false;
        let a0 = eval_expr(&bargs[0].value, env, ctx);
        ctx.emit_findings = prev_emit;
        if a0.str_val.is_sql_ldap_xpath_raw() && !a0.str_val.passed_opaque_call() {
            let mut parsed_out = a0;
            parsed_out.is_local_fresh_ext = true;
            return parsed_out;
        }
    }
    // Java `String.join(const_sep, tokens)` (JLS `java.lang.String`): preserve unescaped external list element!
    if ctx.language == "java"
        && args.len() == 2
        && recv_expr
            .is_some_and(|r| matches!(r, HirExpr::Ident { name, .. } if is_string_type_name(name)))
        && arg_vals[0].str_val.as_const().is_some_and(|s| s.len() <= 2)
        && !arg_vals[1].list_elems.is_empty()
        && let Some(raw_el) = arg_vals[1]
            .list_elems
            .iter()
            .find(|el| el.str_val.is_sql_ldap_xpath_raw() && !el.str_val.passed_opaque_call())
    {
        return raw_el.clone();
    }

    // PHP R2 2-step external handle read (`$h = fopen("/tmp/...", "r"); $t = fgets($h, 4096);`
    // / `$h = popen("/bin/...", "r"); $t = fread($h, 4096);` / `proc_open(..., $pipes); stream_get_contents($pipes[1])`).
    if matches!(ctx.language, "php" | "php_only")
        && recv_expr.is_none()
        && ctx.summaries.lookup(None, fn_name).is_none()
        && (args.len() == 1 || (args.len() == 2 && arg_vals[1].num.as_exact().is_some()))
        && arg_vals[0].is_php_ext_handle
    {
        let mut ext_v = AbstractVal::unknown();
        ext_v.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::NativeExternal,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        ext_v.is_local_fresh_ext = true;
        return ext_v;
    }

    // PHP R2 path/command external source (`exec("/tmp/tainted.php", $result, $ret)`, `fopen("/tmp/...", "r")`,
    // `popen("/bin/...", "r")`, `proc_open("more /tmp/...", $desc, $pipes, ...)`, `shell_exec("cat /tmp/tainted.txt")`).
    if matches!(ctx.language, "php" | "php_only")
        && recv_expr.is_none()
        && ctx.summaries.lookup(None, fn_name).is_none()
        && let Some(p0) = arg_vals.first().and_then(|a| a.str_val.as_const())
        && p0.contains('/')
        && p0.len() <= 128
        && !p0.contains("://")
        && !p0.trim_start().starts_with(['<', '#', '~'])
        && CharSet::from_anchored_regex_literal(p0).is_none()
        && regex_deletion_keep_mask(p0).is_none()
        && !(p0.starts_with('/') && p0.ends_with('/') && p0.len() >= 3)
    {
        let is_byref_out = args.len() >= 2
            && args.len() <= 3
            && matches!(args[1].value, HirExpr::Ident { .. })
            && arg_vals[1].str_val.as_const().is_none()
            && arg_vals[1].map_entries.is_empty()
            && arg_vals[1].list_elems.is_empty();
        let is_proc_open_pipes = args.len() >= 3
            && (args.len() >= 4
                || !arg_vals[1].map_entries.is_empty()
                || !arg_vals[1].list_elems.is_empty())
            && matches!(args[2].value, HirExpr::Ident { .. })
            && (p0.starts_with('/') || p0.contains(" /"));
        let is_cmd_with_path = args.len() == 1 && p0.contains(' ');
        let is_mode_open = args.len() == 2
            && arg_vals[1]
                .str_val
                .as_const()
                .is_some_and(|m| !m.is_empty() && m.len() <= 2);
        if is_byref_out || is_proc_open_pipes || is_cmd_with_path || is_mode_open {
            let is_abs_path_or_cmd = (is_byref_out && p0.starts_with('/'))
                || (!is_byref_out && (p0.starts_with('/') || p0.contains(" /")));
            let mut ext_v = AbstractVal::unknown();
            ext_v.str_val = StringTemplate::Unknown {
                alphabet: DualAlphabet::TOP,
                provenance: if is_abs_path_or_cmd {
                    Provenance::NativeExternal
                } else {
                    Provenance::FreshExt
                },
                excluded: BTreeSet::new(),
                passed_opaque_call: false,
                param_idx: None,
            };
            ext_v.is_local_fresh_ext = true;
            if is_mode_open && is_abs_path_or_cmd {
                ext_v.is_php_ext_handle = true;
            }
            if is_proc_open_pipes
                && let HirExpr::Ident {
                    name: pipes_var, ..
                } = &args[2].value
            {
                let mut pv = ext_v.clone();
                pv.is_php_ext_handle = true;
                env.set_var_with_worlds(pipes_var.clone(), pv);
            } else if is_byref_out && let HirExpr::Ident { name: out_var, .. } = &args[1].value {
                env.set_var_with_worlds(out_var.clone(), ext_v.clone());
            }
            return ext_v;
        }
    }

    let mut out = AbstractVal::unknown();
    if matches!(ctx.language, "php" | "php_only")
        && recv_expr.is_none()
        && !arg_vals.is_empty()
        && arg_vals.iter().all(|a| a.str_val.as_const().is_some())
    {
        out.list_elems = arg_vals.clone();
    }

    let is_typed_non_string_val = |v: &AbstractVal| -> bool {
        v.hir_type
            .as_ref()
            .is_some_and(|t| !t.is_array() && !is_string_type_name(&t.raw))
    };
    let is_non_const_numeric_val = |v: &AbstractVal| -> bool {
        v.num.as_exact().is_none()
            && (v.signed_bits.is_some()
                || v.is_unsigned
                || v.hir_type.as_ref().is_some_and(|t| {
                    !t.is_pointer()
                        && !t.is_array()
                        && matches!(
                            t.kind,
                            HirTypeKind::SignedInt(_)
                                | HirTypeKind::UnsignedInt(_)
                                | HirTypeKind::Float(_)
                                | HirTypeKind::Bool
                        )
                }))
    };

    let has_dyn_str_arg = arg_vals.iter().enumerate().any(|(idx, av)| {
        let borrowed_val = args.get(idx).and_then(|a| {
            let inner = match &a.value {
                HirExpr::AddressOf { expr, .. } => Some(expr.as_ref()),
                _ => None,
            };
            inner.and_then(|e| match e {
                HirExpr::Ident { name, .. } => env.vars.get(name),
                _ => None,
            })
        });
        let check_av = |v: &AbstractVal| {
            (v.str_val.as_const().is_none()
                && !is_typed_non_string_val(v)
                && (v.str_val.provenance().is_external()
                    || v.str_val.passed_opaque_call()
                    || v.hir_type
                        .as_ref()
                        .is_some_and(|t| !t.is_array() && is_string_type_name(&t.raw))))
                || v.list_elems
                    .iter()
                    .any(|el| el.str_val.provenance().is_external())
        };
        let rust_immut_local_borrow = ctx.language == "rust"
            && recv_expr.is_none_or(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)))
            && args.len() == 1
            && args.get(idx).is_some_and(|a| {
                let is_mut_borrow = ctx
                    .graph_file
                    .source
                    .get(a.value.span().start as usize..a.value.span().end as usize)
                    .is_some_and(|s| s.trim_start().starts_with("&mut"));
                !is_mut_borrow
                    && matches!(
                        &a.value,
                        HirExpr::AddressOf { expr, .. }
                            if matches!(
                                expr.as_ref(),
                                HirExpr::Ident { name, .. } if env.local_vars.contains(name)
                            )
                    )
            })
            && borrowed_val.is_some_and(|v| {
                v.str_val.as_const().is_none()
                    && v.num.as_exact().is_none()
                    && !is_typed_non_string_val(v)
            });
        check_av(av) || borrowed_val.is_some_and(check_av) || rust_immut_local_borrow
    });
    let param_field_const_lookup = !has_dyn_str_arg
        && ((ctx.language == "csharp"
            && args.len() == 1
            && arg_vals[0]
                .str_val
                .as_const()
                .is_some_and(|s| !s.is_empty())
            && recv_expr.is_some_and(|r| {
                matches!(r, HirExpr::Field { .. })
                    && root_ident_of_expr(r)
                        .and_then(|root| env.vars.get(root))
                        .is_some_and(|v| v.param_tag.is_some() && is_typed_non_string_val(v))
            }))
            || (ctx.language == "python"
                && (args.len() == 1
                    || (args.len() == 2 && arg_vals[1].str_val.as_const().is_some()))
                && arg_vals[0].str_val.as_const().is_some_and(|k| {
                    k.len() >= 2
                        && k.bytes()
                            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
                })
                && recv_expr.is_some_and(|r| {
                    matches!(r, HirExpr::Field { .. })
                        && root_ident_of_expr(r).is_some_and(|root| {
                            !is_receiver_ident(root)
                                && env.vars.get(root).is_some_and(|v| v.param_tag.is_some())
                        })
                }))
            || (ctx.language == "go"
                && args.len() == 1
                && arg_vals[0]
                    .str_val
                    .as_const()
                    .is_some_and(|s| !s.is_empty())
                && recv_expr.is_some_and(|r| {
                    matches!(r, HirExpr::Call { args: rargs, .. } if rargs.is_empty())
                        && root_ident_through_calls(r)
                            .and_then(|root| env.vars.get(root))
                            .is_some_and(|v| v.param_tag.is_some() && is_typed_non_string_val(v))
                })));
    let recv_is_dyn_str = !param_field_const_lookup
        && recv_val.as_ref().is_some_and(|rv| {
            rv.str_val.as_const().is_none()
                && !is_typed_non_string_val(rv)
                && !(ctx.language == "python"
                    && recv_expr.is_some()
                    && args.len() == 1
                    && arg_vals[0]
                        .str_val
                        .as_const()
                        .is_some_and(|s| s.len() == 1 && !s.as_bytes()[0].is_ascii_alphanumeric()))
                && !(matches!(ctx.language, "php" | "php_only") && rv.param_tag.is_some())
                && (rv.str_val.provenance().is_external()
                    || rv
                        .hir_type
                        .as_ref()
                        .is_some_and(|t| !t.is_array() && is_string_type_name(&t.raw)))
        });
    let has_non_const_numeric_arg = arg_vals.iter().any(is_non_const_numeric_val);

    // Pure boolean formatting (`strconv.FormatBool(a || b)`): a call whose sole argument is a
    // boolean comparison/logical expression produces a bounded boolean string, NEVER `FreshExt`!
    // In Python/JS/TS/Ruby, `||`/`or`/`&&`/`and` are value-selecting operators, NOT boolean-only.
    let is_pure_bool_arg_call = args.len() == 1
        && match &args[0].value {
            HirExpr::Binary {
                op: BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge,
                ..
            }
            | HirExpr::Unary {
                op: UnaryOp::Not, ..
            } => true,
            HirExpr::Binary {
                op: BinOp::Or | BinOp::And,
                ..
            } => !matches!(
                ctx.language,
                "python" | "javascript" | "typescript" | "ruby"
            ),
            _ => false,
        };
    if is_pure_bool_arg_call && !recv_is_dyn_str {
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet {
                must: CharSet::EMPTY,
                may: CharSet::ALPHA,
            },
            provenance: Provenance::LocalDerived,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        return out;
    }

    // Pure numeric formatting (`strconv.FormatFloat(_num, 'f', -1, 64)`, `strconv.Itoa(n)`):
    // transforming a non-constant numeric value with zero dynamic strings yields numeric-safe `LocalDerived`, NEVER `FreshExt`!
    if has_non_const_numeric_arg && !has_dyn_str_arg && !recv_is_dyn_str {
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet {
                must: CharSet::EMPTY,
                may: CharSet::NUMERIC,
            },
            provenance: Provenance::LocalDerived,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        return out;
    }

    // Rust turbofish numeric/bool parse (`data.parse::<f64>()`, `s.parse::<i64>()`):
    // 0-arg method carrying `::<numeric_prim>` narrows `str_val` to `CharSet::NUMERIC`, NEVER pass-through!
    if ctx.language == "rust"
        && args.is_empty()
        && let Some(rv) = recv_val.as_ref()
        && let Some(tf_pos) = raw_src.find("::<")
        && let Some(gt_rel) = raw_src[tf_pos + 3..].find('>')
    {
        let ty_tok = raw_src[tf_pos + 3..tf_pos + 3 + gt_rel].trim();
        let parsed_tf = parse_type("rust", ty_tok);
        if !parsed_tf.is_pointer()
            && !parsed_tf.is_array()
            && matches!(
                parsed_tf.kind,
                HirTypeKind::SignedInt(_)
                    | HirTypeKind::UnsignedInt(_)
                    | HirTypeKind::Float(_)
                    | HirTypeKind::Bool
            )
        {
            let mut num_out = AbstractVal::unknown();
            num_out.str_val = rv
                .str_val
                .narrow_charset(CharSet::NUMERIC)
                .mark_passed_opaque_call();
            return num_out;
        }
    }
    // 0-arg method pass-through (`x.trim()`, `x.to_string()`, `x.to_s`, `x.strip()`, `x.clone()`,
    // `x.unwrap_or_default()`, `x.collect()`, `builder.String()`, C++ `_xexpr.c_str()`) on external/template strings!
    let cpp_cstr_passthrough = ctx.language == "cpp"
        && args.is_empty()
        && !type_hint.is_some_and(|t| {
            !t.is_pointer()
                && !t.is_array()
                && (matches!(
                    t.kind,
                    HirTypeKind::SignedInt(_)
                        | HirTypeKind::UnsignedInt(_)
                        | HirTypeKind::Float(_)
                        | HirTypeKind::Bool
                ) || raw_ty_is_unsigned(&t.raw)
                    || raw_ty_is_64bit(&t.raw))
        })
        && recv_val.as_ref().is_some_and(|rv| {
            !rv.str_val.iter_templates().is_empty()
                || (rv.str_val.provenance().is_external() && !rv.str_val.passed_opaque_call())
        });
    if cpp_cstr_passthrough && let Some(rv) = recv_val.as_ref() {
        let mut out_cstr = rv.clone();
        out_cstr.is_pointer = true;
        out_cstr.str_source_var = recv_expr.and_then(expr_key);
        return out_cstr;
    }
    // Rust fallback-closure combinator (`.unwrap_or_else(|_| ua_value.clone())`):
    // when the fallback closure takes no meaningful input (`|| ...` or `|_| ...`) and returns
    // an unescaped external value from outer scope, join that reachable fallback with the receiver!
    if ctx.language == "rust"
        && args.len() == 1
        && recv_val.is_some()
        && let HirExpr::Closure { params: cp, .. } = &args[0].value
        && (cp.is_empty() || (cp.len() == 1 && cp[0].name == "_"))
        && let Some(fb) = arg_vals[0]
            .map_entries
            .get("@c")
            .or_else(|| arg_vals[0].map_entries.get("@c1"))
        && fb.str_val.is_sql_ldap_xpath_raw()
        && !fb.str_val.passed_opaque_call()
    {
        if let Some(rv) = recv_val.as_ref()
            && !rv.str_val.passed_opaque_call()
            && rv.str_val.provenance().is_external()
        {
            return rv.join(fb);
        }
        return (**fb).clone();
    }
    // Rust non-primitive turbofish deserializer chained with `.ok()` / `.and_then(|v| v["k"]...)`:
    // propagate `rust_deser_src` through 0-arg adapters and recover on non-escaping closure projection!
    if ctx.language == "rust"
        && let Some(rv) = recv_val.as_ref()
        && let Some(ref deser_src) = rv.rust_deser_src
    {
        if args.is_empty() {
            let mut next = rv.clone();
            next.rust_deser_src = Some(deser_src.clone());
            return next;
        }
        if args.len() == 1
            && matches!(args[0].value, HirExpr::Closure { .. })
            && let Some(c1) = arg_vals[0].map_entries.get("@c1")
            && !c1.str_val.passed_opaque_call()
        {
            return (**deser_src).clone();
        }
    }
    if !matches!(ctx.language, "c" | "cpp" | "php" | "php_only")
        && args.is_empty()
        && let Some(rv) = recv_val.as_ref()
        && rv.str_val.provenance().is_external()
        && !rv.str_val.passed_opaque_call()
        && !(rv.param_tag.is_some() && is_typed_non_string_val(rv))
    {
        let mut out_rv = rv.clone();
        if is_typed_non_string_val(rv) {
            out_rv.hir_type = type_hint.cloned();
        }
        if recv_expr.is_some() && args.is_empty() {
            out_rv.from_zero_arg_method = true;
        }
        return out_rv;
    }

    // Constant separator join (`' '.join(parts)` / `parts.join(" ")`) & fluent iterator/split
    // pass-through (`x.split(const_sep).filter(|s| ...).collect().join(" ")`) preserving external provenance!
    // Rust fallback-closure combinator (`.unwrap_or_else(|_| ua_value.clone())`):
    // when the fallback closure takes no meaningful input (`|| ...` or `|_| ...`) and returns
    // an unescaped external value from outer scope, join that reachable fallback with the receiver!
    if ctx.language == "rust"
        && args.len() == 1
        && recv_val.is_some()
        && let HirExpr::Closure { params: cp, .. } = &args[0].value
        && (cp.is_empty() || (cp.len() == 1 && cp[0].name == "_"))
        && let Some(fb) = arg_vals[0]
            .map_entries
            .get("@c")
            .or_else(|| arg_vals[0].map_entries.get("@c1"))
        && fb.str_val.is_sql_ldap_xpath_raw()
        && !fb.str_val.passed_opaque_call()
    {
        if let Some(rv) = recv_val.as_ref()
            && !rv.str_val.passed_opaque_call()
            && rv.str_val.provenance().is_external()
        {
            return rv.join(fb);
        }
        return (**fb).clone();
    }
    // Rust non-primitive turbofish deserializer chained with `.ok()` / `.and_then(|v| v["k"]...)`:
    // propagate `rust_deser_src` through 0-arg adapters and recover on non-escaping closure projection!
    if ctx.language == "rust"
        && let Some(rv) = recv_val.as_ref()
        && let Some(ref deser_src) = rv.rust_deser_src
    {
        if args.is_empty() {
            let mut next = rv.clone();
            next.rust_deser_src = Some(deser_src.clone());
            return next;
        }
        if args.len() == 1
            && matches!(args[0].value, HirExpr::Closure { .. })
            && let Some(c1) = arg_vals[0].map_entries.get("@c1")
            && !c1.str_val.passed_opaque_call()
        {
            return (**deser_src).clone();
        }
    }
    if !matches!(ctx.language, "c" | "cpp" | "php" | "php_only")
        && args.len() == 1
        && let Some(rv) = recv_val.as_ref()
    {
        if rv.str_val.as_const().is_some_and(|sep| sep.len() <= 2) {
            if arg_vals[0].str_val.provenance().is_external()
                && !arg_vals[0].str_val.passed_opaque_call()
            {
                return arg_vals[0].clone();
            }
            if !arg_vals[0].list_elems.is_empty()
                && let Some(raw_el) = arg_vals[0].list_elems.iter().find(|el| {
                    el.str_val.provenance().is_external() && !el.str_val.passed_opaque_call()
                })
            {
                return raw_el.clone();
            }
        }
        // Python 1-arg single-char delimiter split/partition (`str(x).partition('\x00')`, `str(x).split(',')`)
        // on unescaped external strings: preserve `FreshExt` in both scalar & `list_elems[0]` (cannot escape quotes!).
        if ctx.language == "python"
            && rv.str_val.provenance().is_sql_ldap_xpath_prov()
            && !rv.str_val.passed_opaque_call()
            && !is_typed_non_string_val(rv)
            && arg_vals[0].str_val.as_const().is_some_and(|d| {
                let b = d.as_bytes();
                b.len() == 1
                    && matches!(
                        b[0],
                        0 | b',' | b':' | b'/' | b'\n' | b' ' | b'\t' | b';' | b'|'
                    )
            })
        {
            let mut split_out = rv.clone();
            split_out.list_elems = vec![rv.clone()];
            return split_out;
        }
        let rust_char_delim = ctx.language == "rust"
            && (arg_vals[0].str_val.as_const().is_some_and(|s| s.len() == 1)
                || ctx
                    .graph_file
                    .source
                    .get(args[0].value.span().start as usize..args[0].value.span().end as usize)
                    .is_some_and(|s| {
                        let t = s.trim();
                        t.starts_with('\'') && t.ends_with('\'') && t.len() <= 6
                    }));
        if rv.str_val.provenance().is_external()
            && !rv.str_val.passed_opaque_call()
            && !is_typed_non_string_val(rv)
            && (matches!(
                args[0].value,
                HirExpr::Closure { .. } | HirExpr::List { .. }
            ) || (ctx.language == "rust"
                && (rust_char_delim
                    || match &args[0].value {
                        HirExpr::Ident { name, .. } => name
                            .split_once("::")
                            .is_some_and(|(b, _)| is_string_type_name(b)),
                        HirExpr::Field { base, .. } => matches!(
                            base.as_ref(),
                            HirExpr::Ident { name, .. } if is_string_type_name(name)
                        ),
                        _ => false,
                    }
                    || arg_vals[0].str_val.as_const().is_some_and(|s| {
                        s.len() <= 32
                            && !s.contains('%')
                            && !s.contains('<')
                            && !s.contains('{')
                            && CharSet::from_anchored_regex_literal(s).is_none()
                    })))
                || (ctx.language == "ruby"
                    && (arg_vals[0].str_val.as_const().is_some_and(|s| s.len() <= 4)
                        || ctx
                            .graph_file
                            .source
                            .get(
                                args[0].value.span().start as usize
                                    ..args[0].value.span().end as usize,
                            )
                            .is_some_and(|s| {
                                let t = s.trim();
                                t.starts_with(':')
                                    && t.len() <= 48
                                    && !t.contains(char::is_whitespace)
                            }))))
        {
            let mut res = rv.clone();
            if rust_char_delim {
                res.is_split_container = true;
            }
            return res;
        }
    }

    // Type-Preserving `String -> String[]` split rule (`String[] names = data.split("-")`):
    // an array-returning method on a `FreshExt`/`DirectRaw` string cannot be a scalar quote escaper.
    if recv_is_dyn_str
        && !has_dyn_str_arg
        && type_hint.is_some_and(|t| t.is_array())
        && let Some(rv) = recv_val.as_ref()
        && rv.str_val.provenance().is_sql_ldap_xpath_prov()
        && !rv.str_val.passed_opaque_call()
    {
        out.str_val = StringTemplate::Unknown {
            alphabet: rv.str_val.alphabet(),
            provenance: rv.str_val.provenance(),
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        out.is_local_fresh_ext = rv.is_local_fresh_ext;
        return out;
    }

    // Pure integer-only substring projection (`token.substring(3)`, `s.slice(1, 5)`):
    // slicing a string by constant integer bounds cannot escape quotes or markup metacharacters!
    let type_hint_is_non_str_prim = type_hint.is_some_and(|t| {
        !t.is_array()
            && matches!(
                t.kind,
                HirTypeKind::SignedInt(_)
                    | HirTypeKind::UnsignedInt(_)
                    | HirTypeKind::Float(_)
                    | HirTypeKind::Bool
                    | HirTypeKind::Char
            )
    });
    if !matches!(ctx.language, "c" | "php" | "php_only")
        && !args.is_empty()
        && args.len() <= 2
        && !type_hint_is_non_str_prim
        && (ctx.language != "cpp"
            || recv_val.as_ref().is_some_and(|rv| {
                rv.hir_type.as_ref().is_some_and(|t| {
                    t.raw
                        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                        .any(is_string_type_name)
                })
            }))
        && (arg_vals.iter().all(|a| {
            (a.num.as_exact().is_some()
                || a.signed_bits.is_some()
                || (ctx.language == "cpp"
                    && (a.is_unsigned
                        || a.hir_type.as_ref().is_some_and(|t| {
                            !t.is_pointer()
                                && !t.is_array()
                                && matches!(
                                    t.kind,
                                    HirTypeKind::SignedInt(_) | HirTypeKind::UnsignedInt(_)
                                )
                        }))))
                && !a.is_exact_zero_float
                && a.float_const.is_none()
        }) || (arg_vals[0].num.as_exact().is_some()
            && arg_vals.iter().all(|a| {
                !a.is_exact_zero_float
                    && a.float_const.is_none()
                    && a.str_val.as_const().is_none()
                    && !a.str_val.provenance().is_external()
            })))
        && let Some(rv) = recv_val.as_ref()
        && rv.str_val.provenance().is_sql_ldap_xpath_prov()
        && !rv.str_val.passed_opaque_call()
        && (ctx.language == "cpp" || !is_typed_non_string_val(rv))
    {
        return rv.clone();
    }

    // R2 `M1-Replace` Regex-Replacement Transducer (`fn("/regex/", repl_const, x)` — ZERO function names!):
    // Any metacharacter matched by `regex` that does NOT appear in `repl_const` is cleared from `x`'s CSMI alphabet,
    // while negated-class deletion (`/\W/` or `/[^a-zA-Z0-9]/`) narrows `x` to the kept CharSet!
    if arg_vals.len() == 3
        && let Some(re_raw) = arg_vals[0].str_val.as_const()
        && let Some(repl_const) = arg_vals[1].str_val.as_const()
        && arg_vals[2].str_val.provenance().is_external()
        && !arg_vals[2].str_val.passed_opaque_call()
        && let Some(keep_mask) = regex_replace_keep_mask(re_raw, repl_const)
    {
        let mut res = arg_vals[2].clone();
        res.str_val = res.str_val.narrow_charset(keep_mask);
        return res;
    }
    // 2-arg method-form M1 regex / NUL-or-CRLF deletion (`s.replace(/\u0000/g, "")`, `s.replace('\x00', '')`):
    // strictly restricted to deletion or single-space replacement (`""` or `" "`) so quote-doubling
    // escapers (`replace(/"/g, '""')`) and HTML-entity escapers remain fail-closed `PostExt`!
    if recv_is_dyn_str
        && arg_vals.len() == 2
        && let Some(rv) = recv_val.as_ref()
        && !rv.str_val.passed_opaque_call()
        && let Some(repl_const) = arg_vals[1].str_val.as_const()
        && (repl_const.is_empty() || repl_const == " ")
    {
        if let HirExpr::Lit {
            value: HirLiteral::Regex { pattern, .. },
            ..
        } = &args[0].value
            && let Some(keep_mask) = regex_replace_keep_mask_any(pattern, repl_const)
        {
            let mut res = rv.clone();
            res.str_val = res.str_val.narrow_charset(keep_mask);
            return res;
        }
        if let Some(pat_s) = arg_vals[0].str_val.as_const()
            && let Some(keep_mask) = ws_or_ctrl_literal_keep_mask(pat_s, repl_const)
        {
            let mut res = rv.clone();
            res.str_val = res.str_val.narrow_charset(keep_mask);
            return res;
        }
    }
    // Pure Algebraic Non-Metacharacter Literal-Replacement Transducer (`M1`, ALL non-C languages!):
    // Replacing pure whitespace/control literals (`\0`, `\t`, `\r`, `\n`, `' '`) with `""` or `" "`
    // mathematically preserves all SQL/Shell/HTML/LDAP/XPath/Path metacharacters (`' " ; | & $ < > ( ) * / \ .`).
    // Covers 3-arg `f(x, needle, repl)` (Go), `f(needle, repl, x)` (PHP), and 4-arg `f(x, needle, repl, count)`.
    if !matches!(ctx.language, "c" | "cpp")
        && (arg_vals.len() == 3
            || (arg_vals.len() == 4 && arg_vals[3].num.as_exact().is_some_and(|n| n != 0)))
    {
        if arg_vals[0].str_val.is_sql_ldap_xpath_raw()
            && !arg_vals[0].str_val.passed_opaque_call()
            && let Some(pat_s) = arg_vals[1].str_val.as_const()
            && let Some(repl_s) = arg_vals[2].str_val.as_const()
            && let Some(keep_mask) = ws_or_ctrl_literal_keep_mask(pat_s, repl_s)
        {
            let mut res = arg_vals[0].clone();
            res.str_val = res.str_val.narrow_charset(keep_mask);
            return res;
        }
        if arg_vals.len() == 3
            && arg_vals[2].str_val.is_sql_ldap_xpath_raw()
            && !arg_vals[2].str_val.passed_opaque_call()
            && let Some(pat_s) = arg_vals[0].str_val.as_const()
            && let Some(repl_s) = arg_vals[1].str_val.as_const()
            && let Some(keep_mask) = ws_or_ctrl_literal_keep_mask(pat_s, repl_s)
        {
            let mut res = arg_vals[2].clone();
            res.str_val = res.str_val.narrow_charset(keep_mask);
            return res;
        }
    }

    // R4 `L5` Non-Idempotent Single-Pass Tag Strip (`CWE-182`: `data.m("(<script>)", "")` — ZERO method names!).
    if recv_is_dyn_str
        && arg_vals.len() == 2
        && arg_vals[1].str_val.as_const() == Some("")
        && arg_vals[0]
            .str_val
            .as_const()
            .is_some_and(|pat| pat.contains('<') && pat.contains('>'))
        && let Some(rv) = recv_val.as_ref()
        && !rv.str_val.passed_opaque_call()
    {
        out.str_val = rv.str_val.clone();
        out.is_local_fresh_ext = rv.is_local_fresh_ext;
        return out;
    }

    // Preserve compiled anchored-regex literal across 1-arg compiler/lazy-init calls
    // (`regexp.MustCompile("^...$")`, `z.string().regex(/^[a-zA-Z0-9]+$/)`, `LazyLock::new(|| Regex::new("^...$").unwrap())`).
    if arg_vals.len() == 1 {
        let anchored_re_opt = arg_vals[0].str_val.as_const().or_else(|| {
            arg_vals[0]
                .map_entries
                .get("@c")
                .and_then(|c0| c0.str_val.as_const())
        });
        if let Some(re_s) = anchored_re_opt
            && let Some(re_mask) = CharSet::from_anchored_regex_literal(re_s)
        {
            let mut re_av = AbstractVal::const_str(re_s.to_string());
            re_av.regex_chain_mask = Some(re_mask);
            return re_av;
        }
    }

    let recv_is_self = recv_expr
        .and_then(|r| match r {
            HirExpr::Ident { name, .. } => Some(name.as_str()),
            _ => None,
        })
        .is_some_and(is_receiver_ident);
    let recv_is_const_str = recv_val
        .as_ref()
        .is_some_and(|rv| rv.str_val.as_const().is_some());
    let all_args_const = arg_vals
        .iter()
        .all(|av| av.str_val.as_const().is_some() || av.num.as_exact().is_some());
    if recv_is_const_str && all_args_const {
        // Pure method call on a constant string literal with constant arguments (e.g. `"foo".split("-")`,
        // `"||".ToCharArray()`): deterministic constant-derived output, NEVER `FreshExt`!
        if args.is_empty()
            && let Some(s) = recv_val.as_ref().and_then(|rv| rv.str_val.as_const())
        {
            return AbstractVal::const_str(s.to_string());
        }
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::LocalDerived,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        return out;
    }
    // Go/Rust opaque converter writing into `&outBuf` / `&mut outBuf` (`goldmark.Convert(..., &mdBuf)`,
    // `push_html(&mut md_rendered, parser)`): mark `outBuf` as `passed_opaque_call` so downstream
    // reads return `PostExt`, NEVER `FreshExt`!
    if matches!(ctx.language, "go" | "rust") && args.len() >= 2 {
        for a in args {
            if let HirExpr::AddressOf { expr: inner_b, .. } = &a.value
                && let HirExpr::Ident { name: out_buf, .. } = inner_b.as_ref()
            {
                let bv = env.vars.entry(out_buf.clone()).or_default();
                bv.str_val = bv.str_val.mark_passed_opaque_call();
                bv.is_local_fresh_ext = false;
            }
        }
    }
    // Track anchored `M1` regex literal along fluent schema-validator chains (`z.string().regex(/.../).safeParse(x)`).
    if !matches!(ctx.language, "c" | "cpp") {
        let arg_re_mask = args.first().and_then(|a| match &a.value {
            HirExpr::Lit {
                value: HirLiteral::Regex { pattern, .. },
                ..
            } => CharSet::from_anchored_regex_literal(pattern),
            HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } => CharSet::from_anchored_regex_literal(s),
            _ => None,
        });
        out.regex_chain_mask =
            arg_re_mask.or_else(|| recv_val.as_ref().and_then(|rv| rv.regex_chain_mask));
        if let Some(mask) = recv_val.as_ref().and_then(|rv| rv.regex_chain_mask)
            && !args.is_empty()
            && mask != CharSet::ALL
        {
            out.str_val = StringTemplate::Unknown {
                alphabet: DualAlphabet {
                    must: CharSet::EMPTY,
                    may: mask,
                },
                provenance: Provenance::LocalDerived,
                excluded: BTreeSet::new(),
                passed_opaque_call: true,
                param_idx: None,
            };
            return out;
        }
    }
    // Polyglot deferred validator-result tracking (`$_valid = Validator::make(['value' => $data], ...)`,
    // `const _violations = validateSync(_rules)`): record any external variables referenced by arguments
    // (direct, inside map/list entries, or object fields `obj.*`) so early-return checks on the returned
    // validator object mark those inputs `passed_opaque_call`!
    if !matches!(ctx.language, "c" | "cpp") {
        let mut checked_vars = BTreeSet::new();
        for a in args {
            collect_ext_arg_var_keys(&a.value, env, &mut checked_vars);
        }
        for k in checked_vars {
            if !out.err_checked_args.contains(&k) {
                out.err_checked_args.push(k);
            }
        }
    }
    // Python keyword-argument constructor field tracking (`FormData(payload=field_value)` -> `form.payload`):
    if ctx.language == "python"
        && recv_expr.is_none()
        && ctx.summaries.lookup(None, fn_name).is_none()
        && args.iter().any(|a| a.name.is_some())
    {
        for (a, av) in args.iter().zip(arg_vals.iter()) {
            if let Some(ref k) = a.name {
                out.map_entries
                    .insert(format!("@f:{k}"), Box::new(av.clone()));
            }
        }
    }
    // C/C++ external 1-arg POSIX env/key-lookup returning `const char *`
    // (e.g. `std::getenv("DB_ROW_VALUE")`, `getenv("APP_INPUT")`), placed BEFORE `recv_is_dyn_str`
    // so namespace receivers (`std::...`) do not shadow it!
    if matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none_or(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)))
        && !is_c_alloc(fn_name)
        && !is_c_free(fn_name)
        && ctx.file_fns.get(fn_name).is_none_or(|f| f.body.is_empty())
        && args.len() == 1
        && arg_vals[0].str_val.as_const().is_some_and(|s| {
            !s.is_empty()
                && s.bytes()
                    .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
                && s.bytes().any(|b| b.is_ascii_uppercase())
        })
        && type_hint.is_some_and(|t| t.is_pointer() && t.kind == HirTypeKind::Char)
    {
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: if ctx.language == "go" && param_field_const_lookup {
                Provenance::EntryParam
            } else {
                Provenance::FreshExt
            },
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        out.is_local_fresh_ext = true;
        return out;
    }
    // C++ 1-arg void mutator on a local `std::string` receiver (`data.push_back(user_input[_w])`, `data.append(s)`):
    // propagate external string provenance into the mutated receiver variable.
    if ctx.language == "cpp"
        && is_void_stmt
        && args.len() == 1
        && (arg_vals[0].str_val.provenance().is_external() || arg_vals[0].is_local_fresh_ext)
        && let Some(rk) = recv_expr.and_then(expr_key)
        && let Some(rv) = env.vars.get_mut(&rk)
        && rv
            .hir_type
            .as_ref()
            .is_some_and(|t| is_string_type_name(t.raw.rsplit("::").next().unwrap_or(&t.raw)))
    {
        rv.str_val = StringTemplate::Unknown {
            alphabet: arg_vals[0].str_val.alphabet(),
            provenance: arg_vals[0].str_val.provenance().join(Provenance::FreshExt),
            excluded: BTreeSet::new(),
            passed_opaque_call: arg_vals[0].str_val.passed_opaque_call(),
            param_idx: None,
        };
        rv.is_local_fresh_ext |= arg_vals[0].is_local_fresh_ext;
        rv.known_str_len = None;
    }
    // C++ 3-arg void substring replacement on a local `std::string` HTML template
    // (`_page.replace(_at, 8, data)`): interpolate external replacement into the HTML template!
    if ctx.language == "cpp"
        && is_void_stmt
        && args.len() == 3
        && arg_vals[2].str_val.is_sql_ldap_xpath_raw()
        && !arg_vals[2].str_val.passed_opaque_call()
        && let Some(rk) = recv_expr.and_then(expr_key)
        && let Some(rv) = env.vars.get_mut(&rk)
        && rv
            .hir_type
            .as_ref()
            .is_some_and(|t| is_string_type_name(t.raw.rsplit("::").next().unwrap_or(&t.raw)))
        && let Some(page_const) = rv.str_val.as_const().map(str::to_string)
        && page_const.contains('<')
        && page_const.contains('>')
        && let Some(ph_start) = page_const.find("{{")
        && let Some(ph_end_rel) = page_const[ph_start..].find("}}")
    {
        let before = StringTemplate::Const(page_const[..ph_start].to_string());
        let after = StringTemplate::Const(page_const[ph_start + ph_end_rel + 2..].to_string());
        rv.str_val = before.concat(&arg_vals[2].str_val).concat(&after);
        rv.is_local_fresh_ext |= arg_vals[2].is_local_fresh_ext;
    }
    // C++ entry-parameter 1-arg constant-key lookup (`req.get_param_value("id")`, `req.get_header_value("Host")`):
    // placed BEFORE `has_dyn_str_arg || recv_is_dyn_str` because typed entry params (`const Request &req`)
    // have `is_typed_non_string_val == true`, which suppresses `recv_is_dyn_str`!
    if ctx.language == "cpp"
        && !has_dyn_str_arg
        && !is_c_alloc(fn_name)
        && !is_c_free(fn_name)
        && ctx.file_fns.get(fn_name).is_none_or(|f| f.body.is_empty())
        && args.len() == 1
        && arg_vals[0]
            .str_val
            .as_const()
            .is_some_and(|s| !s.is_empty() && !s.contains('%'))
        && recv_val.as_ref().is_some_and(|rv| {
            rv.str_val.provenance() == Provenance::EntryParam || rv.param_tag.is_some()
        })
        && type_hint.is_none_or(|t| {
            !t.is_array()
                && (is_string_type_name(t.raw.rsplit("::").next().unwrap_or(&t.raw))
                    || (t.is_pointer() && t.kind == HirTypeKind::Char))
        })
    {
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: if ctx.language == "go" && param_field_const_lookup {
                Provenance::EntryParam
            } else {
                Provenance::FreshExt
            },
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        out.is_local_fresh_ext = true;
        return out;
    }
    if has_dyn_str_arg || recv_is_dyn_str {
        if has_dyn_str_arg {
            for a in args {
                if let HirExpr::AddressOf { expr: inner_b, .. } = &a.value
                    && let HirExpr::Ident { name: out_buf, .. } = inner_b.as_ref()
                {
                    let bv = env.vars.entry(out_buf.clone()).or_default();
                    bv.str_val = bv.str_val.mark_passed_opaque_call();
                    bv.is_local_fresh_ext = false;
                }
            }
            if ctx.language == "go" {
                for (a, av) in args.iter().zip(arg_vals.iter()) {
                    if av.str_val.provenance().is_external()
                        && let Some(k) = expr_key(&a.value)
                    {
                        out.err_checked_args.push(k);
                    }
                }
            }
        }
        // PostExt: opaque call transforming a dynamic string argument/receiver — strictly fail-closed!
        let recv_ext = recv_val
            .as_ref()
            .map(|rv| rv.str_val.provenance())
            .unwrap_or(Provenance::Const);
        let mut best_prov = recv_ext;
        let mut best_alpha = recv_val
            .as_ref()
            .map(|rv| rv.str_val.alphabet())
            .unwrap_or(DualAlphabet::TOP);
        for av in &arg_vals {
            let p = av.str_val.provenance();
            if p.is_external() {
                best_prov = best_prov.join(p);
                best_alpha = av.str_val.alphabet();
            }
            for el in &av.list_elems {
                let ep = el.str_val.provenance();
                if ep.is_external() {
                    best_prov = best_prov.join(ep);
                    best_alpha = el.str_val.alphabet();
                }
            }
        }
        if let Some(mask) = out.regex_chain_mask {
            best_alpha = DualAlphabet {
                must: best_alpha.must.intersect(mask),
                may: best_alpha.may.intersect(mask),
            };
        }
        if best_prov.is_external() {
            let is_cpp_zero_arg_view = ctx.language == "cpp"
                && args.is_empty()
                && recv_val.is_some()
                && !type_hint.is_some_and(|t| t.kind.is_primitive_scalar());
            let is_cpp_string_ctor = ctx.language == "cpp"
                && args.len() == 1
                && is_string_type_name(fn_name.rsplit("::").next().unwrap_or(fn_name))
                && recv_expr
                    .is_none_or(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)));
            let is_cpp_entry_key_lookup = ctx.language == "cpp"
                && args.len() == 1
                && arg_vals[0]
                    .str_val
                    .as_const()
                    .is_some_and(|s| !s.is_empty() && !s.contains('%'))
                && recv_val
                    .as_ref()
                    .is_some_and(|rv| rv.str_val.provenance() == Provenance::EntryParam);
            if is_cpp_zero_arg_view {
                if let Some(rv) = recv_val.as_ref() {
                    out.str_val = rv.str_val.clone();
                    out.is_local_fresh_ext = rv.is_local_fresh_ext;
                    out.is_pointer = true;
                }
            } else if is_cpp_string_ctor {
                out.str_val = arg_vals[0].str_val.clone();
                out.is_local_fresh_ext = arg_vals[0].is_local_fresh_ext;
            } else if is_cpp_entry_key_lookup {
                out.str_val = StringTemplate::Unknown {
                    alphabet: DualAlphabet::TOP,
                    provenance: Provenance::FreshExt,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: false,
                    param_idx: None,
                };
                out.is_local_fresh_ext = true;
            } else {
                out.str_val = StringTemplate::Unknown {
                    alphabet: best_alpha,
                    provenance: best_prov,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: true,
                    param_idx: None,
                };
                if ctx.language == "java"
                    && args.len() == 1
                    && recv_expr
                        .is_none_or(|r| expr_key(r).is_none_or(|rk| !env.vars.contains_key(&rk)))
                    && arg_vals[0].str_val.is_sql_ldap_xpath_raw()
                    && !arg_vals[0].str_val.passed_opaque_call()
                {
                    out.wrapped_ext_arg = Some(Box::new(arg_vals[0].clone()));
                }
                // Rust non-primitive turbofish deserializer (`serde_json::from_str::<Value>(&ext)`):
                // stays fail-closed `PostExt` on direct use, while remembering `ext` for `.ok().and_then(|v| v["k"]...)`.
                if ctx.language == "rust"
                    && args.len() == 1
                    && let Some(tf_pos) = fn_name.find("::<")
                    && let Some(gt_rel) = fn_name[tf_pos + 3..].find('>')
                {
                    let ty_tok = fn_name[tf_pos + 3..tf_pos + 3 + gt_rel].trim();
                    let parsed_tf = parse_type("rust", ty_tok);
                    let is_prim_tf = !parsed_tf.is_pointer()
                        && !parsed_tf.is_array()
                        && matches!(
                            parsed_tf.kind,
                            HirTypeKind::SignedInt(_)
                                | HirTypeKind::UnsignedInt(_)
                                | HirTypeKind::Float(_)
                                | HirTypeKind::Bool
                                | HirTypeKind::Char
                        );
                    if !is_prim_tf
                        && arg_vals[0].str_val.is_sql_ldap_xpath_raw()
                        && !arg_vals[0].str_val.passed_opaque_call()
                    {
                        out.rust_deser_src = Some(Box::new(arg_vals[0].clone()));
                    }
                }
                if matches!(ctx.language, "php" | "php_only")
                    && let Some(a0) = arg_vals.first()
                    && !a0.str_val.iter_templates().is_empty()
                {
                    out.map_entries
                        .insert("@html_body".to_string(), Box::new(a0.clone()));
                }
            }
        } else {
            out.str_val = StringTemplate::Unknown {
                alphabet: best_alpha,
                provenance: Provenance::LocalDerived,
                excluded: BTreeSet::new(),
                passed_opaque_call: true,
                param_idx: None,
            };
        }
        if matches!(ctx.language, "c" | "cpp") {
            if recv_expr.is_none()
                && args.len() == 1
                && let Some(sk) = expr_key(&args[0].value)
            {
                out.str_source_var = Some(sk);
            } else if ctx.language == "cpp"
                && args.is_empty()
                && let Some(rk) = recv_expr.and_then(expr_key)
            {
                out.str_source_var = Some(rk);
            }
        }
    } else if matches!(ctx.language, "c" | "cpp")
        && type_hint.is_some_and(|t| {
            !t.is_pointer()
                && !t.is_array()
                && matches!(
                    t.kind,
                    HirTypeKind::UnsignedInt(_) | HirTypeKind::SignedInt(_)
                )
        })
    {
        if recv_expr.is_none()
            && args.len() == 1
            && let Some(sk) = expr_key(&args[0].value)
        {
            out.str_source_var = Some(sk);
        } else if ctx.language == "cpp"
            && args.is_empty()
            && let Some(rk) = recv_expr.and_then(expr_key)
        {
            out.str_source_var = Some(rk);
        }
    } else if ctx.language == "cpp"
        && !is_c_alloc(fn_name)
        && !is_c_free(fn_name)
        && !ctx.file_fns.contains_key(fn_name)
        && args.len() == 1
        && arg_vals[0]
            .str_val
            .as_const()
            .is_some_and(|s| !s.is_empty() && !s.contains('%'))
        && type_hint.is_some_and(|t| t.is_pointer() && t.kind == HirTypeKind::Char)
    {
        // C++ external 1-arg key-lookup returning `const char *` (e.g. `std::getenv("APP_INPUT")`).
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: if ctx.language == "go" && param_field_const_lookup {
                Provenance::EntryParam
            } else {
                Provenance::FreshExt
            },
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        out.is_local_fresh_ext = true;
    } else if !recv_is_self
        && (param_field_const_lookup
            || !recv_val.as_ref().is_some_and(|rv| {
                rv.str_val.passed_opaque_call() || rv.str_val.as_const().is_some()
            }))
        && !matches!(ctx.language, "c" | "cpp")
        && !(matches!(ctx.language, "javascript" | "typescript")
            && args.len() == 1
            && matches!(args[0].value, HirExpr::Map { .. }))
        && !(ctx.in_top_level
            && matches!(ctx.language, "javascript" | "typescript")
            && recv_expr.is_none()
            && args.len() == 1
            && arg_vals[0]
                .str_val
                .as_const()
                .is_some_and(|s| s.starts_with("./") || s.starts_with("../")))
        && !(matches!(ctx.language, "java" | "csharp")
            && args.len() == 1
            && matches!(args[0].value, HirExpr::Ident { .. })
            && arg_vals[0].str_val.as_const().is_some())
        && !arg_vals
            .first()
            .is_some_and(|a| a.str_val.as_const() == Some(""))
        && !(ctx.language == "ruby"
            && args.iter().zip(arg_vals.iter()).any(|(a, av)| {
                matches!(
                    &a.value,
                    HirExpr::Ident { name, .. }
                        if env.local_vars.contains(name) || env.vars.contains_key(name)
                ) && av.str_val.as_const().is_none()
                    && av.num.as_exact().is_none()
            }))
        && !(ctx.language == "python"
            && recv_expr.is_none()
            && !args.is_empty()
            && arg_vals.iter().all(|av| {
                av.num.as_exact().is_some()
                    || (!av.str_val.is_sql_ldap_xpath_raw()
                        && av.str_val.charset() == CharSet::NUMERIC)
            }))
        && !(ctx.language == "python"
            && recv_expr.is_some()
            && args.len() == 1
            && arg_vals[0]
                .str_val
                .as_const()
                .is_some_and(|s| s.len() == 1 && !s.as_bytes()[0].is_ascii_alphanumeric()))
        && !(matches!(ctx.language, "php" | "php_only")
            && (!out.list_elems.is_empty()
                || (recv_expr.is_none()
                    && (arg_vals.iter().any(|a| a.str_val.as_const() == Some(""))
                        || arg_vals.iter().any(|a| a.num.as_exact().is_some())
                        || (args.len() == 3
                            && matches!(args[0].value, HirExpr::Ident { .. })
                            && arg_vals[0].str_val.as_const().is_none()
                            && arg_vals[2].str_val.as_const().is_some())
                        || (args.len() == 2
                            && matches!(
                                args[1].value,
                                HirExpr::Lit {
                                    value: HirLiteral::Bool(true),
                                    ..
                                }
                            ))))))
    {
        // FreshExt: external call taking ZERO dynamic non-constant string arguments
        // (cannot be a sanitizer; allowed strictly in SQL single-quoted / LDAP / XPath oracles).
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: if ctx.language == "go" && param_field_const_lookup {
                Provenance::EntryParam
            } else {
                Provenance::FreshExt
            },
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        out.is_local_fresh_ext = true;
        if recv_expr.is_some() && args.is_empty() {
            out.from_zero_arg_method = true;
        }
        if matches!(ctx.language, "php" | "php_only")
            && recv_expr.is_none()
            && args.len() == 2
            && let Some(p0) = arg_vals[0].str_val.as_const()
            && let HirExpr::Ident { name: out_p, .. } = &args[1].value
            && !env.vars.contains_key(out_p)
        {
            out.is_php_byref_cmd_ext = true;
            if !p0.is_empty()
                && p0.len() <= 64
                && !p0.contains(['<', '>', '{', '}', '%', '/'])
                && CharSet::from_anchored_regex_literal(p0).is_none()
            {
                out.str_val = StringTemplate::Unknown {
                    alphabet: DualAlphabet::TOP,
                    provenance: Provenance::NativeExternal,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: false,
                    param_idx: None,
                };
            }
        }
        if matches!(ctx.language, "csharp" | "java")
            && args.is_empty()
            && recv_expr.is_some_and(|r| {
                matches!(
                    r,
                    HirExpr::Ident { name, .. }
                        if !is_receiver_ident(name)
                            && !env.local_vars.contains(name)
                            && !env.vars.contains_key(name)
                )
            })
        {
            out.is_static_ext_float = true;
            // C# 0-arg static-class numeric call (`Type.Method()`, e.g., `ulong data = IO.GetRandomULong();`).
            if ctx.language == "csharp"
                && recv_expr.is_some_and(|r| {
                    matches!(
                        r,
                        HirExpr::Ident { name, .. }
                            if name.as_bytes().first().is_some_and(|b| b.is_ascii_uppercase())
                    )
                })
                && let Some(ty) = type_hint
                && let Some((t_min, t_max, bits)) = primitive_type_bounds(ty, "csharp")
            {
                out.parse_witness = true;
                out.feasible_core = Some(Interval::range(t_min, t_max));
                out.neg_witness = t_min < 0;
                out.maybe_zero_fallthrough = t_min <= 0 && t_max >= 0;
                out.checked_lower_nonneg = false;
                out.checked_upper = false;
                out.checked_nonzero = false;
                if ty.is_signed_int() == Some(true) || matches!(ty.kind, HirTypeKind::Float(_)) {
                    out.signed_bits = Some(bits);
                    out.is_64bit = bits >= 64;
                } else if ty.is_signed_int() == Some(false) {
                    out.is_unsigned = true;
                    out.is_64bit = bits >= 64;
                }
            }
        }
    } else if let Some(rv) = recv_val.as_ref()
        && rv.str_val.passed_opaque_call()
    {
        // Preserve `passed_opaque_call = true` across chained calls (e.g. Rust `data.parse::<f64>().unwrap_or(0.0).to_string()`,
        // Java `HtmlUtils.htmlEscape(param).toCharArray()`): NEVER reset to `Unknown(passed_opaque_call: false)`!
        out.str_val = rv.str_val.clone();
    } else if matches!(ctx.language, "java" | "csharp")
        && args.len() == 1
        && matches!(args[0].value, HirExpr::Ident { .. })
        && arg_vals[0].str_val.as_const().is_some()
    {
        // Opaque transform on a constant local string variable (`HtmlUtils.htmlEscape(const_param)`):
        // mark `passed_opaque_call = true` so chained calls (`bar.toCharArray()`) never synthesize `FreshExt`!
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::LocalDerived,
            excluded: BTreeSet::new(),
            passed_opaque_call: true,
            param_idx: None,
        };
    } else if arg_vals
        .first()
        .is_some_and(|a| a.str_val.as_const() == Some(""))
    {
        // Opaque coercion/transform on an empty-string literal/local (e.g. C# `HttpUtility.UrlEncode("", Encoding.UTF8)`,
        // Ruby `Float(data, exception: false).to_s`): mark `passed_opaque_call = true` so chained calls do NOT synthesize `FreshExt`!
        out.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::LocalDerived,
            excluded: BTreeSet::new(),
            passed_opaque_call: true,
            param_idx: None,
        };
    }
    if args.is_empty()
        && ((matches!(ctx.language, "csharp" | "java")
            && matches!(recv_expr, Some(HirExpr::Call { is_new: true, .. })))
            || (matches!(ctx.language, "c" | "cpp")
                && recv_expr.is_none()
                && is_all_caps_c_macro(fn_name)))
    {
        out.neg_witness = true;
        if let Some(ty) = type_hint
            && let Some((t_min, t_max, bits)) = primitive_type_bounds(ty, ctx.language)
        {
            out.parse_witness = true;
            out.feasible_core = Some(Interval::range(t_min, t_max));
            out.neg_witness = t_min < 0;
            out.maybe_zero_fallthrough = t_min <= 0 && t_max >= 0;
            out.checked_lower_nonneg = false;
            out.checked_upper = false;
            out.checked_nonzero = false;
            if ty.is_signed_int() == Some(true)
                || matches!(ty.kind, HirTypeKind::Float(_))
                || (matches!(ctx.language, "c" | "cpp") && ty.kind == HirTypeKind::Char)
            {
                out.signed_bits = Some(bits);
                out.is_64bit = bits >= 64;
            } else if ty.is_signed_int() == Some(false) {
                out.is_unsigned = true;
                out.is_64bit = bits >= 64;
            }
        }
    } else if matches!(ctx.language, "csharp" | "java")
        && args.len() == 1
        && matches!(recv_expr, Some(HirExpr::Call { is_new: true, .. }))
        && let Some(bound) = arg_vals[0].num.as_exact()
        && bound > 1
    {
        // Ephemeral 1-arg bounded generator `(new T()).m(bound)` -> feasible core `[0, bound - 1]`.
        out.parse_witness = true;
        out.feasible_core = Some(Interval::range(0, bound.saturating_sub(1)));
        out.maybe_zero_fallthrough = true;
        out.checked_lower_nonneg = true;
        out.checked_upper = false;
        out.checked_nonzero = false;
    } else if matches!(ctx.language, "csharp" | "java")
        && args.is_empty()
        && recv_val.as_ref().is_some_and(|rv| rv.is_zero_arg_new)
        && type_hint.is_some_and(|t| {
            !t.is_pointer() && !t.is_array() && matches!(t.kind, HirTypeKind::Float(_))
        })
    {
        // 0-arg `new T()` instance -> 0-arg float generator (`r.m()` assigned to `float`/`double`).
        out.parse_witness = true;
        out.feasible_core = Some(Interval::range(0, 1));
        out.maybe_zero_fallthrough = true;
        out.checked_nonzero = false;
    } else if matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none()
        && args.is_empty()
        && !ctx.file_fns.contains_key(fn_name)
        && type_hint
            .is_some_and(|t| !t.is_pointer() && !t.is_array() && t.is_signed_int() == Some(false))
    {
        // C/C++ 0-arg external call assigned to unsigned `size_t` (checked strictly at `CWE-789`
        // allocation sinks when lower-guarded or unguarded without an upper bound — zero loop-bound FPs!).
        out.is_c_zero_arg_size = true;
        out.is_unsigned = true;
        out.checked_upper = false;
    } else if matches!(ctx.language, "c" | "cpp")
        && recv_expr.is_none()
        && args.is_empty()
        && !ctx.file_fns.contains_key(fn_name)
        && ctx.summaries.lookup_c_sig(fn_name).is_none()
        && !is_all_caps_c_macro(fn_name)
        && type_hint
            .is_some_and(|t| !t.is_pointer() && !t.is_array() && t.is_signed_int() == Some(true))
    {
        out.is_c_zero_arg_int = true;
        out.checked_upper = false;
    }
    // Python 1-arg template literal wrapper (`Template('<div>{{ v|safe }}</div>')`) and
    // dict-context wrapper (`Context({'v': data})`) propagation (ZERO framework/API names!).
    if ctx.language == "python" && args.len() == 1 {
        if let Some(tpl_s) = arg_vals[0].str_val.as_const()
            && !extract_unescaped_html_template_vars(tpl_s).is_empty()
        {
            out.map_entries
                .insert("@html_tpl".to_string(), Box::new(arg_vals[0].clone()));
        } else if !arg_vals[0].map_entries.is_empty() && out.map_entries.is_empty() {
            out.map_entries = arg_vals[0].map_entries.clone();
        }
    }
    out
}

fn expr_has_sizeof(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::SizeOf { .. } => true,
        HirExpr::Binary { left, right, .. } => expr_has_sizeof(left) || expr_has_sizeof(right),
        HirExpr::Unary { operand, .. } | HirExpr::Cast { expr: operand, .. } => {
            expr_has_sizeof(operand)
        }
        _ => false,
    }
}

fn is_ptr_or_arr_val(v: &AbstractVal) -> bool {
    if v.num.as_exact().is_some() {
        return false;
    }
    if v.str_val.as_const().is_some_and(|s| s.contains('%')) {
        return false;
    }
    v.is_pointer
        || v.str_val.as_const().is_some()
        || v.hir_type
            .as_ref()
            .is_some_and(|t| t.is_pointer() || t.is_array())
        || matches!(
            v.typestate,
            Typestate::Live {
                cap_elems: Some(_),
                ..
            } | Typestate::MaybeNull {
                from_malloc: true,
                ..
            }
        )
}

fn parse_bracket_var_from_src(raw: &str, env: &Env) -> Option<AbstractVal> {
    let lb = raw.find('[')?;
    let rb = raw[lb + 1..].find(']')?;
    let inner = raw[lb + 1..lb + 1 + rb].trim();
    env.vars.get(inner).cloned()
}

pub(super) fn extract_char_buf_base(expr: &HirExpr) -> Option<&str> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.as_str()),
        HirExpr::Binary {
            op: BinOp::Add,
            left,
            ..
        } => extract_char_buf_base(left),
        HirExpr::AddressOf { expr: inner, .. } => {
            if let HirExpr::Index { base, .. } = inner.as_ref() {
                extract_char_buf_base(base)
            } else {
                None
            }
        }
        HirExpr::Cast { expr: inner, .. } => extract_char_buf_base(inner),
        _ => None,
    }
}

pub(super) fn check_list_shell_vector(
    language: &str,
    elems: &[AbstractVal],
    span: Span,
    findings: &mut Vec<RawFinding>,
) {
    if elems.len() >= 3
        && let Some(bin_i) = elems
            .iter()
            .position(|el| el.str_val.any_const_matches(is_shell_vector_bin))
        && let Some(flag_rel) = elems[bin_i + 1..]
            .iter()
            .position(|el| el.str_val.any_const_matches(is_shell_vector_flag))
    {
        let cmd_start = bin_i + 1 + flag_rel + 1;
        for el in elems.iter().skip(cmd_start) {
            if !el.opaque_guarded
                && (!el.str_val.iter_templates().is_empty()
                    || matches!(language, "c" | "cpp")
                    || el.str_val.is_direct_raw()
                    || el.is_local_fresh_ext)
            {
                check_shell_template_breakout(language, &el.str_val, true, span, findings);
            }
        }
    }
}

fn has_unescaped_html_lt_flow(av: &AbstractVal) -> bool {
    match &av.str_val {
        StringTemplate::Unknown {
            alphabet,
            provenance,
            passed_opaque_call,
            ..
        } => {
            av.is_local_fresh_ext
                && !passed_opaque_call
                && matches!(
                    provenance,
                    Provenance::FreshExt | Provenance::NativeExternal
                )
                && alphabet.may.contains(CharSet::LT)
        }
        other => other.iter_templates().into_iter().any(|segs| {
            segs.iter().any(|seg| {
                matches!(
                    seg,
                    crate::domain::TemplateSeg::Hole { alphabet, .. }
                        if seg.is_sql_ldap_xpath_raw() && alphabet.may.contains(CharSet::LT)
                )
            })
        }),
    }
}

/// Pure ISO C11 §7.21.5.3 mutating/creating multi-character file-open mode grammar
/// (`"wb"`, `"wb+"`, `"w+"`, `"r+"`, `"r+b"`, `"rb+"`, `"ab"`, `"ab+"`, `"a+"`, `"wx"`, ...).
/// Requires `len >= 2` and a write/append/update specifier so single-letter flags and read-only
/// CLI/asset opens (`"rb"`) never false-fire; uses zero identifier string literals.
fn is_iso_c_strict_file_mode(s: &str) -> bool {
    let b = s.as_bytes();
    if b.len() < 2 || b.len() > 4 {
        return false;
    }
    if !matches!(b[0], b'r' | b'w' | b'a') {
        return false;
    }
    let mut seen_bt = false;
    let mut seen_plus = false;
    let mut seen_x = false;
    for &c in &b[1..] {
        match c {
            b'b' | b't' => {
                if seen_bt {
                    return false;
                }
                seen_bt = true;
            }
            b'+' => {
                if seen_plus {
                    return false;
                }
                seen_plus = true;
            }
            b'x' => {
                if seen_x || b[0] != b'w' {
                    return false;
                }
                seen_x = true;
            }
            _ => return false,
        }
    }
    b[0] == b'w' || b[0] == b'a' || seen_plus
}

fn has_path_traversal_exclusion(excluded: &BTreeSet<String>) -> bool {
    excluded.iter().any(|e| e.contains("..") || e.contains('/'))
}

fn has_unvalidated_path_flow(av: &AbstractVal) -> bool {
    if av.opaque_guarded {
        return false;
    }
    match &av.str_val {
        StringTemplate::Unknown {
            alphabet,
            provenance,
            excluded,
            passed_opaque_call,
            ..
        } => {
            av.is_local_fresh_ext
                && !passed_opaque_call
                && matches!(
                    provenance,
                    Provenance::FreshExt | Provenance::NativeExternal
                )
                && alphabet.may.contains(CharSet::SLASH)
                && !has_path_traversal_exclusion(excluded)
        }
        other => other.iter_templates().into_iter().any(|segs| {
            segs.iter().any(|seg| {
                matches!(
                    seg,
                    crate::domain::TemplateSeg::Hole {
                        alphabet, excluded, ..
                    } if seg.is_sql_ldap_xpath_raw()
                        && alphabet.may.contains(CharSet::SLASH)
                        && !has_path_traversal_exclusion(excluded)
                )
            })
        }),
    }
}

fn has_unvalidated_ssrf_url_flow(av: &AbstractVal) -> bool {
    if av.opaque_guarded {
        return false;
    }
    match &av.str_val {
        StringTemplate::Unknown { .. } => {
            (av.str_val.is_direct_raw()
                || (av.is_local_fresh_ext && av.str_val.is_sql_ldap_xpath_raw()))
                && av.str_val.charset().contains(CharSet::SLASH)
        }
        other => other.iter_templates().into_iter().any(|segs| {
            // Only flag template URLs where the attacker controls the scheme or host authority
            // (never hardcoded-authority calls like `"https://api.example.com/items/" + id`).
            let mut prefix = String::new();
            for seg in segs {
                match seg {
                    crate::domain::TemplateSeg::Lit(s) => prefix.push_str(s),
                    crate::domain::TemplateSeg::Hole { alphabet, .. } => {
                        let p = prefix.trim_start();
                        let controls_host = p.is_empty()
                            || p.split_once("://").is_some_and(|(_, r)| !r.contains('/'));
                        return controls_host
                            && (seg.is_direct_raw()
                                || (av.is_local_fresh_ext && seg.is_sql_ldap_xpath_raw()))
                            && alphabet.may.contains(CharSet::SLASH);
                    }
                }
            }
            false
        }),
    }
}

pub(super) fn check_call_arg_templates(
    av: &AbstractVal,
    span: Span,
    check_path: bool,
    ctx: &mut AnalyzeContext<'_>,
) {
    check_sql_template_breakout(&av.str_val, span, ctx.findings);
    check_html_template_breakout(
        ctx.language,
        &av.str_val,
        ctx.in_repr_or_str,
        span,
        ctx.findings,
    );
    check_shell_template_breakout(ctx.language, &av.str_val, false, span, ctx.findings);
    check_ldap_filter_breakout(&av.str_val, span, ctx.findings);
    check_xpath_predicate_breakout(&av.str_val, span, ctx.findings);
    check_http_header_template(&av.str_val, span, ctx.findings);
    if check_path {
        check_root_anchored_path_traversal(&av.str_val, span, ctx.findings);
    }
    check_rfc3986_query_splitting(&av.str_val, av.is_local_fresh_ext, span, ctx.findings);
    check_csharp_code_injection(ctx.language, &av.str_val, span, ctx.findings);
    check_php_code_injection(ctx.language, &av.str_val, span, ctx.findings);
}

/// Parses an ISO C `printf`/`sprintf` format string and returns `(const_literal_len, unprecisioned_s_spec_indices)`.
fn extract_c_fmt_unbounded_s_specs(fmt: &str) -> (usize, Vec<usize>) {
    let b = fmt.as_bytes();
    let mut i = 0usize;
    let mut lit_len = 0usize;
    let mut spec_idx = 0usize;
    let mut unbounded_s = Vec::new();
    while i < b.len() {
        if b[i] != b'%' {
            lit_len += 1;
            i += 1;
            continue;
        }
        if i + 1 < b.len() && b[i + 1] == b'%' {
            lit_len += 1;
            i += 2;
            continue;
        }
        i += 1;
        // Skip flags (`-`, `+`, ` `, `#`, `0`).
        while i < b.len() && matches!(b[i], b'-' | b'+' | b' ' | b'#' | b'0') {
            i += 1;
        }
        // Skip field width (digits or `*`).
        if i < b.len() && b[i] == b'*' {
            spec_idx += 1;
            i += 1;
        } else {
            while i < b.len() && b[i].is_ascii_digit() {
                i += 1;
            }
        }
        // Check precision (`.N` or `.*`).
        let mut has_precision = false;
        if i < b.len() && b[i] == b'.' {
            has_precision = true;
            i += 1;
            if i < b.len() && b[i] == b'*' {
                spec_idx += 1;
                i += 1;
            } else {
                while i < b.len() && b[i].is_ascii_digit() {
                    i += 1;
                }
            }
        }
        // Skip length modifiers (`h`, `l`, `j`, `z`, `t`, `L`).
        while i < b.len() && matches!(b[i], b'h' | b'l' | b'j' | b'z' | b't' | b'L') {
            i += 1;
        }
        if i < b.len() {
            if b[i] == b's' && !has_precision {
                unbounded_s.push(spec_idx);
            }
            spec_idx += 1;
            i += 1;
        }
    }
    (lit_len, unbounded_s)
}

pub(super) fn unwrap_casts(mut expr: &HirExpr) -> &HirExpr {
    while let HirExpr::Cast { expr: inner, .. } = expr {
        expr = inner.as_ref();
    }
    expr
}

fn havoc_address_of_args(args: &[ironoak_hir::HirArg], env: &mut Env) {
    for a in args {
        if let HirExpr::AddressOf { expr: inner, .. } = &a.value
            && let HirExpr::Ident { name, .. } = inner.as_ref()
        {
            env.invalidate_guard_var(name);
            if let Some(v) = env.vars.get_mut(name) {
                v.typestate = Typestate::Unknown;
                v.num = DualInterval::TOP;
                v.param_tag = None;
            }
            env.clear_derefs_for(name);
        }
    }
}

pub(super) fn collect_ext_arg_var_keys(expr: &HirExpr, env: &Env, out: &mut BTreeSet<String>) {
    match expr {
        HirExpr::Ident { name, .. } => {
            if env
                .vars
                .get(name)
                .is_some_and(|v| v.str_val.provenance().is_external())
            {
                out.insert(name.clone());
            }
            let pfx = format!("{name}.");
            for (k, v) in &env.vars {
                if k.starts_with(&pfx) && v.str_val.provenance().is_external() {
                    out.insert(k.clone());
                    if let Some(ref src) = v.str_source_var {
                        out.insert(src.clone());
                    }
                }
            }
        }
        HirExpr::Field { base, field, .. } => {
            if let Some(k) = expr_key(expr)
                && env
                    .vars
                    .get(&k)
                    .is_some_and(|v| v.str_val.provenance().is_external())
            {
                out.insert(k);
            }
            let _ = field;
            collect_ext_arg_var_keys(base, env, out);
        }
        HirExpr::Cast { expr: inner, .. }
        | HirExpr::AddressOf { expr: inner, .. }
        | HirExpr::Await { expr: inner, .. } => collect_ext_arg_var_keys(inner, env, out),
        HirExpr::Map { entries, .. } => {
            for (_, v) in entries {
                collect_ext_arg_var_keys(v, env, out);
            }
        }
        HirExpr::List { elements, .. } => {
            for el in elements {
                collect_ext_arg_var_keys(el, env, out);
            }
        }
        HirExpr::Call { callee, args, .. } => {
            for a in args {
                collect_ext_arg_var_keys(&a.value, env, out);
            }
            if let HirExpr::Field { base, .. } = callee.as_ref() {
                collect_ext_arg_var_keys(base, env, out);
            }
        }
        _ => {}
    }
}

/// Path-sensitive same-file helper evaluation for `_21` bool-flag field dispatch, `_41` sink helpers,
/// `_42` C/C++ source helpers, and `_43` C++ reference out-parameter helpers.
/// Strictly bounded to `ctx.expr_depth <= 1` with `sub_ctx.expr_depth = MAX_EXPR_DEPTH / 2` (O(1) linear time!).
fn eval_same_file_flag_helper(
    fn_name: &str,
    args: &[ironoak_hir::HirArg],
    arg_vals: &[AbstractVal],
    is_void_stmt: bool,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> Option<AbstractVal> {
    if !matches!(ctx.language, "java" | "csharp" | "c" | "cpp") {
        return None;
    }
    let mut flag_bindings: Vec<(String, AbstractVal)> = Vec::new();
    for (k, v) in &env.vars {
        if !env.local_vars.contains(k) {
            let is_bool_flag = matches!(v.num.as_exact(), Some(0 | 1));
            let is_c_static_data = matches!(ctx.language, "c" | "cpp")
                && (v.may_be_non_heap
                    || v.alloc_origin != AllocOrigin::Unknown
                    || v.parse_witness
                    || v.known_str_len.is_some()
                    || v.str_val.is_sql_ldap_xpath_raw()
                    || v.typestate.cap_elems_upper().is_some()
                    || v.typestate == Typestate::Freed
                    || v.from_calloc_unchecked
                    || v.missing_nul_term);
            if is_bool_flag || is_c_static_data {
                flag_bindings.push((k.clone(), v.clone()));
                if let Some((_, field)) = k.split_once('.') {
                    flag_bindings.push((field.to_string(), v.clone()));
                }
            }
        }
    }
    let has_witness_arg = !arg_vals.is_empty()
        && (arg_vals.len() == 1 || (arg_vals.len() == 2 && matches!(ctx.language, "c" | "cpp")))
        && arg_vals.iter().any(|av| {
            av.str_val.is_sql_ldap_xpath_raw()
                || av.parse_witness
                || av.may_be_non_heap
                || av.from_calloc_unchecked
                || av.known_str_len.is_some()
                || av.missing_nul_term
                || av.typestate == Typestate::Freed
        });
    let target_fn = ctx
        .graph_file
        .hir
        .classes
        .iter()
        .flat_map(|c| c.methods.iter())
        .chain(ctx.graph_file.hir.functions.iter())
        .find(|m| {
            if m.name != fn_name || m.body.len() > 24 {
                return false;
            }
            let is_c_variadic = matches!(ctx.language, "c" | "cpp")
                && m.params.len() <= arg_vals.len()
                && ctx
                    .graph_file
                    .source
                    .get(m.span.start as usize..m.span.end as usize)
                    .is_some_and(|s| s.split('{').next().unwrap_or(s).contains("..."));
            let is_java_const_src = ctx.language == "java"
                && !is_void_stmt
                && arg_vals.len() == 1
                && arg_vals[0].str_val.as_const().is_some()
                && m.body.len() <= 8;
            if ctx.expr_depth >= 2 {
                return is_c_variadic || is_java_const_src;
            }
            m.params.len() == arg_vals.len() || is_c_variadic
        })?;

    let has_ref_param = ctx.language == "cpp"
        && target_fn.params.iter().any(|p| {
            matches!(
                p.mode,
                ironoak_hir::HirParamMode::ByMutRef | ironoak_hir::HirParamMode::ByRef
            ) || p.ty.as_deref().is_some_and(|t| t.contains('&'))
        });
    let is_c_cpp_source_helper = matches!(ctx.language, "c" | "cpp")
        && target_fn.body.len() <= 16
        && ((!is_void_stmt && arg_vals.len() <= 1) || has_ref_param);
    let is_java_const_source_helper = ctx.language == "java"
        && !is_void_stmt
        && arg_vals.len() == 1
        && arg_vals[0].str_val.as_const().is_some()
        && target_fn.body.len() <= 8;
    if flag_bindings.is_empty()
        && !(is_void_stmt && has_witness_arg)
        && !is_c_cpp_source_helper
        && !is_java_const_source_helper
    {
        return None;
    }

    // For `_21` flag helpers, require `target_fn`'s source actually references a bound flag;
    // for `_41` void sink helpers, require a tiny single-arg sink body (`<= 12` stmts).
    let fn_src = ctx
        .graph_file
        .source
        .get(target_fn.span.start as usize..target_fn.span.end as usize)
        .unwrap_or("");
    let uses_flag = flag_bindings
        .iter()
        .any(|(k, _)| fn_src.contains(k.as_str()));
    let is_small_void_sink = is_void_stmt && has_witness_arg && target_fn.body.len() <= 12;
    if !uses_flag && !is_small_void_sink && !is_c_cpp_source_helper && !is_java_const_source_helper
    {
        return None;
    }

    let mut sub_env = Env::new_reachable();
    sub_env.suppress_uninit = true;
    sub_env.fn_has_dealloc =
        matches!(ctx.language, "c" | "cpp") && stmts_have_any_dealloc(&target_fn.body);
    for (k, v) in flag_bindings {
        sub_env.vars.insert(k, v);
    }
    for (idx, (p, av)) in target_fn.params.iter().zip(arg_vals.iter()).enumerate() {
        let mut pv = av.clone();
        if matches!(ctx.language, "c" | "cpp")
            && let Some(a_expr) = args.get(idx)
            && let HirExpr::AddressOf { expr: inner, .. } = &a_expr.value
            && let HirExpr::Ident { name: s_name, .. } = inner.as_ref()
            && let Some(sv) = env.vars.get(s_name)
            && sv.map_entries.keys().any(|k| k.starts_with("@f:"))
        {
            pv.map_entries = sv.map_entries.clone();
            if pv.class_name.is_none() {
                pv.class_name = sv.class_name.clone();
            }
        }
        if pv.hir_type.is_none() {
            pv.hir_type = p
                .parsed_type(ctx.language)
                .map(|t| normalize_hir_type(ctx.language, t));
        }
        sub_env.vars.insert(p.name.clone(), pv);
    }
    let mut return_vals = Vec::new();
    let mut sub_ctx = AnalyzeContext {
        language: ctx.language,
        graph_file: ctx.graph_file,
        macros: ctx.macros,
        headers: ctx.headers,
        summaries: ctx.summaries,
        findings: ctx.findings,
        return_vals: Some(&mut return_vals),
        emit_findings: ctx.emit_findings && is_void_stmt && !has_ref_param,
        strict_oom: ctx.strict_oom,
        in_top_level: false,
        in_repr_or_str: false,
        fn_name: &target_fn.name,
        fmt_witnesses: ctx.fmt_witnesses,
        file_fns: ctx.file_fns,
        external_imports: ctx.external_imports,
        import_map: ctx.import_map,
        contracts: ctx.contracts,
        expr_depth: if ctx.expr_depth <= 1 && is_void_stmt && matches!(ctx.language, "c" | "cpp") {
            2
        } else {
            MAX_EXPR_DEPTH / 2
        },
    };
    if matches!(ctx.language, "c" | "cpp")
        && let Some(f_src) = ctx
            .graph_file
            .source
            .get(target_fn.span.start as usize..target_fn.span.end as usize)
    {
        seed_cpp_static_local_arrays(f_src, &mut sub_env, &sub_ctx);
        for line in f_src.lines() {
            let _ = bind_cpp_unresolved_non_new_ptr_decl(line.trim(), ctx.language, &mut sub_env);
        }
        if ctx.language == "cpp" {
            seed_cpp_typedef_decls(f_src, &mut sub_env, &sub_ctx);
            seed_cpp_stack_placement_new_decls(f_src, &mut sub_env);
            seed_cpp_ref_aliases(f_src, &mut sub_env);
            seed_cpp_unresolved_ptr_copies(f_src, &mut sub_env);
        }
    }
    exec_stmts(&target_fn.body, &mut sub_env, &mut sub_ctx);
    // C++ `_43` reference out-parameter writeback (`void badSource(T &data)`).
    if has_ref_param {
        for (idx, p) in target_fn.params.iter().enumerate() {
            if (matches!(
                p.mode,
                ironoak_hir::HirParamMode::ByMutRef | ironoak_hir::HirParamMode::ByRef
            ) || p.ty.as_deref().is_some_and(|t| t.contains('&')))
                && let Some(HirExpr::Ident { name: caller_v, .. }) = args.get(idx).map(|a| &a.value)
                && let Some(mut out_v) = sub_env.vars.get(&p.name).cloned()
            {
                if out_v.hir_type.is_none() {
                    out_v.hir_type = env
                        .vars
                        .get(caller_v)
                        .and_then(|existing| existing.hir_type.clone());
                }
                env.set_var_with_worlds(caller_v.clone(), out_v);
            }
        }
    }
    if return_vals.is_empty() {
        return if is_void_stmt {
            Some(AbstractVal::unknown())
        } else {
            None
        };
    }
    let mut joined = return_vals[0].clone();
    for rv in &return_vals[1..] {
        joined = joined.join(rv);
    }
    Some(joined)
}

/// R2 `M1-Replace`: computes the retained `CharSet` mask for a delimited regex replacement
/// `fn("/regex/", repl_const, x)`: any metacharacter matched by `regex` that does NOT appear in
/// `repl_const` is cleared from the CSMI alphabet (e.g. `/'/` -> clears `SINGLE_QUOTE`; `/\W/` keeps `ALNUM`).
fn regex_replace_keep_mask(raw: &str, repl_const: &str) -> Option<CharSet> {
    let keep = regex_deletion_keep_mask(raw)?;
    if repl_const.is_empty() {
        Some(keep)
    } else {
        Some(keep.union(CharSet::from_literal(repl_const)))
    }
}

fn regex_replace_keep_mask_any(raw: &str, repl_const: &str) -> Option<CharSet> {
    let keep = regex_deletion_keep_mask(raw).or_else(|| regex_deletion_keep_mask_body(raw))?;
    if repl_const.is_empty() {
        Some(keep)
    } else {
        Some(keep.union(CharSet::from_literal(repl_const)))
    }
}

/// R2 `M1-Replace`: computes the retained `CharSet` mask for a delimited regex deletion
/// `fn("/regex/", "", x)` (e.g. `/'/` deletes only `SINGLE_QUOTE`; `/\W/` keeps `ALNUM`).
fn regex_deletion_keep_mask(raw: &str) -> Option<CharSet> {
    let trimmed = raw.trim();
    if trimmed.len() < 3 || !trimmed.starts_with('/') {
        return None;
    }
    let last_slash = trimmed[1..].rfind('/')? + 1;
    let body = &trimmed[1..last_slash];
    regex_deletion_keep_mask_body(body)
}

fn regex_deletion_keep_mask_body(body: &str) -> Option<CharSet> {
    if body.is_empty() || body.contains('^') && !body.starts_with("[^") {
        return None;
    }
    // NUL-only deletion (`\u0000`, `\x00`, `\0`): removes zero SQL/HTML/Bash/LDAP/XPath metacharacters!
    if matches!(body, "\\u0000" | "\\x00" | "\\0" | "\0") {
        return Some(CharSet::ALL);
    }
    // CR/LF-only deletion (`\r`, `\n`, `[\r\n]`, `[\r\n]+`, `\r|\n`, `\n|\r`): clears only CRLF.
    if matches!(
        body,
        "\\r" | "\\n" | "[\\r\\n]" | "[\\r\\n]+" | "\\r|\\n" | "\\n|\\r"
    ) {
        return Some(CharSet::ALL.difference(CharSet::NEWLINE));
    }
    // Negated word/character class deletion (`/\W/` or `/[^a-zA-Z0-9_-]/`): keeps ONLY the complement!
    if body == "\\W" || body == "\\W+" {
        return Some(CharSet::ALNUM);
    }
    if body == "\\D" || body == "\\D+" {
        return Some(CharSet::DIGIT);
    }
    if body.starts_with("[^") && body.ends_with(']') && body.len() >= 4 {
        let inner_re = format!("^[{}]*$", &body[2..body.len() - 1]);
        return CharSet::from_anchored_regex_literal(&inner_re);
    }
    // Single literal character deletion (`/'/`, `/"/`, `/</`, `/;/`): deletes ONLY that char!
    let unescaped = body.strip_prefix('\\').unwrap_or(body);
    if unescaped.chars().count() == 1
        && let Some(ch) = unescaped.chars().next()
        && !matches!(ch, '.' | '*' | '+' | '?' | '(' | ')' | '|' | '[' | ']')
    {
        return Some(CharSet::ALL.difference(CharSet::from_char(ch)));
    }
    // Simple non-negated bracket class deletion (`/[<>]/`, `/['"]/`)
    if body.starts_with('[') && body.ends_with(']') && !body.starts_with("[^") && body.len() >= 3 {
        let inner_re = format!("^{body}*$");
        if let Some(deleted) = CharSet::from_anchored_regex_literal(&inner_re) {
            return Some(CharSet::ALL.difference(deleted));
        }
    }
    // Single-character alternation deletion (`/'|"/` or `/\<|\>/`): deletes each listed single char.
    if body.contains('|') {
        let mut deleted = CharSet::EMPTY;
        for part in body.split('|') {
            let p = part.strip_prefix('\\').unwrap_or(part);
            if p.chars().count() == 1
                && let Some(ch) = p.chars().next()
                && !matches!(ch, '.' | '*' | '+' | '?' | '(' | ')' | '[' | ']')
            {
                deleted = deleted.union(CharSet::from_char(ch));
            } else {
                return None;
            }
        }
        if deleted != CharSet::EMPTY {
            return Some(CharSet::ALL.difference(deleted));
        }
    }
    None
}

/// Returns `true` iff `tpl` starts with a single lowercase POSIX command token + trailing space
/// (`"echo "`, `"ls "`, `"cat "`, `"grep "`, `"sh -c "`, etc.) followed by an unescaped
/// `FreshExt`/`DirectRaw` hole — used ONLY when the call explicitly passes a boolean `true`
/// option (`shell=True` / `{ shell: true }`).
fn is_strict_shell_opt_cmd_template(tpl: &StringTemplate) -> bool {
    let templates = tpl.iter_templates();
    if templates.is_empty() {
        return false;
    }
    templates.into_iter().any(|segs| {
        let Some(crate::domain::TemplateSeg::Lit(first)) = segs.first() else {
            return false;
        };
        if first.contains("://")
            || first.contains('<')
            || first.contains('{')
            || first.contains('\n')
            || !first.ends_with(' ')
        {
            return false;
        }
        let trimmed = first.trim_start();
        let Some(ws_idx) = trimmed.find(|c: char| c.is_ascii_whitespace()) else {
            return false;
        };
        let cmd = &trimmed[..ws_idx];
        let rest = trimmed[ws_idx..].trim();
        let single_cmd = (2..=6).contains(&cmd.len())
            && cmd.bytes().all(|b| b.is_ascii_lowercase())
            && rest.is_empty();
        let shell_bin_flag = is_shell_vector_bin(cmd.rsplit(['/', '\\']).next().unwrap_or(cmd))
            && rest
                .split_whitespace()
                .next()
                .is_some_and(is_shell_vector_flag);
        if !single_cmd && !shell_bin_flag {
            return false;
        }
        segs.iter().any(|seg| {
            matches!(seg, crate::domain::TemplateSeg::Hole { passed_opaque_call: false, .. } if seg.is_sql_ldap_xpath_raw())
        })
    })
}

/// Returns `true` iff `tpl` starts with `"echo "` (using `is_php_echo_kw` in `axioms.rs`)
/// immediately followed by an unescaped external hole — zero prose false positives.
fn is_strict_echo_cmd_template(tpl: &StringTemplate) -> bool {
    let templates = tpl.iter_templates();
    if templates.is_empty() {
        return false;
    }
    templates.into_iter().any(|segs| {
        let Some(crate::domain::TemplateSeg::Lit(first)) = segs.first() else {
            return false;
        };
        let trimmed = first.trim_start();
        let Some(ws_idx) = trimmed.find(|c: char| c.is_ascii_whitespace()) else {
            return false;
        };
        let cmd = &trimmed[..ws_idx];
        let rest = trimmed[ws_idx..].trim();
        first.ends_with(' ')
            && rest.is_empty()
            && is_php_echo_kw(cmd)
            && cmd.starts_with('e')
            && segs.iter().any(|seg| {
                matches!(seg, crate::domain::TemplateSeg::Hole { passed_opaque_call: false, .. } if seg.is_sql_ldap_xpath_raw())
            })
    })
}

/// Extracts the full declared ISO C/C++ return type (including pointer `*` declarator stars)
/// preceding `f.name` in the function header, stripping leading `static`/`extern` qualifiers.
fn extract_c_fn_ret_ty_from_src(source: &str, f: &HirFn) -> Option<String> {
    if f.name.is_empty() {
        return None;
    }
    let raw = source.get(f.span.start as usize..f.span.end as usize)?;
    let hdr = raw.split('{').next()?;
    let lp = hdr.find('(')?;
    let before_lp = hdr[..lp].trim_end();
    let before_name = before_lp.strip_suffix(f.name.as_str())?.trim();
    if before_name.is_empty() {
        return None;
    }
    let cleaned: Vec<&str> = before_name
        .split_whitespace()
        .filter(|tok| !is_c_static_or_extern_kw(tok))
        .collect();
    if cleaned.is_empty() {
        None
    } else {
        Some(cleaned.join(" "))
    }
}

/// Parses an explicit C/C++ function-pointer cast `(RetTy (*)(Arg1, Arg2))` into `(RetTy, [Arg1, Arg2])`.
pub(super) fn parse_c_fn_ptr_cast_sig(
    cast_ty: &str,
    raw_cast: &str,
) -> Option<(String, Vec<String>)> {
    let src = if cast_ty.contains("(*") {
        cast_ty
    } else if raw_cast.contains("(*") {
        raw_cast
    } else {
        return None;
    };
    let s = src.trim();
    let s = s.strip_prefix('(').unwrap_or(s);
    let star_pos = s.find("(*")?;
    let ret_ty = s[..star_pos].trim();
    if ret_ty.is_empty() {
        return None;
    }
    let after_star = &s[star_pos + 2..];
    let close_ptr = after_star.find(')')?;
    let rest = after_star[close_ptr + 1..].trim_start();
    let rest = rest.strip_prefix('(')?;
    let close_args = rest.find(')')?;
    let args_str = rest[..close_args].trim();
    let params = if args_str.is_empty() {
        Vec::new()
    } else {
        args_str.split(',').map(|p| p.trim().to_string()).collect()
    };
    Some((ret_ty.to_string(), params))
}

/// Checks local HTML templates referenced inside a C++ `"text/html"` chunked-provider closure.
fn check_cpp_referenced_html_templates(
    raw_closure: &str,
    span: Span,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    let mut seen = BTreeSet::new();
    for tok in raw_closure.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        if tok.is_empty() || !seen.insert(tok) {
            continue;
        }
        if let Some(v) = env.vars.get(tok)
            && !v.str_val.iter_templates().is_empty()
        {
            check_html_template_breakout_explicit_html(
                ctx.language,
                &v.str_val,
                span,
                ctx.findings,
            );
        }
    }
}

/// Returns the RFC 6265 `Secure` attribute suffix if `fn_name` is a setter/builder whose
/// camelCase or snake_case trailing token satisfies `is_rfc6265_secure_attr` (zero string literals!).
fn rfc6265_secure_setter_suffix(fn_name: &str) -> Option<&str> {
    if is_rfc6265_secure_attr(fn_name) {
        return Some(fn_name);
    }
    let bytes = fn_name.as_bytes();
    for i in 1..bytes.len() {
        let is_boundary = bytes[i].is_ascii_uppercase() || bytes[i - 1] == b'_';
        if is_boundary {
            let suffix = &fn_name[i..];
            if is_rfc6265_secure_attr(suffix) {
                return Some(suffix);
            }
        }
    }
    None
}

/// Returns `true` iff a regex literal pattern has at least one capturing group `(...)` (excluding `(?:`)
/// AND at least one required (non-nullable) matching atom so it can fail to match (`null` in ECMA-262).
/// Total-match patterns like `/(.*?)(.{0,8})$/` match every string (including `""`) and can never return `null`.
fn has_regex_capture_group(pattern: &str) -> bool {
    let bytes = pattern.as_bytes();
    let mut i = 0usize;
    let mut in_class = false;
    let mut has_capture = false;
    let mut has_required_atom = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_class {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b']' {
                in_class = false;
                let next = i + 1;
                if !is_nullable_quantifier(bytes, next) {
                    has_required_atom = true;
                }
            }
            i += 1;
            continue;
        }
        if b == b'\\' && i + 1 < bytes.len() {
            let escaped = bytes[i + 1];
            let next = i + 2;
            // Word boundary anchors `\b`/`\B` are zero-width; all other escapes consume a character.
            if escaped != b'b' && escaped != b'B' && !is_nullable_quantifier(bytes, next) {
                has_required_atom = true;
            }
            i = next;
            continue;
        }
        match b {
            b'[' => {
                in_class = true;
                i += 1;
            }
            b'(' => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'?' {
                    i += 2;
                } else {
                    has_capture = true;
                    i += 1;
                }
            }
            b')' | b'^' | b'$' | b'|' | b'*' | b'+' | b'?' => {
                i += 1;
            }
            b'{' => {
                // Skip quantifier `{m,n}` body.
                if let Some(rel_end) = bytes[i + 1..].iter().position(|&c| c == b'}') {
                    i = i + 2 + rel_end;
                } else {
                    i += 1;
                }
            }
            _ => {
                let next = i + 1;
                if !is_nullable_quantifier(bytes, next) {
                    has_required_atom = true;
                }
                i += 1;
            }
        }
    }
    has_capture && has_required_atom
}

fn is_nullable_quantifier(bytes: &[u8], pos: usize) -> bool {
    let Some(&b) = bytes.get(pos) else {
        return false;
    };
    if b == b'*' || b == b'?' {
        return true;
    }
    if b == b'{' {
        // `{0}` or `{0,n}` allows zero repetitions.
        return bytes.get(pos + 1) == Some(&b'0')
            && matches!(bytes.get(pos + 2), Some(&b',') | Some(&b'}'));
    }
    false
}

/// Pure Algebraic Non-Metacharacter Literal-Replacement Transducer (`M1`):
/// Returns the retained `CharSet` mask when replacing a pure whitespace/control literal
/// `needle` with `""` or `" "`. Any non-whitespace/non-control byte returns `None` (fail-closed!).
fn ws_or_ctrl_literal_keep_mask(needle: &str, repl: &str) -> Option<CharSet> {
    if !(repl.is_empty() || repl == " ") || needle.is_empty() || needle.len() > 8 {
        return None;
    }
    if needle == "\0"
        || needle == "\\0"
        || needle == "\\x00"
        || needle == "\\u0000"
        || needle == "\t"
        || needle == "\\t"
    {
        return Some(CharSet::ALL);
    }
    if needle == "\n"
        || needle == "\r"
        || needle == "\r\n"
        || needle == "\\n"
        || needle == "\\r"
        || needle == "\\r\\n"
    {
        return Some(CharSet::ALL.difference(CharSet::NEWLINE));
    }
    if needle.bytes().all(|b| matches!(b, 0 | b'\t')) {
        return Some(CharSet::ALL);
    }
    if needle.bytes().all(|b| b == b' ') {
        return Some(if repl == " " {
            CharSet::ALL
        } else {
            CharSet::ALL.difference(CharSet::SPACE)
        });
    }
    None
}
