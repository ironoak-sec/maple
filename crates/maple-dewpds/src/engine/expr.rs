use crate::csmi::{apply_format_dict, apply_format_template, check_shell_template_breakout};
use crate::domain::{
    AbstractVal, AllocOrigin, CharSet, DualAlphabet, DualInterval, Env, Interval, Provenance,
    StringTemplate, Typestate,
};
use crate::epistemic::{RawFinding, check_ax5a_mul_overflow, expr_key};
use crate::preproc::{MacroTable, MacroVal};
use crate::tier1_oracles::{
    check_http_header_key_value, check_ldap_filter_breakout, check_pem_private_key_literal,
    check_rfc6265_brace_options_src, check_rfc6265_cookie_template, check_xpath_predicate_breakout,
    extract_rfc6265_brace_keys,
};
use ironoak_hir::{
    BinOp, HirExpr, HirLiteral, HirStmt, HirTarget, HirTemplatePart, HirType, HirTypeKind,
    SizeOfOperand, Span, UnaryOp, parse_type,
};
use maple_core::axioms::{
    is_array_length_prop, is_csharp_has_value_prop, is_null_ident, is_php_superglobal,
    is_receiver_ident, is_rfc9110_location_header, is_shell_vector_bin, is_shell_vector_flag,
    is_string_type_name, parse_c_limit_const, parse_polyglot_float_limit, parse_polyglot_int_limit,
};
use maple_core::{AnalysisLayer, ViolationKind};
use std::collections::BTreeSet;

use super::call::{CallParts, check_list_shell_vector, eval_call, parse_c_fn_ptr_cast_sig};
use super::cond::{eval_cond_static, refine_env_by_cond};
use super::cpp_decl::{is_cpp_ref_alias_binding_for, line_slice_at};
use super::memory::{
    ArithOverflowOp, OverflowCtx, check_c_struct_cast_small_buf, check_div_zero,
    check_explicit_nullable_deref, check_go_err_deref, check_guaranteed_null_deref,
    check_index_access, check_maybe_null_lookup_deref, check_numeric_truncation,
    check_pointer_deref, check_signed_overflow, handle_free_var, mark_alloc_escaped,
};
use super::stmt::{exec_assign, exec_stmts};
use super::types::{
    apply_decl_type, clean_type_name, detect_range_span_witness, is_wide_char_type,
    normalize_hir_type, raw_ty_is_unsigned,
};
use super::{AnalyzeContext, FreeKind, MAX_EXPR_DEPTH};

/// Returns `true` iff `expr` is an explicit `null`/`None`/`nil` literal/ident (excluding C `0`).
fn is_typed_null_lit(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Null,
            ..
        } => true,
        HirExpr::Ident { name, .. } => is_null_ident(name),
        _ => false,
    }
}

pub fn eval_expr(expr: &HirExpr, env: &mut Env, ctx: &mut AnalyzeContext<'_>) -> AbstractVal {
    eval_expr_with_type_hint(expr, None, env, ctx)
}

pub(super) fn eval_expr_with_type_hint(
    expr: &HirExpr,
    type_hint: Option<&HirType>,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> AbstractVal {
    if ctx.expr_depth >= MAX_EXPR_DEPTH {
        return AbstractVal::unknown();
    }
    ctx.expr_depth += 1;
    let res = eval_expr_inner(expr, type_hint, env, ctx);
    ctx.expr_depth -= 1;
    res
}

fn eval_expr_inner(
    expr: &HirExpr,
    type_hint: Option<&HirType>,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> AbstractVal {
    match expr {
        HirExpr::Lit { value, span } => {
            if let HirLiteral::Str(s) = value
                && matches!(ctx.language, "php" | "php_only")
                && s.contains('$')
                && ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                    .is_some_and(|raw| raw.starts_with('"'))
                && let Some(tpl) = expand_php_double_quoted_interp(s, env)
            {
                let mut av = AbstractVal::unknown();
                av.str_val = tpl;
                return av;
            }
            eval_literal_with_span(
                value,
                *span,
                &ctx.graph_file.source,
                ctx.emit_findings,
                ctx.findings,
            )
        }
        HirExpr::Ident { name, span } => eval_ident(name, *span, env, ctx),
        HirExpr::Field {
            base,
            field,
            optional,
            span,
        } => {
            // JLS §4.2.1 & ECMA-334 §8.3.6 fixed-width integer type limit constants
            // (handles both `Ident` and C# keyword `Raw` bases like `byte.MaxValue`, `int.MaxValue`).
            let limit_base = match base.as_ref() {
                HirExpr::Ident { name, .. } => Some(name.as_str()),
                HirExpr::Raw { text, .. } => Some(text.trim()),
                _ => None,
            };
            if let Some(base_n) = limit_base {
                if let Some((lim_val, bits, is_u)) =
                    parse_polyglot_int_limit(ctx.language, base_n, field)
                {
                    let mut av = AbstractVal::exact_int(lim_val);
                    av.from_limit_const = true;
                    av.is_unsigned = is_u;
                    if !is_u {
                        av.signed_bits = Some(bits);
                    }
                    av.is_64bit = bits >= 64;
                    if lim_val > 0 {
                        av.may_hit_type_max = true;
                    } else if lim_val < 0 || (is_u && lim_val == 0) {
                        av.may_hit_type_min = true;
                    }
                    return av;
                }
                if let Some((fval, bits)) = parse_polyglot_float_limit(ctx.language, base_n, field)
                {
                    let mut av = AbstractVal::unknown();
                    av.float_const = Some(fval);
                    av.exceeds_f32_max = fval.is_infinite() || fval.abs() > f32::MAX as f64;
                    av.is_64bit = bits >= 64;
                    let mut ft = parse_type(ctx.language, base_n);
                    ft.kind = HirTypeKind::Float(bits);
                    av.hir_type = Some(ft);
                    return av;
                }
            }
            let bv = eval_expr(base, env, ctx);
            if ctx.emit_findings {
                // C/C++ CWE-457: direct public data-member read on an uninitialized local POD struct
                // (`twoIntsStruct data; printIntLine(data.intOne);`) or uninitialized struct array element
                // (`data[i].intOne`). Never fires on method calls (`eval_call` does not evaluate `HirExpr::Field`)
                // or structs with any field/index write anywhere in the function.
                if matches!(ctx.language, "c" | "cpp") {
                    check_c_struct_cast_small_buf(&bv, field, *span, ctx);
                    if !env.in_conditional_branch
                        && !env.suppress_uninit
                        && let HirExpr::Ident { name, .. } = base.as_ref()
                        && bv.uninit_struct_fields.contains(field)
                        && !env.addr_or_cond_assigned.contains(name)
                    {
                        ctx.findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::UninitRead,
                            rule_tag: "uninit_anon_struct_field_read".to_string(),
                            span: *span,
                            line_override: None,
                            message: format!(
                                "Layer A CWE-457: reading uninitialized field `{field}` of anonymous local struct `{name}`"
                            ),
                        });
                    } else if !env.in_conditional_branch
                        && let HirExpr::Ident { name, .. } = base.as_ref()
                        && !env.suppress_uninit
                        && bv.elements_uninit
                        && !bv.is_pointer
                        && !bv.hir_type.as_ref().is_some_and(|t| t.is_array())
                        && !env.addr_or_cond_assigned.contains(name)
                        && !env.written_in_any_branch.contains(name)
                        && !env.field_written_in_fn.contains(name)
                    {
                        ctx.findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::UninitRead,
                            rule_tag: "uninit_struct_field_read".to_string(),
                            span: *span,
                            line_override: None,
                            message: format!(
                                "Layer A CWE-457: reading field `{field}` of uninitialized struct `{name}`"
                            ),
                        });
                    } else if let HirExpr::Index {
                        base: arr_base,
                        index: arr_idx,
                        ..
                    } = base.as_ref()
                        && let HirExpr::Ident { name, .. } = arr_base.as_ref()
                        && let Some(arr_v) = env.vars.get(name)
                        && !env.addr_or_cond_assigned.contains(name)
                        && !env.written_in_any_branch.contains(name)
                    {
                        if arr_v.elements_uninit
                            && (arr_v
                                .hir_type
                                .as_ref()
                                .is_some_and(|t| t.kind == HirTypeKind::Named)
                                || arr_v.sym_sizeof_type.is_some())
                            && !env.index_written_in_fn.contains(name)
                        {
                            ctx.findings.push(RawFinding {
                                layer: AnalysisLayer::CoreDualWpds,
                                violation: ViolationKind::UninitRead,
                                rule_tag: "uninit_struct_array_elem_read".to_string(),
                                span: *span,
                                line_override: None,
                                message: format!(
                                    "Layer A CWE-457: reading field `{field}` of uninitialized struct array `{name}`"
                                ),
                            });
                        } else if let Some(init_k) = arr_v.init_prefix_len {
                            let idx_hi = match arr_idx.as_ref() {
                                HirExpr::Ident { name: idx_n, .. } => {
                                    env.vars.get(idx_n).map(|iv| iv.num.may.hi)
                                }
                                HirExpr::Lit {
                                    value: HirLiteral::Int(k),
                                    ..
                                } => Some(*k as i128),
                                _ => eval_pure_const_num(arr_idx, env, ctx.macros, ctx.language),
                            };
                            if idx_hi.is_some_and(|hi| hi >= init_k) {
                                ctx.findings.push(RawFinding {
                                    layer: AnalysisLayer::CoreDualWpds,
                                    violation: ViolationKind::UninitRead,
                                    rule_tag: "uninit_array_partial_init_read".to_string(),
                                    span: *span,
                                    line_override: None,
                                    message: format!(
                                        "Layer A CWE-457: reading field `{field}` beyond initialized prefix {init_k} of struct array `{name}`"
                                    ),
                                });
                            }
                        }
                    }
                }
                check_pointer_deref(&bv, base, *span, env, ctx);
                check_guaranteed_null_deref(
                    &bv,
                    base.span(),
                    *span,
                    Some(field.as_str()),
                    *optional,
                    ctx,
                );
                if !optional {
                    check_explicit_nullable_deref(base, &bv, Some(field.as_str()), *span, env, ctx);
                    check_maybe_null_lookup_deref(&bv, base.span(), *span, *optional, ctx);
                    check_go_err_deref(&bv, *span, ctx);
                    // R4 `L8`: record unguarded Java/C# instance field dereference for same-block
                    // deref-before-null-check (`Ax2`).
                    if matches!(ctx.language, "java" | "csharp")
                        && !(ctx.language == "csharp" && is_csharp_has_value_prop(field))
                        && !bv.checked_nonnull
                        && !matches!(bv.typestate, Typestate::Live { .. } | Typestate::Null)
                        && let HirExpr::Ident { name, .. } = base.as_ref()
                        && !is_receiver_ident(name)
                        && env.vars.contains_key(name)
                        && name
                            .as_bytes()
                            .first()
                            .is_some_and(|b| b.is_ascii_lowercase() || *b == b'_')
                    {
                        env.derefed_before_null_check
                            .entry(name.clone())
                            .or_insert(*span);
                    }
                }
            }
            // Java `arr.length` (JLS §10.7) & C# `arr.Length` (ECMA-334 §17.2) on fixed-length arrays.
            if is_array_length_prop(ctx.language, field)
                && let Some(cap) = bv.typestate.cap_elems_upper()
            {
                return AbstractVal::exact_int(cap);
            }
            if let Some(k) = expr_key(base) {
                let fk = format!("{k}.{field}");
                if let Some(fv) = env.vars.get(&fk) {
                    let mut out = fv.clone();
                    if out.hir_type.is_none()
                        && let Some(fty) = bv
                            .class_name
                            .as_deref()
                            .and_then(|cn| ctx.summaries.structs.field_type(cn, field))
                            .or_else(|| {
                                (ctx.language == "go")
                                    .then(|| {
                                        ctx.summaries
                                            .structs
                                            .consistent_field_type(field)
                                            .filter(|t| matches!(t.kind, HirTypeKind::Float(_)))
                                    })
                                    .flatten()
                            })
                    {
                        out.hir_type = Some(fty.clone());
                    }
                    return out;
                }
                if matches!(ctx.language, "c" | "cpp")
                    && let Some(ref last_u) = bv.union_last
                {
                    return (**last_u).clone();
                }
            }
            if let Some(fv) = bv.map_entries.get(&format!("@f:{field}")) {
                return (**fv).clone();
            }
            // Python `@property` / 0-arg instance getter method resolution (`RequestPayload(v).value`).
            if ctx.language == "python"
                && ctx.expr_depth < MAX_EXPR_DEPTH / 2
                && let Some(ref cls_name) = bv.class_name
                && let Some(prop_fn) = ctx
                    .graph_file
                    .hir
                    .classes
                    .iter()
                    .find(|c| &c.name == cls_name)
                    .and_then(|c| {
                        c.methods.iter().find(|m| {
                            m.name == *field
                                && !m.body.is_empty()
                                && m.params.len() == 1
                                && is_receiver_ident(&m.params[0].name)
                        })
                    })
            {
                let mut prop_env = Env::new_reachable();
                let recv_param = prop_fn.params[0].name.clone();
                for (mk, mv) in &bv.map_entries {
                    if let Some(fld_n) = mk.strip_prefix("@f:") {
                        prop_env
                            .vars
                            .insert(format!("{recv_param}.{fld_n}"), (**mv).clone());
                    }
                }
                prop_env.vars.insert(recv_param, bv.clone());
                let mut ret_vals = Vec::new();
                let mut dummy_findings = Vec::new();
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
                    fn_name: &prop_fn.name,
                    fmt_witnesses: ctx.fmt_witnesses,
                    file_fns: ctx.file_fns,
                    external_imports: ctx.external_imports,
                    import_map: ctx.import_map,
                    contracts: ctx.contracts,
                    expr_depth: ctx.expr_depth + 1,
                };
                exec_stmts(&prop_fn.body, &mut prop_env, &mut sub_ctx);
                if !ret_vals.is_empty() {
                    let mut joined = ret_vals[0].clone();
                    for rv in &ret_vals[1..] {
                        joined = joined.join(rv);
                    }
                    return joined;
                }
            }
            if matches!(ctx.language, "rust" | "javascript" | "typescript" | "go")
                && let Some(fv) = bv.map_entries.get(field)
            {
                let mut out = (**fv).clone();
                if matches!(ctx.language, "javascript" | "typescript")
                    && out.typestate == Typestate::Null
                {
                    out.typestate = Typestate::Unknown;
                }
                return out;
            }
            let schema_ty = bv
                .class_name
                .as_deref()
                .and_then(|cn| ctx.summaries.structs.field_type(cn, field))
                .or_else(|| {
                    if matches!(ctx.language, "c" | "cpp") {
                        ctx.summaries.structs.unique_field_type(field)
                    } else if ctx.language == "go" {
                        ctx.summaries
                            .structs
                            .consistent_field_type(field)
                            .filter(|t| matches!(t.kind, HirTypeKind::Float(_)))
                    } else {
                        None
                    }
                });
            if let Some(fty) = schema_ty {
                let mut fv = AbstractVal::unknown();
                fv.hir_type = Some(fty.clone());
                fv.is_pointer = fty.is_pointer();
                fv.is_unsigned = fty.is_signed_int() == Some(false);
                if let Some(len) = fty.fixed_array_len()
                    && len > 1
                {
                    let es = fty.element_byte_size().unwrap_or(4);
                    fv.typestate = Typestate::Live {
                        cap_bytes: Some(DualInterval::exact((len * es) as i128)),
                        cap_elems: Some(DualInterval::exact(len as i128)),
                        elem_size: Some(es),
                        is_stack: true,
                        pointee_var: None,
                        offset_elems: DualInterval::exact(0),
                    };
                }
                if bv.str_val.provenance().is_external()
                    && is_string_type_name(fty.raw.rsplit("::").next().unwrap_or(&fty.raw))
                {
                    fv.str_val = StringTemplate::Unknown {
                        alphabet: bv.str_val.alphabet(),
                        provenance: bv.str_val.provenance(),
                        excluded: BTreeSet::new(),
                        passed_opaque_call: bv.str_val.passed_opaque_call(),
                        param_idx: None,
                    };
                    fv.is_local_fresh_ext = bv.is_local_fresh_ext;
                }
                return fv;
            }
            // Fallback to `HeaderTable` (`Gamma_H`) non-FAM fixed struct field capacities.
            if matches!(ctx.language, "c" | "cpp")
                && let Some(cap) = ctx.headers.field_capacity(field)
                && cap > 1
            {
                let mut fv = AbstractVal::unknown();
                fv.typestate = Typestate::Live {
                    cap_bytes: None,
                    cap_elems: Some(DualInterval::exact(cap as i128)),
                    elem_size: None,
                    is_stack: true,
                    pointee_var: None,
                    offset_elems: DualInterval::exact(0),
                };
                return fv;
            }
            let mut out = AbstractVal::unknown();
            out.is_local_fresh_ext = bv.is_local_fresh_ext;
            out.is_php_ext_handle = bv.is_php_ext_handle;
            out.param_tag = bv.param_tag;
            out.opaque_guarded = bv.opaque_guarded;
            if ctx.language == "csharp"
                && matches!(base.as_ref(), HirExpr::Index { .. })
                && bv.param_tag.is_some()
                && !bv.str_val.passed_opaque_call()
            {
                // C# parameter collection element field access (`cookieSources[0].Value` — ZERO property names!).
                out.str_val = StringTemplate::Unknown {
                    alphabet: DualAlphabet::TOP,
                    provenance: Provenance::FreshExt,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: false,
                    param_idx: None,
                };
                out.is_local_fresh_ext = true;
            } else if ctx.language == "ruby" && !bv.str_val.iter_templates().is_empty() {
                // Ruby parentheseless 0-arg method on a formatted template (e.g. `("<div>" + data + "</div>").html_safe`).
                out.str_val = bv.str_val.clone();
            } else if bv.str_val.provenance().is_external() {
                out.str_val = StringTemplate::Unknown {
                    alphabet: bv.str_val.alphabet(),
                    provenance: bv.str_val.provenance(),
                    excluded: BTreeSet::new(),
                    passed_opaque_call: bv.str_val.passed_opaque_call(),
                    param_idx: None,
                };
            } else if ctx.language == "ruby"
                && bv.str_val.as_const().is_none()
                && bv.map_entries.is_empty()
                && bv.list_elems.is_empty()
                && let HirExpr::Field { base: root_b, .. } = base.as_ref()
                && let HirExpr::Ident { name: root_n, .. } = root_b.as_ref()
                && !is_receiver_ident(root_n)
                && !env.local_vars.contains(root_n)
                && !env.vars.contains_key(root_n)
                && root_n
                    .bytes()
                    .next()
                    .is_some_and(|b| b.is_ascii_lowercase())
            {
                out.str_val = StringTemplate::Unknown {
                    alphabet: DualAlphabet::TOP,
                    provenance: Provenance::FreshExt,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: false,
                    param_idx: None,
                };
                out.is_local_fresh_ext = true;
            }
            out
        }
        HirExpr::Index {
            base,
            index,
            optional,
            span,
        } => {
            let bv = eval_expr(base, env, ctx);
            let iv = eval_expr(index, env, ctx);
            if ctx.emit_findings {
                check_guaranteed_null_deref(&bv, base.span(), *span, None, *optional, ctx);
                if !optional {
                    check_explicit_nullable_deref(base, &bv, None, *span, env, ctx);
                    check_maybe_null_lookup_deref(&bv, base.span(), *span, *optional, ctx);
                }
            }
            if let (Some(s), Some(i)) = (bv.str_val.as_const(), iv.num.as_exact())
                && i >= 0
                && let Some(ch) = s.chars().nth(i as usize)
            {
                let mut av = AbstractVal::const_str(ch.to_string());
                av.num = DualInterval::exact(ch as i128);
                return av;
            }
            if !matches!(ctx.language, "c" | "cpp") {
                let sym_key = match index.as_ref() {
                    HirExpr::Ident { name, .. }
                        if ctx.language == "ruby" && name.starts_with(':') =>
                    {
                        Some(name.as_str())
                    }
                    _ => None,
                };
                if let Some(key_s) = iv.str_val.as_const().or(sym_key) {
                    if let Some(stored) = bv.map_entries.get(key_s) {
                        return (**stored).clone();
                    }
                    if let Some(bk) = expr_key(base)
                        && let Some(ev) = env.vars.get(&bk)
                        && let Some(stored) = ev.map_entries.get(key_s)
                    {
                        return (**stored).clone();
                    }
                }
                if let Some(i) = iv.num.as_exact() {
                    let key_s = i.to_string();
                    if let Some(stored) = bv.map_entries.get(&key_s) {
                        return (**stored).clone();
                    }
                    if let Some(bk) = expr_key(base)
                        && let Some(ev) = env.vars.get(&bk)
                        && let Some(stored) = ev.map_entries.get(&key_s)
                    {
                        return (**stored).clone();
                    }
                    if !bv.list_elems.is_empty() {
                        let resolved_opt = if i < 0 {
                            if matches!(ctx.language, "python" | "ruby") {
                                let r = bv.list_elems.len() as i128 + i;
                                if r >= 0 { Some(r as usize) } else { None }
                            } else {
                                None
                            }
                        } else {
                            Some(i as usize)
                        };
                        if let Some(resolved_idx) = resolved_opt
                            && let Some(el) = bv.list_elems.get(resolved_idx)
                        {
                            if ctx.emit_findings {
                                check_index_access(&bv, base, index, &iv, *span, env, ctx);
                            }
                            return el.clone();
                        }
                    }
                }
            }
            if matches!(ctx.language, "c" | "cpp")
                && let Some(i) = iv.num.as_exact()
                && (0..=7).contains(&i)
                && let Some(el) = bv.map_entries.get(&i.to_string())
            {
                if ctx.emit_findings {
                    check_index_access(&bv, base, index, &iv, *span, env, ctx);
                }
                return (**el).clone();
            }
            if ctx.emit_findings {
                check_index_access(&bv, base, index, &iv, *span, env, ctx);
                let is_prim_elem = bv
                    .hir_type
                    .as_ref()
                    .is_some_and(|t| t.kind.is_primitive_scalar());
                if matches!(ctx.language, "c" | "cpp")
                    && is_prim_elem
                    && let HirExpr::Ident { name, .. } = base.as_ref()
                    && !env.addr_or_cond_assigned.contains(name)
                    && !env.written_in_any_branch.contains(name)
                {
                    if bv.elements_uninit
                        && (!env.in_conditional_branch
                            || (bv.alloc_origin == AllocOrigin::HeapNewArray
                                && !env.index_written_in_fn.contains(name)))
                    {
                        ctx.findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::UninitRead,
                            rule_tag: "uninit_array_elem_read".to_string(),
                            span: *span,
                            line_override: None,
                            message: format!(
                                "Layer A CWE-457: reading uninitialized element of buffer `{name}`"
                            ),
                        });
                    } else if let Some(init_k) = bv.init_prefix_len
                        && iv.num.may.hi >= init_k
                    {
                        ctx.findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::UninitRead,
                            rule_tag: "uninit_array_partial_init_read".to_string(),
                            span: *span,
                            line_override: None,
                            message: format!(
                                "Layer A CWE-457: reading element beyond initialized prefix {init_k} of buffer `{name}`"
                            ),
                        });
                    }
                }
            }
            let mut out = AbstractVal::unknown();
            if let Some(mut elem_ty) = bv.hir_type.clone()
                && !elem_ty.array_dims.is_empty()
            {
                elem_ty.array_dims.pop();
                elem_ty.raw = elem_ty
                    .raw
                    .trim_end()
                    .trim_end_matches("[]")
                    .trim_end()
                    .to_string();
                out.hir_type = Some(elem_ty);
            }
            out.is_local_fresh_ext = bv.is_local_fresh_ext;
            out.is_php_ext_handle = bv.is_php_ext_handle;
            out.param_tag = bv.param_tag;
            if ctx.language == "cpp"
                && bv.is_finite_const_map
                && iv.str_val.is_sql_ldap_xpath_raw()
                && !iv.str_val.passed_opaque_call()
                && iv.str_val.as_const().is_none()
            {
                out.is_pointer = true;
                out.maybe_null_lookup = true;
                out.typestate = Typestate::MaybeNull {
                    cap_bytes: None,
                    cap_elems: None,
                    elem_size: None,
                    from_malloc: false,
                };
                return out;
            }
            if !matches!(ctx.language, "c" | "cpp")
                && iv.str_val.as_const().is_some()
                && !bv.str_val.is_sql_ldap_xpath_raw()
                && let HirExpr::Call { args: bargs, .. } = base.as_ref()
                && bargs.len() == 1
            {
                let prev_emit = ctx.emit_findings;
                ctx.emit_findings = false;
                let a0 = eval_expr(&bargs[0].value, env, ctx);
                ctx.emit_findings = prev_emit;
                if a0.str_val.is_sql_ldap_xpath_raw() && !a0.str_val.passed_opaque_call() {
                    out.str_val = a0.str_val;
                    out.is_local_fresh_ext = a0.is_local_fresh_ext;
                    return out;
                }
            }
            if ctx.language == "csharp"
                && bv.map_entries.is_empty()
                && bv.list_elems.is_empty()
                && iv.str_val.as_const().is_some_and(|s| !s.is_empty())
                && let HirExpr::Field { base: fbase, .. } = base.as_ref()
                && (root_ident_of_expr(fbase)
                    .and_then(|r| env.vars.get(r))
                    .is_some_and(|v| v.param_tag.is_some())
                    || (env.fn_has_annotations
                        && root_ident_of_expr(fbase).is_some_and(|r| {
                            !is_receiver_ident(r)
                                && !env.local_vars.contains(r)
                                && !env.vars.contains_key(r)
                        })))
            {
                // C# parameter or attribute-annotated controller property string-key indexer
                // (`req.QueryString["id"]` / `Request.Query["name"]` — ZERO property names!).
                out.str_val = StringTemplate::Unknown {
                    alphabet: DualAlphabet::TOP,
                    provenance: Provenance::FreshExt,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: false,
                    param_idx: None,
                };
                out.is_local_fresh_ext = true;
            } else if ctx.language == "c"
                && bv.param_tag.is_some()
                && !bv.str_val.passed_opaque_call()
                && iv.num.as_exact().is_some_and(|i| i >= 1)
                && bv
                    .hir_type
                    .as_ref()
                    .is_some_and(|t| t.pointer_depth >= 2 && t.kind == HirTypeKind::Char)
            {
                // ISO C §5.1.2.2.1 `char **argv` CLI argument indexing (`argv[1]`): fresh external input.
                out.str_val = StringTemplate::Unknown {
                    alphabet: DualAlphabet::TOP,
                    provenance: Provenance::FreshExt,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: false,
                    param_idx: None,
                };
                out.is_local_fresh_ext = true;
            } else if bv.str_val.provenance().is_external() {
                out.str_val = StringTemplate::Unknown {
                    alphabet: bv.str_val.alphabet(),
                    provenance: bv.str_val.provenance(),
                    excluded: BTreeSet::new(),
                    passed_opaque_call: bv.str_val.passed_opaque_call(),
                    param_idx: None,
                };
            } else if ctx.language == "ruby"
                && bv.str_val.as_const().is_none()
                && bv.map_entries.is_empty()
                && bv.list_elems.is_empty()
                && (iv.str_val.as_const().is_some()
                    || matches!(index.as_ref(), HirExpr::Ident { name, .. } if name.starts_with(':')))
                && match base.as_ref() {
                    HirExpr::Field { .. } => true,
                    HirExpr::Ident { name, .. } => {
                        !env.local_vars.contains(name) && !env.vars.contains_key(name)
                    }
                    HirExpr::Call { .. } => root_ident_through_calls(base)
                        .is_some_and(|r| !env.local_vars.contains(r) && !env.vars.contains_key(r)),
                    _ => false,
                }
            {
                out.str_val = StringTemplate::Unknown {
                    alphabet: DualAlphabet::TOP,
                    provenance: Provenance::FreshExt,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: false,
                    param_idx: None,
                };
                out.is_local_fresh_ext = true;
            }
            out
        }
        HirExpr::Deref { expr: inner, span } => {
            let pv = eval_expr(inner, env, ctx);
            if ctx.emit_findings {
                check_pointer_deref(&pv, inner, *span, env, ctx);
                if matches!(ctx.language, "c" | "cpp")
                    && !env.suppress_uninit
                    && !env.in_conditional_branch
                    && (pv.points_to_uninit.is_some() || pv.is_uninit_deref_ptr)
                {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::UninitRead,
                        rule_tag: if pv.is_uninit_deref_ptr {
                            "uninit_double_ptr_deref".to_string()
                        } else {
                            "uninit_pointee_deref".to_string()
                        },
                        span: *span,
                        line_override: None,
                        message:
                            "Layer A CWE-457: dereferencing pointer to uninitialized local variable"
                                .to_string(),
                    });
                }
                check_maybe_null_lookup_deref(&pv, inner.span(), *span, false, ctx);
                // ISO C §6.5(7) Type Confusion (`CWE-843`): dereferencing a pointer to a single stack
                // scalar (`char`/`short`) cast via `void *` to a strictly wider scalar pointer (`int *`).
                if matches!(ctx.language, "c" | "cpp")
                    && let HirExpr::Cast { ty: cast_ty, .. } = inner.as_ref()
                    && let Some(sb) = pv.pointee_scalar_bits
                {
                    let dst_ty = parse_type(ctx.language, cast_ty);
                    let dst_bits = if dst_ty.is_pointer() {
                        match dst_ty.kind {
                            HirTypeKind::SignedInt(b)
                            | HirTypeKind::UnsignedInt(b)
                            | HirTypeKind::Float(b)
                                if b > 0 =>
                            {
                                Some(b)
                            }
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if let Some(db) = dst_bits
                        && db > sb
                    {
                        ctx.findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::TypeConfusionFnPtr,
                            rule_tag: "cwe843_scalar_ptr_widening_cast".to_string(),
                            span: *span,
                            line_override: None,
                            message: format!(
                                "Layer A CWE-843: dereferencing {sb}-bit scalar through wider {db}-bit pointer cast `{cast_ty}`"
                            ),
                        });
                    }
                }
                check_go_err_deref(&pv, *span, ctx);
                // Go Spec §The zero value: unconditional deref `*p` of a local `var p *T`
                // that remains `Null` or `MaybeNull` without a dominating `p != nil` guard (`CWE-476`).
                if ctx.language == "go"
                    && !ctx.in_top_level
                    && !env.in_conditional_branch
                    && pv.go_zero_nil_ptr
                    && !pv.checked_nonnull
                    && !pv.opaque_guarded
                    && matches!(pv.typestate, Typestate::Null | Typestate::MaybeNull { .. })
                    && let HirExpr::Ident { name, .. } = inner.as_ref()
                    && env.local_vars.contains(name)
                {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::NullDeref,
                        rule_tag: "go_zero_nil_ptr_deref".to_string(),
                        span: *span,
                        line_override: None,
                        message: format!(
                            "Layer A Go CWE-476: pointer `{name}` may be nil from zero-value declaration without dominating nil check"
                        ),
                    });
                }
            }
            if let Typestate::Live {
                pointee_var: Some(ref target_var),
                ..
            } = pv.typestate
                && let Some(val) = env.vars.get(target_var)
            {
                let mut res = val.clone();
                if pv.points_to_uninit_ptr.is_some() {
                    res.is_uninit_deref_ptr = true;
                }
                return res;
            }
            let mut out = AbstractVal::unknown();
            if pv.points_to_uninit_ptr.is_some() {
                out.is_uninit_deref_ptr = true;
            }
            out
        }
        HirExpr::AddressOf { expr: inner, span } => {
            if ctx.language == "go"
                && ctx.emit_findings
                && let Some(raw_addr) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && raw_addr.contains('{')
            {
                check_rfc6265_brace_options_src(raw_addr, *span, ctx.findings);
            }
            if let HirExpr::Index { base, index, .. } = inner.as_ref() {
                if let HirExpr::Ident { name, .. } = base.as_ref()
                    && let Some(v) = env.vars.get_mut(name)
                {
                    v.elements_uninit = false;
                }
                let bv = eval_expr(base, env, ctx);
                let iv = eval_expr(index, env, ctx);
                let mut av = bv.clone();
                av.is_pointer = true;
                if let Typestate::Live {
                    cap_bytes,
                    cap_elems,
                    elem_size,
                    is_stack,
                    pointee_var,
                    offset_elems,
                } = bv.typestate
                {
                    av.typestate = Typestate::Live {
                        cap_bytes,
                        cap_elems,
                        elem_size,
                        is_stack,
                        pointee_var,
                        offset_elems: offset_elems.add_iv(iv.num),
                    };
                }
                return av;
            }
            let rust_borrowed = if ctx.language == "rust" {
                Some(eval_expr(inner, env, ctx))
            } else {
                None
            };
            let mut av = AbstractVal::unknown();
            if let Some(riv) = rust_borrowed {
                av.str_val = riv.str_val;
                av.is_local_fresh_ext = riv.is_local_fresh_ext;
                av.list_elems = riv.list_elems;
            }
            av.is_pointer = true;
            let mut addr_of_uninit: Option<String> = None;
            let mut addr_of_uninit_ptr: Option<String> = None;
            let pv = match inner.as_ref() {
                HirExpr::Ident { name, .. } => {
                    env.invalidate_guard_var(name);
                    if let Some(aid) = env.vars.get(name).and_then(|v| v.alloc_id)
                        && env.vars.get(name).is_some_and(|v| v.is_heap_alloc)
                    {
                        mark_alloc_escaped(aid, env);
                    }
                    if matches!(ctx.language, "c" | "cpp")
                        && !env.written_in_any_branch.contains(name)
                        && let Some(tv) = env.vars.get(name)
                        && tv.typestate == Typestate::Uninit
                        && !tv.hir_type.as_ref().is_some_and(|t| t.is_array())
                    {
                        let is_ptr =
                            tv.is_pointer || tv.hir_type.as_ref().is_some_and(|t| t.is_pointer());
                        if is_ptr {
                            addr_of_uninit_ptr = Some(name.clone());
                        } else {
                            addr_of_uninit = Some(name.clone());
                        }
                    }
                    if let Some(v) = env.vars.get_mut(name) {
                        v.elements_uninit = false;
                        v.uninit_struct_fields.clear();
                        v.go_zero_nil_ptr = false;
                    }
                    if let Some(target_v) = env.vars.get_mut(name) {
                        if matches!(target_v.typestate, Typestate::Uninit | Typestate::Null) {
                            target_v.typestate = Typestate::Unknown;
                        }
                        if !target_v.is_pointer
                            && !matches!(
                                target_v.typestate,
                                Typestate::Live {
                                    cap_elems: Some(_),
                                    ..
                                }
                            )
                        {
                            target_v.num = DualInterval::TOP;
                        }
                    }
                    Some(name.clone())
                }
                _ => None,
            };
            av.points_to_uninit = addr_of_uninit;
            av.points_to_uninit_ptr = addr_of_uninit_ptr;
            av.alloc_origin = AllocOrigin::Stack;
            av.may_be_non_heap = true;
            if matches!(ctx.language, "c" | "cpp")
                && let Some(ref target_name) = pv
                && let Some(src_ty) = env.vars.get(target_name).and_then(|v| v.hir_type.as_ref())
                && !src_ty.is_array()
                && !src_ty.is_pointer()
            {
                av.pointee_scalar_bits = match src_ty.kind {
                    HirTypeKind::Char | HirTypeKind::Bool => Some(8u8),
                    HirTypeKind::SignedInt(b) | HirTypeKind::UnsignedInt(b) if b > 0 => Some(b),
                    _ => None,
                };
            }
            av.typestate = Typestate::Live {
                cap_bytes: None,
                cap_elems: Some(DualInterval::exact(1)),
                elem_size: None,
                is_stack: true,
                pointee_var: pv,
                offset_elems: DualInterval::exact(0),
            };
            av
        }
        HirExpr::SizeOf { operand, .. } => {
            let sz = eval_sizeof(operand, env, ctx);
            let mut av = match sz {
                Some(n) => AbstractVal::exact_int(n as i128),
                None => {
                    let mut u = AbstractVal::unknown();
                    if let Some(t_name) = symbolic_sizeof_type_name(operand) {
                        u.sym_sizeof_factor = Some((1, t_name));
                    }
                    u
                }
            };
            av.is_unsigned = true;
            av.is_64bit = true;
            av
        }
        HirExpr::Delete {
            expr: inner,
            is_array,
            span,
        } => {
            let _ = eval_expr(inner, env, ctx);
            if matches!(ctx.language, "c" | "cpp") {
                let fkind = if *is_array {
                    FreeKind::CppDeleteArray
                } else {
                    FreeKind::CppDeleteScalar
                };
                handle_free_var(inner, fkind, *span, env, ctx);
            }
            AbstractVal::unknown()
        }
        HirExpr::Cast {
            expr: inner,
            ty,
            span,
        } => {
            let mut parsed = normalize_hir_type(ctx.language, parse_type(ctx.language, ty));
            if ctx.language == "cpp"
                && !parsed.is_pointer()
                && let Some(raw_cast) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && let Some(paren_pos) = raw_cast.find('(')
                && raw_cast[..paren_pos].contains('*')
            {
                parsed.pointer_depth = 1;
            }
            let mut v = eval_expr_with_type_hint(inner, Some(&parsed), env, ctx);
            let orig_wide = v.is_wide_str;
            let orig_buf_bytes = if matches!(ctx.language, "c" | "cpp")
                && parsed.is_pointer()
                && v.hir_type.as_ref().is_some_and(|t| {
                    t.is_array() && t.array_dims.first().and_then(|d| *d).is_some()
                }) {
                v.typestate.cap_bytes_upper().filter(|&b| b > 0)
            } else {
                None
            };
            if ctx.emit_findings
                && env.in_try_depth == 0
                && !matches!(ctx.language, "php" | "php_only")
            {
                check_numeric_truncation(&v, &parsed, *span, ctx);
            }
            apply_decl_type(ctx, Some(&parsed), Some(ty), Some(inner), &mut v);
            if let Some(buf_b) = orig_buf_bytes {
                let target_s = clean_type_name(ty);
                if ctx.summaries.structs.fields.contains_key(&target_s) {
                    v.cast_from_buf_bytes = Some(buf_b);
                    v.class_name = Some(target_s);
                }
            }
            if matches!(ctx.language, "c" | "cpp") {
                let raw_cast = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                    .unwrap_or("");
                if let Some((cast_ret, cast_params)) = parse_c_fn_ptr_cast_sig(ty, raw_cast) {
                    let target_ident = match inner.as_ref() {
                        HirExpr::Ident { name, .. } => Some(name.as_str()),
                        HirExpr::AddressOf { expr: a_inner, .. } => match a_inner.as_ref() {
                            HirExpr::Ident { name, .. } => Some(name.as_str()),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(tn) = target_ident {
                        if v.class_name.is_none() {
                            v.class_name = Some(tn.to_string());
                        }
                        v.fn_ptr_cast_sig = Some((cast_ret, cast_params));
                    }
                }
            }
            if matches!(ctx.language, "c" | "cpp")
                && let Some(w) = orig_wide
            {
                v.is_wide_str = Some(w);
                if parsed.is_pointer()
                    && parsed.kind == HirTypeKind::Char
                    && is_wide_char_type(&parsed) != w
                {
                    v.wide_narrow_mismatch = true;
                }
            }
            if matches!(
                parsed.kind,
                HirTypeKind::SignedInt(_)
                    | HirTypeKind::UnsignedInt(_)
                    | HirTypeKind::Float(_)
                    | HirTypeKind::Bool
            ) && !parsed.is_pointer()
                && !parsed.is_array()
            {
                if matches!(ctx.language, "php" | "php_only") {
                    if matches!(parsed.kind, HirTypeKind::SignedInt(_)) {
                        if ctx.emit_findings
                            && env.in_try_depth == 0
                            && v.parse_witness
                            && !v.checked_upper
                            && let Some(fc) = v.feasible_core
                            && (fc.hi > i32::MAX as i128 || fc.lo < i32::MIN as i128)
                            && matches!(
                                inner.as_ref(),
                                HirExpr::Binary {
                                    op: BinOp::Mul | BinOp::Add | BinOp::Sub,
                                    ..
                                }
                            )
                        {
                            ctx.findings.push(RawFinding {
                                layer: AnalysisLayer::Epistemic,
                                violation: ViolationKind::SignedIntOverflow,
                                rule_tag: "php_int_cast_arith_overflow".to_string(),
                                span: *span,
                                line_override: None,
                                message: format!(
                                    "PHP (int) cast on unguarded arithmetic over parsed external integer [{}, {}] overflows 32-bit range",
                                    fc.lo, fc.hi
                                ),
                            });
                        } else if !v.parse_witness
                            && v.str_val.as_const().is_none()
                            && v.str_val.provenance() == Provenance::FreshExt
                            && !v.str_val.passed_opaque_call()
                        {
                            v.parse_witness = true;
                            v.feasible_core =
                                Some(Interval::range(i32::MIN as i128, i32::MAX as i128));
                            v.checked_upper = false;
                            v.neg_witness = true;
                            v.maybe_zero_fallthrough = false;
                            v.checked_nonzero = true;
                        }
                    }
                    v.str_val = v
                        .str_val
                        .narrow_charset(CharSet::DIGIT)
                        .mark_passed_opaque_call();
                } else {
                    v.str_val = v.str_val.narrow_charset(CharSet::NUMERIC);
                }
            }
            v
        }
        HirExpr::Unary { op, operand, .. } => {
            let v = eval_expr(operand, env, ctx);
            let mut out = AbstractVal::unknown();
            match op {
                UnaryOp::Neg => {
                    out.num = v.num.neg_iv();
                    out.neg_witness = true;
                }
                UnaryOp::Plus => out.num = v.num,
                UnaryOp::Not => {
                    if let Some(n) = v.num.as_exact() {
                        out.num = DualInterval::exact(if n == 0 { 1 } else { 0 });
                    }
                }
                UnaryOp::BitNot => {
                    if let Some(n) = v.num.as_exact() {
                        out.num = DualInterval::exact(!n);
                    }
                }
            }
            out
        }
        HirExpr::Binary {
            op,
            left,
            right,
            span,
        } => eval_binary(*op, left, right, *span, type_hint, env, ctx),
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => match eval_cond_static(cond, env, ctx) {
            Some(true) => eval_expr(then_expr, env, ctx),
            Some(false) => eval_expr(else_expr, env, ctx),
            None => {
                let mut te = env.clone();
                let mut ee = env.clone();
                refine_env_by_cond(cond, true, &mut te, ctx);
                refine_env_by_cond(cond, false, &mut ee, ctx);
                let tv = eval_expr(then_expr, &mut te, ctx);
                let ev = eval_expr(else_expr, &mut ee, ctx);
                let mut joined = tv.join(&ev);
                let cond_is_dynamic_call = matches!(cond.as_ref(), HirExpr::Call { .. })
                    || matches!(
                        cond.as_ref(),
                        HirExpr::Unary {
                            op: UnaryOp::Not,
                            operand,
                            ..
                        } if matches!(operand.as_ref(), HirExpr::Call { .. })
                    );
                if matches!(
                    ctx.language,
                    "java" | "csharp" | "javascript" | "typescript"
                ) && cond_is_dynamic_call
                    && (is_typed_null_lit(else_expr) != is_typed_null_lit(then_expr))
                {
                    joined.maybe_null_lookup = true;
                    joined.checked_nonnull = false;
                }
                joined
            }
        },
        HirExpr::Template { parts, .. } => {
            let mut acc = StringTemplate::Const(String::new());
            let mut any_local_fresh = false;
            for part in parts {
                match part {
                    HirTemplatePart::Literal(s) => {
                        acc = acc.concat(&StringTemplate::Const(s.clone()));
                    }
                    HirTemplatePart::Expr(e) => {
                        let ev = eval_expr(e, env, ctx);
                        any_local_fresh |= ev.is_local_fresh_ext;
                        acc = acc.concat(&ev.str_val);
                    }
                }
            }
            let mut out = AbstractVal::unknown();
            out.str_val = acc;
            out.is_local_fresh_ext = any_local_fresh;
            out
        }
        HirExpr::List { elements, .. } => {
            let mut elems_vals = Vec::with_capacity(elements.len());
            for el in elements {
                elems_vals.push(eval_expr(el, env, ctx));
            }
            if ctx.emit_findings && elems_vals.len() >= 3 {
                let is_sh = elems_vals[0].str_val.any_const_matches(is_shell_vector_bin)
                    && elems_vals[1]
                        .str_val
                        .any_const_matches(is_shell_vector_flag);
                if is_sh
                    && !elems_vals[2].opaque_guarded
                    && (!elems_vals[2].str_val.iter_templates().is_empty()
                        || matches!(ctx.language, "c" | "cpp")
                        || elems_vals[2].str_val.is_direct_raw()
                        || elems_vals[2].is_local_fresh_ext)
                {
                    check_shell_template_breakout(
                        ctx.language,
                        &elems_vals[2].str_val,
                        true,
                        expr.span(),
                        ctx.findings,
                    );
                }
            }
            // Rust 2-tuple HTTP header pair (`(http::header::LOCATION, data.as_str())`): RFC 9110 §10.2.2.
            if ctx.language == "rust"
                && ctx.emit_findings
                && elements.len() == 2
                && !env.host_allowlist_guarded
                && !elems_vals[1].str_val.passed_opaque_call()
                && (elems_vals[1].str_val.is_direct_raw() || elems_vals[1].is_local_fresh_ext)
            {
                let leaf_hdr = match &elements[0] {
                    HirExpr::Field { field, .. } => Some(field.as_str()),
                    HirExpr::Ident { name, .. } => Some(name.rsplit("::").next().unwrap_or(name)),
                    _ => None,
                };
                if let Some(hk) = leaf_hdr
                    && is_rfc9110_location_header(hk)
                {
                    check_http_header_key_value(hk, &elems_vals[1], expr.span(), ctx.findings);
                }
            }
            let mut out = AbstractVal::unknown();
            out.typestate = Typestate::Live {
                cap_bytes: None,
                // ISO C++11 [dcl.init.list]: empty `{}` value-initializes structs/scalars, not a 0-capacity array.
                cap_elems: if matches!(ctx.language, "c" | "cpp") && elements.is_empty() {
                    None
                } else {
                    Some(DualInterval::exact(elements.len() as i128))
                },
                elem_size: None,
                is_stack: true,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            };
            out.list_elems = elems_vals.clone();
            if ctx.language == "python" && elems_vals.is_empty() {
                out.wadler_fresh = true;
            }
            for (i, ev) in elems_vals.into_iter().enumerate() {
                out.map_entries.insert(i.to_string(), Box::new(ev));
            }
            out
        }
        HirExpr::Map { entries, span } => {
            let mut out = AbstractVal::unknown();
            for (k_opt, v_expr) in entries {
                let vv = eval_expr(v_expr, env, ctx);
                if let Some(ke) = k_opt {
                    let key_owned: Option<String> = match ke {
                        HirExpr::Ident { name, .. }
                            if matches!(
                                ctx.language,
                                "javascript" | "typescript" | "rust" | "ruby" | "go"
                            ) =>
                        {
                            if ctx.language == "go" {
                                env.vars
                                    .get(name)
                                    .and_then(|v| v.str_val.as_const())
                                    .map(str::to_string)
                                    .or_else(|| Some(name.clone()))
                            } else {
                                Some(name.trim_start_matches(':').to_string())
                            }
                        }
                        HirExpr::Raw { text, .. }
                            if matches!(
                                ctx.language,
                                "javascript" | "typescript" | "rust" | "ruby" | "go"
                            ) =>
                        {
                            let clean = text.trim().trim_matches([':', '"', '\'']);
                            (!clean.is_empty()).then(|| clean.to_string())
                        }
                        _ => eval_expr(ke, env, ctx)
                            .str_val
                            .as_const()
                            .map(|s| s.trim_start_matches(':').to_string()),
                    };
                    if let Some(ks) = key_owned {
                        if ctx.emit_findings {
                            // ECMA-262 §13.2.5 shorthand property `{ location }` (`ke.span() == v_expr.span()`)
                            // is a JS/TS data object property, never an HTTP response header map (`{ Location: url }`).
                            let is_js_shorthand =
                                matches!(ctx.language, "javascript" | "typescript")
                                    && ke.span() == v_expr.span();
                            if ctx.language != "rust"
                                && !(ctx.language == "go" && matches!(ke, HirExpr::Ident { .. }))
                                && !is_js_shorthand
                                && !env.host_allowlist_guarded
                                && vv.str_val.is_direct_raw()
                            {
                                check_http_header_key_value(&ks, &vv, ke.span(), ctx.findings);
                            }
                            check_ldap_filter_breakout(&vv.str_val, v_expr.span(), ctx.findings);
                            check_xpath_predicate_breakout(
                                &vv.str_val,
                                v_expr.span(),
                                ctx.findings,
                            );
                        }
                        if ctx.language == "go" && matches!(ke, HirExpr::Lit { .. }) {
                            out.list_elems.push(vv.clone());
                        }
                        out.map_entries.insert(ks, Box::new(vv));
                    }
                } else if !vv.map_entries.is_empty() {
                    out.map_entries.extend(vv.map_entries);
                } else {
                    out.list_elems.push(vv);
                }
            }
            if ctx.language == "go" && ctx.emit_findings && out.list_elems.len() >= 3 {
                check_list_shell_vector(ctx.language, &out.list_elems, *span, ctx.findings);
            }
            if matches!(ctx.language, "javascript" | "typescript" | "ruby" | "go")
                && let Some(raw_map) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && raw_map.contains('{')
            {
                for (rk, rv) in extract_rfc6265_brace_keys(raw_map) {
                    out.map_entries
                        .entry(rk)
                        .or_insert_with(|| Box::new(AbstractVal::exact_int(rv)));
                }
            }
            out
        }
        HirExpr::Call {
            callee,
            args,
            is_new,
            optional,
            span,
        } => eval_call(
            CallParts {
                callee,
                args,
                is_new: *is_new,
                optional: *optional,
                is_void_stmt: false,
                span: *span,
            },
            type_hint,
            env,
            ctx,
        ),
        HirExpr::AssignExpr {
            target,
            op,
            value,
            span,
        } => {
            let raw = ctx
                .graph_file
                .source
                .get(span.start as usize..span.end as usize)
                .unwrap_or("")
                .trim();
            let is_postfix = raw.ends_with("++") || raw.ends_with("--");
            let old_val = if is_postfix && let HirTarget::Ident(n) = target {
                env.vars.get(n).cloned()
            } else {
                None
            };
            exec_assign(target, *op, value, *span, env, ctx);
            if let Some(ov) = old_val {
                return ov;
            }
            match target {
                HirTarget::Ident(n) => env.vars.get(n).cloned().unwrap_or_default(),
                _ => AbstractVal::unknown(),
            }
        }
        HirExpr::Comma { exprs, .. } => {
            let mut last = AbstractVal::unknown();
            for e in exprs {
                last = eval_expr(e, env, ctx);
            }
            last
        }
        HirExpr::Await { expr: inner, .. } => eval_expr(inner, env, ctx),
        HirExpr::Slice {
            base, start, end, ..
        } => {
            let bv = eval_expr(base, env, ctx);
            let s_idx = start
                .as_deref()
                .and_then(|e| eval_pure_const_num(e, env, ctx.macros, ctx.language));
            let e_idx = end
                .as_deref()
                .and_then(|e| eval_pure_const_num(e, env, ctx.macros, ctx.language));
            if let Some(s) = bv.str_val.as_const() {
                let chars: Vec<char> = s.chars().collect();
                let len = chars.len() as i128;
                let lo = match s_idx {
                    Some(v) if v < 0 => (len + v).clamp(0, len) as usize,
                    Some(v) => v.clamp(0, len) as usize,
                    None => 0,
                };
                let hi = match e_idx {
                    Some(v) if v < 0 => (len + v).clamp(0, len) as usize,
                    Some(v) => v.clamp(0, len) as usize,
                    None => chars.len(),
                };
                if lo <= hi {
                    return AbstractVal::const_str(chars[lo..hi].iter().collect());
                }
                return AbstractVal::const_str(String::new());
            }
            let tpl_slices = bv.str_val.iter_templates();
            if !tpl_slices.is_empty()
                && s_idx.unwrap_or(0) >= 0
                && let Some(hi) = e_idx
                && hi >= 0
            {
                let lo = s_idx.unwrap_or(0) as usize;
                let hi_u = hi as usize;
                if lo <= hi_u {
                    let mut common: Option<String> = None;
                    let mut all_ok = true;
                    for segs in &tpl_slices {
                        if let Some(crate::domain::TemplateSeg::Lit(first_lit)) = segs.first()
                            && hi_u <= first_lit.chars().count()
                        {
                            let sliced: String =
                                first_lit.chars().skip(lo).take(hi_u - lo).collect();
                            match &common {
                                None => common = Some(sliced),
                                Some(prev) if prev == &sliced => {}
                                Some(_) => {
                                    all_ok = false;
                                    break;
                                }
                            }
                        } else {
                            all_ok = false;
                            break;
                        }
                    }
                    if all_ok && let Some(s) = common {
                        return AbstractVal::const_str(s);
                    }
                }
            }
            bv
        }
        HirExpr::Closure {
            params, body, span, ..
        } => {
            let mut closure_ret: Option<AbstractVal> = None;
            let mut eff_param_count = params.len();
            if !body.is_empty() && ctx.expr_depth < MAX_EXPR_DEPTH / 2 {
                let mut inner_env = env.clone();
                // Captured outer variables initialized to `null` (e.g. `let sub = null; onEvent(() => sub.retry)`)
                // may be assigned before the callback executes asynchronously.
                for v in inner_env.vars.values_mut() {
                    if v.typestate == Typestate::Null {
                        v.typestate = Typestate::Unknown;
                    }
                    v.go_zero_nil_ptr = false;
                }
                inner_env.reachable = true;
                inner_env.guard_worlds.clear();
                inner_env.local_vars.clear();
                inner_env.ref_params.clear();
                inner_env.local_nullable_vars.clear();
                inner_env.derefed_before_null_check.clear();
                inner_env.go_err_pairs.clear();
                inner_env.go_err_active_nonnull.clear();
                let mut untyped_single_js_param: Option<String> = None;
                if params.is_empty() {
                    let recovered = recover_closure_header_params(
                        ctx.language,
                        &ctx.graph_file.source,
                        *span,
                        body[0].span(),
                    );
                    eff_param_count = recovered.len();
                    let all_untyped = recovered.iter().all(|(_, pt)| pt.is_none());
                    if matches!(ctx.language, "typescript" | "javascript") && all_untyped {
                        // Untyped recovered JS/TS callback params (e.g. `new Promise((resolve) => ...)` or `.then((content) => ...)`):
                        // seed the callback parameter as `Unknown` (NEVER `EntryParam`) during the emitting pass so captured
                        // outer tainted variables fire Tier-1 wire oracles at 0 FP on callback params, then summarize 1-arg
                        // helper closures separately with `emit_findings: false`!
                        for (pname, _) in &recovered {
                            inner_env.vars.insert(pname.clone(), AbstractVal::unknown());
                        }
                        if recovered.len() == 1 {
                            untyped_single_js_param = Some(recovered[0].0.clone());
                        }
                    } else {
                        for (pname, pty_str) in recovered {
                            let ty = pty_str.as_deref().map(|t| parse_type(ctx.language, t));
                            inner_env.vars.insert(pname, AbstractVal::entry_param(ty));
                        }
                    }
                } else if ctx.language == "rust"
                    && params.len() >= 2
                    && params.iter().all(|p| p.ty.is_none())
                {
                    let recovered = recover_closure_header_params(
                        ctx.language,
                        &ctx.graph_file.source,
                        *span,
                        body[0].span(),
                    );
                    if !recovered.is_empty() && recovered.len() < params.len() {
                        eff_param_count = recovered.len();
                        for (pname, pty_str) in recovered {
                            let ty = pty_str.as_deref().map(|t| parse_type(ctx.language, t));
                            inner_env.vars.insert(pname, AbstractVal::entry_param(ty));
                        }
                    } else {
                        for p in params {
                            let ty = p.parsed_type(ctx.language);
                            inner_env
                                .vars
                                .insert(p.name.clone(), AbstractVal::entry_param(ty));
                        }
                    }
                } else {
                    for p in params {
                        let ty = p.parsed_type(ctx.language);
                        if !is_receiver_ident(&p.name) && ty.as_ref().is_some_and(|t| t.is_nullable)
                        {
                            inner_env.local_nullable_vars.insert(p.name.clone());
                        }
                        inner_env
                            .vars
                            .insert(p.name.clone(), AbstractVal::entry_param(ty));
                    }
                }
                let mut ret_vals = Vec::new();
                let summary_base_env = untyped_single_js_param.as_ref().map(|_| inner_env.clone());
                {
                    let mut sub_ctx = AnalyzeContext {
                        language: ctx.language,
                        graph_file: ctx.graph_file,
                        macros: ctx.macros,
                        headers: ctx.headers,
                        summaries: ctx.summaries,
                        findings: ctx.findings,
                        return_vals: Some(&mut ret_vals),
                        emit_findings: ctx.emit_findings,
                        strict_oom: ctx.strict_oom,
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
                        && eff_param_count <= 1
                        && let Some(HirStmt::Expr { expr: tail, .. }) = body.last()
                    {
                        sub_ctx.emit_findings = false;
                        let tv = eval_expr(tail, &mut inner_env, &mut sub_ctx);
                        if let Some(rvs) = sub_ctx.return_vals.as_deref_mut() {
                            rvs.push(tv);
                        }
                    }
                }
                if let (Some(p0), Some(mut sum_env)) = (untyped_single_js_param, summary_base_env) {
                    sum_env.vars.insert(p0, AbstractVal::entry_param(None));
                    let mut sum_rets = Vec::new();
                    let mut dummy_findings = Vec::new();
                    let mut sum_ctx = AnalyzeContext {
                        language: ctx.language,
                        graph_file: ctx.graph_file,
                        macros: ctx.macros,
                        headers: ctx.headers,
                        summaries: ctx.summaries,
                        findings: &mut dummy_findings,
                        return_vals: Some(&mut sum_rets),
                        emit_findings: false,
                        strict_oom: ctx.strict_oom,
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
                    exec_stmts(body, &mut sum_env, &mut sum_ctx);
                    if sum_ctx
                        .return_vals
                        .as_deref()
                        .is_some_and(|rvs| rvs.is_empty())
                        && let Some(HirStmt::Expr { expr: tail, .. }) = body.last()
                    {
                        let tv = eval_expr(tail, &mut sum_env, &mut sum_ctx);
                        if let Some(rvs) = sum_ctx.return_vals.as_deref_mut() {
                            rvs.push(tv);
                        }
                    }
                    if !sum_rets.is_empty() {
                        ret_vals = sum_rets;
                    }
                }
                if eff_param_count <= 1 && !ret_vals.is_empty() {
                    let mut joined = ret_vals[0].clone();
                    for rv in &ret_vals[1..] {
                        joined = joined.join(rv);
                    }
                    closure_ret = Some(joined);
                }
            }
            let mut out = AbstractVal::unknown();
            if ctx.language == "ruby" && params.is_empty() {
                // Ruby `{ key: val, ... }` hash literal lowers as a 0-param block of `key(:(val))` statements.
                for st in body {
                    if let HirStmt::Expr {
                        expr:
                            HirExpr::Call {
                                callee,
                                args: kargs,
                                ..
                            },
                        ..
                    } = st
                        && let HirExpr::Ident { name: kname, .. } = callee.as_ref()
                        && kargs.len() == 1
                        && let HirExpr::Call {
                            callee: colon_c,
                            args: vargs,
                            ..
                        } = &kargs[0].value
                        && let HirExpr::Ident { name: col, .. } = colon_c.as_ref()
                        && col == ":"
                        && vargs.len() == 1
                    {
                        let vv = eval_expr(&vargs[0].value, env, ctx);
                        out.map_entries.insert(kname.clone(), Box::new(vv.clone()));
                        out.map_entries.insert(format!(":{kname}"), Box::new(vv));
                    }
                }
            }
            if let Some(cr) = closure_ret {
                let key = if eff_param_count == 0 { "@c" } else { "@c1" };
                out.map_entries.insert(key.to_string(), Box::new(cr));
            }
            out
        }
        HirExpr::Raw { text, .. } => {
            let tr = text.trim();
            // Ruby symbol literal (`:nfc`, `:utf_8`): treat as short constant string token.
            if ctx.language == "ruby"
                && tr.len() >= 2
                && tr.starts_with(':')
                && tr[1..]
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                return AbstractVal::const_str(tr.to_string());
            }
            if let Some((b, f)) = tr.split_once('.')
                && let Some((lim_val, bits, is_u)) =
                    parse_polyglot_int_limit(ctx.language, b.trim(), f.trim())
            {
                let mut av = AbstractVal::exact_int(lim_val);
                av.from_limit_const = true;
                av.is_unsigned = is_u;
                if !is_u {
                    av.signed_bits = Some(bits);
                }
                av.is_64bit = bits >= 64;
                if lim_val > 0 {
                    av.may_hit_type_max = true;
                } else if lim_val < 0 || (is_u && lim_val == 0) {
                    av.may_hit_type_min = true;
                }
                return av;
            }
            if let Some(fv) = parse_suffixed_float_literal(tr) {
                let mut av = AbstractVal::unknown();
                av.float_const = Some(fv);
                if fv == 0.0 {
                    av.is_exact_zero_float = true;
                    av.num = DualInterval::exact(0);
                }
                av.exceeds_f32_max = fv.is_infinite() || fv.abs() > f32::MAX as f64;
                av.exceeds_i64_max = fv.is_infinite() || fv.abs() > i64::MAX as f64;
                return av;
            }
            AbstractVal::unknown()
        }
        HirExpr::Range { .. } => AbstractVal::unknown(),
    }
}

fn eval_literal_with_span(
    lit: &HirLiteral,
    span: Span,
    source: &str,
    ctx_emit: bool,
    findings: &mut Vec<RawFinding>,
) -> AbstractVal {
    let mut a = eval_literal(lit);
    match lit {
        HirLiteral::Int(n) => {
            let raw = source
                .get(span.start as usize..span.end as usize)
                .unwrap_or("");
            if raw.bytes().any(|b| matches!(b, b'u' | b'U')) {
                a.is_unsigned = true;
            }
            if raw.bytes().any(|b| matches!(b, b'l' | b'L'))
                || *n > i32::MAX as i64
                || *n < i32::MIN as i64
            {
                a.is_64bit = true;
            }
        }
        HirLiteral::Float(f) => {
            if *f == 0.0 {
                a.is_exact_zero_float = true;
                a.num = DualInterval::exact(0);
            }
        }
        HirLiteral::Str(s) => {
            // ISO C11 §6.4.4.4 & §6.4.5: character constants (`'a'`, `'\0'`, `L'\0'`) and wide vs narrow strings (`L"..."` vs `"..."`).
            let raw = source
                .get(span.start as usize..span.end as usize)
                .unwrap_or("");
            let char_raw = raw.strip_prefix('L').unwrap_or(raw);
            if char_raw.starts_with('\'') && char_raw.ends_with('\'') {
                if s == "\0" || s == "\\0" {
                    a.num = DualInterval::exact(0);
                } else if s.chars().count() == 1
                    && let Some(ch) = s.chars().next()
                {
                    a.num = DualInterval::exact(ch as i128);
                }
            } else if raw.starts_with("L\"") {
                a.is_wide_str = Some(true);
            } else if raw.starts_with('"') {
                a.is_wide_str = Some(false);
            }
            if ctx_emit {
                check_pem_private_key_literal(s, span, findings);
            }
        }
        _ => {}
    }
    a
}

pub(crate) fn eval_literal(lit: &HirLiteral) -> AbstractVal {
    match lit {
        HirLiteral::Int(n) => AbstractVal::exact_int(*n as i128),
        HirLiteral::Float(f) => {
            let mut a = AbstractVal::unknown();
            a.float_const = Some(*f);
            if *f == 0.0 {
                a.is_exact_zero_float = true;
                a.num = DualInterval::exact(0);
            }
            a.str_val = StringTemplate::Const(f.to_string());
            a
        }
        HirLiteral::Bool(b) => AbstractVal::exact_int(if *b { 1 } else { 0 }),
        HirLiteral::Null => AbstractVal::null_ptr(),
        HirLiteral::Str(s) => AbstractVal::const_str(s.clone()),
        HirLiteral::Regex { pattern, .. } => AbstractVal::const_str(pattern.clone()),
    }
}

fn eval_ident(name: &str, span: Span, env: &mut Env, ctx: &mut AnalyzeContext<'_>) -> AbstractVal {
    if ctx.language == "ruby"
        && name.len() >= 2
        && name.starts_with(':')
        && name[1..]
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return AbstractVal::const_str(name.to_string());
    }
    if let Some(v) = env.vars.get(name).cloned() {
        if let Some(ref alias_target) = v.ref_alias_of
            && let Some(target_v) = env.vars.get(alias_target).cloned()
        {
            return target_v;
        }
        // Strict Closed-Function C `uninit_read` Gate!
        let is_cpp_ref_bind_line = ctx.language == "cpp"
            && line_slice_at(&ctx.graph_file.source, span.start as usize)
                .is_some_and(|ln| is_cpp_ref_alias_binding_for(ln, name));
        if ctx.emit_findings
            && !is_cpp_ref_bind_line
            && !env.suppress_uninit
            && !env.addr_or_cond_assigned.contains(name)
            && matches!(ctx.language, "c" | "cpp")
            && !v.hir_type.as_ref().is_some_and(|t| t.is_array())
        {
            if v.typestate == Typestate::Uninit && !env.written_in_any_branch.contains(name) {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::UninitRead,
                    rule_tag: "uninit_read".to_string(),
                    span,
                    line_override: None,
                    message: format!("Layer A must-bug: reading uninitialized variable `{name}`"),
                });
            } else if !env.in_conditional_branch
                && env.loop_depth == 0
                && v.may_be_uninit_missing_else
                && env.single_if_chain_written.contains(name)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::UninitRead,
                    rule_tag: "uninit_read_missing_else".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A CWE-457: variable `{name}` left uninitialized by missing `else` branch"
                    ),
                });
            }
        }
        return v;
    }
    if let Some(mv) = ctx.macros.lookup(name) {
        return match mv {
            MacroVal::Int {
                val,
                is_unsigned,
                is_64bit,
            } => {
                let mut a = AbstractVal::exact_int(val);
                a.is_unsigned = is_unsigned;
                a.is_64bit = is_64bit;
                if parse_c_limit_const(name).is_some() {
                    a.from_limit_const = true;
                    if val > 0 {
                        a.may_hit_type_max = true;
                    } else if val < 0 || (is_unsigned && val == 0) {
                        a.may_hit_type_min = true;
                    }
                }
                a
            }
            MacroVal::Str(s) => {
                let mut a = AbstractVal::const_str(s);
                a.is_wide_str = Some(false);
                a
            }
            MacroVal::WideStr(s) => {
                let mut a = AbstractVal::const_str(s);
                a.is_wide_str = Some(true);
                a
            }
            MacroVal::Ident(target) => {
                if let Some(v) = env.vars.get(&target) {
                    v.clone()
                } else if is_null_ident(&target) {
                    AbstractVal::null_ptr()
                } else {
                    AbstractVal::unknown()
                }
            }
        };
    }
    if ctx.file_fns.contains_key(name)
        || ctx
            .summaries
            .lookup_in_file(ctx.graph_file.file_id, None, name)
            .is_some()
    {
        let mut a = AbstractVal::unknown();
        a.class_name = Some(name.to_string());
        return a;
    }
    if is_null_ident(name) {
        return AbstractVal::null_ptr();
    }
    // C# `predefined_type.MaxValue` / `MinValue` (e.g. `byte.MaxValue`, `float.MaxValue`) lowered as `Ident("MaxValue")`.
    if ctx.language == "csharp"
        && let Some(raw) = ctx
            .graph_file
            .source
            .get(span.start as usize..span.end as usize)
        && let Some((b, f)) = raw.trim().split_once('.')
    {
        if let Some((lim_val, bits, is_u)) =
            parse_polyglot_int_limit(ctx.language, b.trim(), f.trim())
        {
            let mut av = AbstractVal::exact_int(lim_val);
            av.from_limit_const = true;
            av.is_unsigned = is_u;
            if !is_u {
                av.signed_bits = Some(bits);
            }
            av.is_64bit = bits >= 64;
            if lim_val > 0 {
                av.may_hit_type_max = true;
            } else if lim_val < 0 || (is_u && lim_val == 0) {
                av.may_hit_type_min = true;
            }
            return av;
        }
        if let Some((fval, bits)) = parse_polyglot_float_limit(ctx.language, b.trim(), f.trim()) {
            let mut av = AbstractVal::unknown();
            av.float_const = Some(fval);
            av.exceeds_f32_max = fval.is_infinite() || fval.abs() > f32::MAX as f64;
            av.is_64bit = bits >= 64;
            let mut ft = parse_type(ctx.language, b.trim());
            ft.kind = HirTypeKind::Float(bits);
            av.hir_type = Some(ft);
            return av;
        }
    }
    // Rust compound `if ... { ... } else { ... }` expression lowered as multi-token `Ident`.
    if ctx.language == "rust"
        && name.contains('{')
        && name.contains('}')
        && ctx.expr_depth < MAX_EXPR_DEPTH / 2
        && let Some(ev) = eval_rust_compound_if_ident(name, env, ctx)
    {
        return ev;
    }
    // PHP language-specification superglobals (`$_GET`, `$_POST`, `$_REQUEST`, `$_COOKIE`, `$_SERVER`, `$_FILES`).
    if matches!(ctx.language, "php" | "php_only") && is_php_superglobal(name) {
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
    // ALL_CAPS module constants are never DirectRaw external inputs.
    AbstractVal::unknown()
}

fn eval_binary(
    op: BinOp,
    left: &HirExpr,
    right: &HirExpr,
    span: Span,
    type_hint: Option<&HirType>,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> AbstractVal {
    if matches!(op, BinOp::And) {
        let lv = eval_expr(left, env, ctx);
        let mut rhs_env = env.clone();
        refine_env_by_cond(left, true, &mut rhs_env, ctx);
        let rv = if rhs_env.reachable {
            eval_expr(right, &mut rhs_env, ctx)
        } else {
            AbstractVal::exact_int(0)
        };
        let mut out = AbstractVal::unknown();
        if let (Some(a), Some(b)) = (lv.num.as_exact(), rv.num.as_exact()) {
            out.num = DualInterval::exact(if a != 0 && b != 0 { 1 } else { 0 });
        }
        // JS/TS/Python/Ruby truthy guard-and-select (`req.files && req.files[0].originalname`):
        // preserves RHS external string provenance across `&&` short-circuit selection.
        if matches!(
            ctx.language,
            "javascript" | "typescript" | "python" | "ruby"
        ) && rv.str_val.is_sql_ldap_xpath_raw()
        {
            out.str_val = rv.str_val;
            out.is_local_fresh_ext = rv.is_local_fresh_ext;
        }
        return out;
    }
    if matches!(op, BinOp::Or | BinOp::NullCoalesce) {
        let lv = eval_expr(left, env, ctx);
        let mut rhs_env = env.clone();
        if matches!(op, BinOp::Or) {
            refine_env_by_cond(left, false, &mut rhs_env, ctx);
        }
        let rv = if rhs_env.reachable {
            eval_expr(right, &mut rhs_env, ctx)
        } else {
            AbstractVal::exact_int(1)
        };
        let mut out = AbstractVal::unknown();
        if matches!(op, BinOp::Or)
            && let (Some(a), Some(b)) = (lv.num.as_exact(), rv.num.as_exact())
        {
            out.num = DualInterval::exact(if a != 0 || b != 0 { 1 } else { 0 });
        }
        // Fallback to a concrete non-zero numeric literal (`x or 1`, `x || 1`, `x ?? 1`):
        // the expression can never evaluate to `0` (discharges CWE-369 division by zero).
        if rv.num.as_exact().is_some_and(|n| n != 0)
            || (matches!(op, BinOp::Or) && lv.num.as_exact().is_some_and(|n| n != 0))
        {
            out.checked_nonzero = true;
            out.maybe_zero_fallthrough = false;
            out.is_exact_zero_float = false;
        }
        // Preserve `DirectRaw`/`FreshExt` provenance across default-fallback operators (`req.query.x || ""`, `x or b'{}'`, `x ?? ""`).
        let rhs_is_empty_fallback = rv
            .str_val
            .as_const()
            .is_some_and(|s| s.is_empty() || s == "{}" || s == "[]")
            || rv.typestate == Typestate::Null
            || matches!(
                right,
                HirExpr::Map { entries, .. } if entries.is_empty()
            )
            || matches!(
                right,
                HirExpr::List { elements, .. } if elements.is_empty()
            );
        if lv.str_val.is_sql_ldap_xpath_raw() && rhs_is_empty_fallback {
            out.str_val = lv.str_val.clone();
            out.is_local_fresh_ext = lv.is_local_fresh_ext;
        } else if lv.str_val.is_sql_ldap_xpath_raw() || rv.str_val.is_sql_ldap_xpath_raw() {
            out.str_val = lv.str_val.join(&rv.str_val);
            out.is_local_fresh_ext = lv.is_local_fresh_ext || rv.is_local_fresh_ext;
        }
        return out;
    }

    let lv = eval_expr(left, env, ctx);
    let rv = eval_expr(right, env, ctx);

    // Distinct-base pointer subtraction UB (`buf2 - buf1` in C/C++).
    if matches!(op, BinOp::Sub)
        && matches!(ctx.language, "c" | "cpp")
        && let (Some(id1), Some(id2)) = (lv.alloc_id, rv.alloc_id)
        && id1 != id2
        && (lv.is_pointer
            || matches!(
                lv.typestate,
                Typestate::Live {
                    cap_elems: Some(_),
                    ..
                }
            ))
        && (rv.is_pointer
            || matches!(
                rv.typestate,
                Typestate::Live {
                    cap_elems: Some(_),
                    ..
                }
            ))
    {
        if ctx.emit_findings {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::PointerSubtractionUb,
                rule_tag: "distinct_base_ptr_sub".to_string(),
                span,
                line_override: None,
                message: "Layer A: subtraction of pointers into distinct allocations is undefined behavior".to_string(),
            });
        }
        return AbstractVal::unknown();
    }

    let is_cpp_str_add = ctx.language == "cpp"
        && matches!(op, BinOp::Add)
        && (lv.str_val.as_const().is_some()
            || !lv.str_val.iter_templates().is_empty()
            || lv.str_val.provenance().is_external())
        && (rv.str_val.as_const().is_some()
            || !rv.str_val.iter_templates().is_empty()
            || rv.str_val.provenance().is_external());
    if !is_cpp_str_add
        && matches!(op, BinOp::Add | BinOp::Sub)
        && matches!(ctx.language, "c" | "cpp")
        && lv.is_pointer
        && matches!(lv.typestate, Typestate::Freed | Typestate::Null)
    {
        let mut out = AbstractVal::unknown();
        out.is_pointer = true;
        out.typestate = lv.typestate.clone();
        return out;
    }
    if !is_cpp_str_add
        && matches!(op, BinOp::Add | BinOp::Sub)
        && let Typestate::Live {
            cap_bytes,
            cap_elems,
            elem_size,
            is_stack,
            pointee_var,
            offset_elems,
        } = &lv.typestate
        && (lv.is_pointer || cap_elems.is_some())
        && matches!(ctx.language, "c" | "cpp")
    {
        let new_off = if matches!(op, BinOp::Add) {
            offset_elems.add_iv(rv.num)
        } else {
            offset_elems.sub_iv(rv.num)
        };
        let mut out = lv.clone();
        out.is_pointer = true;
        out.parse_witness = rv.parse_witness;
        out.feasible_core = rv.feasible_core.map(|fc| {
            let base_off = offset_elems.must.unwrap_or(Interval::exact(0));
            if matches!(op, BinOp::Add) {
                base_off.add_iv(fc)
            } else {
                base_off.sub_iv(fc)
            }
        });
        out.typestate = Typestate::Live {
            cap_bytes: *cap_bytes,
            cap_elems: *cap_elems,
            elem_size: *elem_size,
            is_stack: *is_stack,
            pointee_var: pointee_var.clone(),
            offset_elems: new_off,
        };
        out.has_neg_ptr_offset = new_off.must.is_some_and(|m| m.lo < 0);
        return out;
    }

    // Python `%` string formatting with scalar, tuple `(a, b)`, OR dict `{'k': v}`.
    if matches!(op, BinOp::Mod)
        && matches!(ctx.language, "python" | "ruby")
        && let Some(fmt) = lv.str_val.as_const()
    {
        let tpl_opt = if !rv.map_entries.is_empty() && fmt.contains("%(") {
            apply_format_dict(fmt, &rv.map_entries)
        } else if !rv.list_elems.is_empty() {
            apply_format_template(fmt, &rv.list_elems)
        } else {
            apply_format_template(fmt, std::slice::from_ref(&rv))
        };
        if let Some(tpl) = tpl_opt {
            let mut out = AbstractVal::unknown();
            out.str_val = tpl;
            out.is_local_fresh_ext = rv.is_local_fresh_ext
                || rv.list_elems.iter().any(|e| e.is_local_fresh_ext)
                || rv.map_entries.values().any(|e| e.is_local_fresh_ext);
            return out;
        }
    }

    let mut out = AbstractVal::unknown();
    out.is_unsigned = lv.is_unsigned || rv.is_unsigned;
    out.is_64bit = lv.is_64bit || rv.is_64bit;
    out.signed_bits = match (lv.signed_bits, rv.signed_bits) {
        (Some(a), Some(b)) => Some(a.max(b)),
        (Some(a), None) | (None, Some(a)) => Some(a),
        (None, None) => None,
    };
    let any_witness = lv.parse_witness || rv.parse_witness;
    let c_unsigned_max_exact = matches!(ctx.language, "c" | "cpp")
        && (lv.is_unsigned || rv.is_unsigned)
        && (lv.num.as_exact() == Some(u32::MAX as i128)
            || rv.num.as_exact() == Some(u32::MAX as i128)
            || lv.num.as_exact() == Some(u64::MAX as i128)
            || rv.num.as_exact() == Some(u64::MAX as i128)
            || lv.may_hit_type_max
            || rv.may_hit_type_max
            || lv.may_hit_type_min
            || (matches!(op, BinOp::Sub)
                && matches!(left, HirExpr::Ident { .. })
                && lv.num.as_exact() == Some(0)
                && rv.num.must.is_some_and(|m| m.lo >= 1)));
    let hint_suppresses_i32 = ctx.language != "csharp"
        && !any_witness
        && !c_unsigned_max_exact
        && type_hint
            .is_some_and(|t| t.is_signed_int() == Some(false) || raw_ty_is_unsigned(&t.raw));
    let target_signed_bits = type_hint.and_then(|t| {
        if t.is_signed_int() == Some(true) {
            t.bit_width()
        } else if t.kind == HirTypeKind::Char && !t.is_pointer() && !t.is_array() {
            Some(8)
        } else {
            None
        }
    });
    let l_fc = lv.feasible_core.or(lv.num.must);
    let r_fc = rv.feasible_core.or(rv.num.must);
    match op {
        BinOp::Add => {
            out.num = lv.num.add_iv(rv.num);
            out.from_limit_const = lv.from_limit_const || rv.from_limit_const;
            if matches!(ctx.language, "c" | "cpp")
                && lv.str_source_var.is_some()
                && rv.num.as_exact().is_some_and(|k| k >= 0)
            {
                out.str_source_var = lv.str_source_var.clone();
                out.checked_upper = lv.checked_upper;
            }
            if (lv.checked_upper
                && rv
                    .num
                    .as_exact()
                    .is_some_and(|k| (0..=1_000_000).contains(&k)))
                || (rv.checked_upper
                    && lv
                        .num
                        .as_exact()
                        .is_some_and(|k| (0..=1_000_000).contains(&k)))
                || (lv.checked_upper && rv.checked_upper)
            {
                out.checked_upper = true;
            }
            if lv.float_const.is_some() || rv.float_const.is_some() {
                let lf = lv
                    .float_const
                    .or_else(|| lv.num.as_exact().map(|n| n as f64));
                let rf = rv
                    .float_const
                    .or_else(|| rv.num.as_exact().map(|n| n as f64));
                if let (Some(a), Some(b)) = (lf, rf) {
                    let sum = a + b;
                    out.float_const = Some(sum);
                    if sum.is_infinite()
                        || sum.abs() > f32::MAX as f64
                        || (a >= f32::MAX as f64 && b > 0.0)
                        || (b >= f32::MAX as f64 && a > 0.0)
                    {
                        out.exceeds_f32_max = true;
                    }
                    if sum.is_infinite()
                        || sum.abs() > i64::MAX as f64
                        || (lv.num.as_exact() == Some(i64::MAX as i128) && b > 0.0)
                        || (rv.num.as_exact() == Some(i64::MAX as i128) && a > 0.0)
                        || (lv.num.as_exact() == Some(u64::MAX as i128) && b > 0.0)
                        || (rv.num.as_exact() == Some(u64::MAX as i128) && a > 0.0)
                    {
                        out.exceeds_i64_max = true;
                    }
                }
            }
            if any_witness {
                out.parse_witness = true;
                out.feasible_core = match (l_fc, r_fc) {
                    (Some(a), Some(b)) => Some(a.add_iv(b)),
                    _ => None,
                };
            } else if let Some((lo, hi)) =
                detect_range_span_witness(left, right, &lv, &rv, env, ctx)
            {
                out.parse_witness = true;
                out.feasible_core = Some(Interval::range(lo, hi));
                out.neg_witness = lo < 0;
                out.maybe_zero_fallthrough = lo <= 0 && hi >= 0;
            }
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            } else if ctx.language == "cpp" {
                let is_str_concat = (lv.str_val.as_const().is_some()
                    || !lv.str_val.iter_templates().is_empty()
                    || lv.str_val.provenance().is_external())
                    && (rv.str_val.as_const().is_some()
                        || !rv.str_val.iter_templates().is_empty()
                        || rv.str_val.provenance().is_external());
                if is_str_concat {
                    out.str_val = lv.str_val.concat(&rv.str_val);
                    out.is_local_fresh_ext = lv.is_local_fresh_ext || rv.is_local_fresh_ext;
                }
            } else if ctx.language != "c" {
                out.str_val = lv.str_val.concat(&rv.str_val);
                out.is_local_fresh_ext = lv.is_local_fresh_ext || rv.is_local_fresh_ext;
            }
            if ctx.emit_findings && !hint_suppresses_i32 {
                check_signed_overflow(
                    ctx,
                    OverflowCtx {
                        op: ArithOverflowOp::Add,
                        in_try_depth: env.in_try_depth,
                        target_bits: target_signed_bits,
                    },
                    &lv,
                    &rv,
                    &out,
                    span,
                );
            }
        }
        BinOp::Concat => {
            out.str_val = lv.str_val.concat(&rv.str_val);
            out.is_local_fresh_ext = lv.is_local_fresh_ext || rv.is_local_fresh_ext;
        }
        BinOp::Sub => {
            out.num = lv.num.sub_iv(rv.num);
            out.from_limit_const = lv.from_limit_const || rv.from_limit_const;
            if lv.float_const.is_some() || rv.float_const.is_some() {
                let lf = lv
                    .float_const
                    .or_else(|| lv.num.as_exact().map(|n| n as f64));
                let rf = rv
                    .float_const
                    .or_else(|| rv.num.as_exact().map(|n| n as f64));
                if let (Some(a), Some(b)) = (lf, rf) {
                    let diff = a - b;
                    out.float_const = Some(diff);
                    if diff.is_infinite()
                        || diff.abs() > f32::MAX as f64
                        || (a <= -(f32::MAX as f64) && b > 0.0)
                    {
                        out.exceeds_f32_max = true;
                    }
                    if diff.is_infinite()
                        || diff.abs() > i64::MAX as f64
                        || (lv.num.as_exact() == Some(i64::MIN as i128) && b > 0.0)
                    {
                        out.exceeds_i64_max = true;
                    }
                }
            }
            if any_witness {
                out.parse_witness = true;
                out.feasible_core = match (l_fc, r_fc) {
                    (Some(a), Some(b)) => Some(a.sub_iv(b)),
                    _ => None,
                };
            }
            out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            out.neg_witness = lv.neg_witness
                || lv.parse_witness
                || lv.num.may.lo < 0
                || out.num.must.is_some_and(|m| m.lo < 0);
            if lv.checked_upper && rv.num.may.lo >= 0 {
                out.checked_upper = true;
            }
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
            if ctx.emit_findings && !hint_suppresses_i32 {
                check_signed_overflow(
                    ctx,
                    OverflowCtx {
                        op: ArithOverflowOp::Sub,
                        in_try_depth: env.in_try_depth,
                        target_bits: target_signed_bits,
                    },
                    &lv,
                    &rv,
                    &out,
                    span,
                );
            }
        }
        BinOp::Mul => {
            out.num = lv.num.mul_iv(rv.num);
            if let (Some(n), Some((k, t))) = (lv.num.as_exact(), &rv.sym_sizeof_factor) {
                out.sym_sizeof_factor = Some((n.saturating_mul(*k), t.clone()));
            } else if let (Some((k, t)), Some(n)) = (&lv.sym_sizeof_factor, rv.num.as_exact()) {
                out.sym_sizeof_factor = Some((k.saturating_mul(n), t.clone()));
            }
            if let (Some(m), Some(n)) = (lv.max_str_len_feasible, rv.num.as_exact())
                && n > 0
            {
                out.max_str_len_feasible = Some(m.saturating_mul(n));
            } else if let (Some(n), Some(m)) = (lv.num.as_exact(), rv.max_str_len_feasible)
                && n > 0
            {
                out.max_str_len_feasible = Some(n.saturating_mul(m));
            }
            if lv.float_const.is_some() || rv.float_const.is_some() {
                let lf = lv
                    .float_const
                    .or_else(|| lv.num.as_exact().map(|n| n as f64));
                let rf = rv
                    .float_const
                    .or_else(|| rv.num.as_exact().map(|n| n as f64));
                match (lf, rf) {
                    (Some(a), Some(b)) => {
                        let prod = a * b;
                        out.float_const = Some(prod);
                        if prod.is_infinite() || prod.abs() > f32::MAX as f64 {
                            out.exceeds_f32_max = true;
                        }
                        if prod.is_infinite() || prod.abs() > i64::MAX as f64 {
                            out.exceeds_i64_max = true;
                        }
                    }
                    (Some(a), None) if a.is_infinite() || a.abs() >= f32::MAX as f64 => {
                        out.is_static_ext_float = true;
                    }
                    (None, Some(b)) if b.is_infinite() || b.abs() >= f32::MAX as f64 => {
                        out.is_static_ext_float = true;
                    }
                    _ => {}
                }
            }
            if lv.is_static_ext_float || rv.is_static_ext_float {
                out.is_static_ext_float = true;
            }
            if any_witness {
                out.parse_witness = true;
                out.feasible_core = match (l_fc, r_fc) {
                    (Some(a), Some(b)) => Some(a.mul_iv(b)),
                    _ => None,
                };
            }
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
            if let (Some(a), Some(b)) = (expr_key(left), expr_key(right)) {
                out.from_mul_pair = Some((a, b));
            }
            if lv.is_c_zero_arg_size && rv.num.as_exact().is_some_and(|n| n > 0)
                || rv.is_c_zero_arg_size && lv.num.as_exact().is_some_and(|n| n > 0)
            {
                out.is_c_zero_arg_size = true;
                out.checked_upper = lv.checked_upper || rv.checked_upper;
            }
            if ((lv.checked_upper && rv.num.as_exact().is_some_and(|n| n > 0))
                || (rv.checked_upper && lv.num.as_exact().is_some_and(|n| n > 0)))
                && !out.may_hit_type_max
                && out.num.may.hi < i32::MAX as i128
                && out.feasible_core.is_none_or(|fc| fc.hi < i32::MAX as i128)
            {
                out.checked_upper = true;
            }
            if ctx.emit_findings && !hint_suppresses_i32 {
                check_signed_overflow(
                    ctx,
                    OverflowCtx {
                        op: ArithOverflowOp::Mul,
                        in_try_depth: env.in_try_depth,
                        target_bits: target_signed_bits,
                    },
                    &lv,
                    &rv,
                    &out,
                    span,
                );
                check_ax5a_mul_overflow(left, right, &lv, &rv, ctx.language, span, ctx.findings);
                // Python explicit fixed-width 32-bit integer arithmetic (`np.int32(x) * np.int32(k)`):
                if ctx.language == "python"
                    && env.in_try_depth == 0
                    && lv.hir_type.is_some()
                    && rv.hir_type.is_some()
                    && (lv.signed_bits == Some(32) || rv.signed_bits == Some(32))
                    && out.parse_witness
                    && !lv.checked_upper
                    && !rv.checked_upper
                    && let Some(fc) = out.feasible_core
                    && (fc.hi > i32::MAX as i128 || fc.lo < i32::MIN as i128)
                {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::Epistemic,
                        violation: ViolationKind::SignedIntOverflow,
                        rule_tag: "py_fixed_i32_mul_overflow".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Fixed-width 32-bit integer multiplication [{}, {}] overflows 32-bit bounds",
                            fc.lo, fc.hi
                        ),
                    });
                }
            }
        }
        BinOp::Div => {
            let both_float_lit = matches!(
                (left, right),
                (
                    HirExpr::Lit {
                        value: HirLiteral::Float(_),
                        ..
                    },
                    HirExpr::Lit {
                        value: HirLiteral::Float(_),
                        ..
                    }
                )
            );
            if ctx.emit_findings && !both_float_lit {
                check_div_zero(ctx, &rv, env, span);
            }
            out.num = lv.num.div_iv(rv.num);
            if let Some(ft) = lv
                .hir_type
                .as_ref()
                .filter(|t| matches!(t.kind, HirTypeKind::Float(_)))
                .or_else(|| {
                    rv.hir_type
                        .as_ref()
                        .filter(|t| matches!(t.kind, HirTypeKind::Float(_)))
                })
            {
                out.hir_type = Some(ft.clone());
            }
            out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
        }
        BinOp::Mod => {
            if ctx.emit_findings {
                check_div_zero(ctx, &rv, env, span);
            }
            out.num = lv.num.rem_iv(rv.num);
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
        }
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            if let (Some(a), Some(b)) = (lv.num.as_exact(), rv.num.as_exact()) {
                let res = match op {
                    BinOp::Eq => a == b,
                    BinOp::Ne => a != b,
                    BinOp::Lt => a < b,
                    BinOp::Le => a <= b,
                    BinOp::Gt => a > b,
                    BinOp::Ge => a >= b,
                    _ => false,
                };
                out.num = DualInterval::exact(if res { 1 } else { 0 });
            }
        }
        BinOp::Shl | BinOp::Shr => {
            if ctx.language == "cpp" && op == BinOp::Shl && rv.num.as_exact().is_none() {
                let lhs_has_str =
                    lv.str_val.as_const().is_some() || !lv.str_val.iter_templates().is_empty();
                let rhs_has_str =
                    rv.str_val.as_const().is_some() || !rv.str_val.iter_templates().is_empty();
                if lhs_has_str {
                    out.str_val = lv.str_val.concat(&rv.str_val);
                } else if rhs_has_str {
                    out.str_val = rv.str_val.clone();
                }
                if ctx.emit_findings
                    && (out.str_val.as_const().is_some()
                        || !out.str_val.iter_templates().is_empty())
                {
                    check_rfc6265_cookie_template(&out.str_val, true, span, ctx.findings);
                }
            }
            if let Some(shift) = rv.num.as_exact() {
                // ECMA-262 §13.9.3: 32-bit unsigned right-shift wrap `(expr * const) >>> 0` on
                // an unbounded parsed external integer overflows 32-bit unsigned range (CWE-190).
                if matches!(ctx.language, "javascript" | "typescript")
                    && ctx.emit_findings
                    && op == BinOp::Shr
                    && shift == 0
                    && env.in_try_depth == 0
                    && lv.parse_witness
                    && !lv.checked_upper
                    && matches!(
                        left,
                        HirExpr::Binary {
                            op: BinOp::Mul | BinOp::Add | BinOp::Sub,
                            ..
                        }
                    )
                    && ctx
                        .graph_file
                        .source
                        .get(span.start as usize..span.end as usize)
                        .is_some_and(|s| s.contains(">>>"))
                    && let Some(fc) = lv.feasible_core
                    && fc.hi > u32::MAX as i128
                {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::Epistemic,
                        violation: ViolationKind::SignedIntOverflow,
                        rule_tag: "ecma262_ushr32_overflow".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "ECMA-262 §13.9.3: unguarded parsed integer arithmetic [{}, {}] wraps modulo 2^32 via `>>> 0`",
                            fc.lo, fc.hi
                        ),
                    });
                }
                // Only check upper shift bound when LHS has an explicit known primitive integer width
                // (never assume `auto`, `native_uint128`, or opaque typedefs are 32- or 64-bit!).
                let lhs_bits: Option<i128> = lv.hir_type.as_ref().and_then(|ty| match ty.kind {
                    HirTypeKind::SignedInt(b) | HirTypeKind::UnsignedInt(b) if b >= 64 => Some(64),
                    HirTypeKind::SignedInt(b) | HirTypeKind::UnsignedInt(b) if b > 0 => Some(32),
                    _ => None,
                });
                let is_cpp_stream_extract = ctx.language == "cpp"
                    && op == BinOp::Shr
                    && lhs_bits.is_none()
                    && (lv
                        .hir_type
                        .as_ref()
                        .is_some_and(|t| t.kind == HirTypeKind::Named)
                        || matches!(left, HirExpr::Binary { op: BinOp::Shr, .. }));
                if matches!(ctx.language, "c" | "cpp")
                    && ctx.emit_findings
                    && !is_cpp_stream_extract
                    && (shift < 0 || lhs_bits.is_some_and(|bits| shift >= bits))
                {
                    let bits_label = lhs_bits.unwrap_or(64);
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::SignedIntOverflow,
                        rule_tag: "c_ub_bit_shift".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Layer A ISO C99 §6.5.7: bit-shift count {shift} out of range [0, {bits_label})"
                        ),
                    });
                } else if let Some(l) = lv.num.as_exact()
                    && (0..64).contains(&shift)
                {
                    let res = if op == BinOp::Shl {
                        l.wrapping_shl(shift as u32)
                    } else {
                        l.wrapping_shr(shift as u32)
                    };
                    out.num = DualInterval::exact(res);
                } else if op == BinOp::Shl
                    && lv.parse_witness
                    && (0..64).contains(&shift)
                    && let Some(l_fc) = lv.feasible_core
                {
                    let s = shift as u32;
                    let max_cap = if lv.is_unsigned && !lv.is_64bit {
                        u32::MAX as i128
                    } else if lv.is_unsigned {
                        u64::MAX as i128
                    } else if lv.is_64bit {
                        i64::MAX as i128
                    } else {
                        i32::MAX as i128
                    };
                    let lo = l_fc.lo.saturating_mul(1i128 << s).max(0);
                    let hi = l_fc.hi.saturating_mul(1i128 << s).min(max_cap);
                    out.parse_witness = true;
                    out.feasible_core = Some(Interval::range(lo, hi));
                    out.is_unsigned = lv.is_unsigned;
                    out.is_64bit = lv.is_64bit;
                    out.signed_bits = lv.signed_bits;
                    out.checked_lower_nonneg = lo >= 0;
                    out.checked_upper = false;
                }
            }
        }
        BinOp::BitOr => {
            if matches!(ctx.language, "javascript" | "typescript")
                && ctx.emit_findings
                && env.in_try_depth == 0
                && rv.num.as_exact() == Some(0)
                && lv.parse_witness
                && !lv.checked_upper
                && matches!(
                    left,
                    HirExpr::Binary {
                        op: BinOp::Mul | BinOp::Add | BinOp::Sub,
                        ..
                    }
                )
                && let Some(fc) = lv.feasible_core
                && (fc.hi > i32::MAX as i128 || fc.lo < i32::MIN as i128)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::Epistemic,
                    violation: ViolationKind::SignedIntOverflow,
                    rule_tag: "ecma262_bitor32_overflow".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "ECMA-262 §13.12: unguarded parsed integer arithmetic [{}, {}] wraps modulo 2^32 via `| 0`",
                        fc.lo, fc.hi
                    ),
                });
            }
            if let (Some(a), Some(b)) = (lv.num.as_exact(), rv.num.as_exact()) {
                out.num = DualInterval::exact(a | b);
            } else if any_witness
                && let (Some(a), Some(b)) = (l_fc, r_fc)
                && a.lo >= 0
                && b.lo >= 0
            {
                let hi = (a.hi as u128 | b.hi as u128) as i128;
                out.parse_witness = true;
                out.feasible_core = Some(Interval::range(0, hi));
                out.is_unsigned = lv.is_unsigned || rv.is_unsigned;
                out.is_64bit = lv.is_64bit || rv.is_64bit;
                out.signed_bits = lv.signed_bits.or(rv.signed_bits);
                out.checked_lower_nonneg = true;
                out.checked_upper = false;
            }
        }
        _ => {}
    }
    out
}

pub(super) fn root_ident_of_expr(expr: &HirExpr) -> Option<&str> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.as_str()),
        HirExpr::Field { base, .. } | HirExpr::Index { base, .. } => root_ident_of_expr(base),
        _ => None,
    }
}

pub(super) fn root_ident_through_calls(expr: &HirExpr) -> Option<&str> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.as_str()),
        HirExpr::Field { base, .. } | HirExpr::Index { base, .. } => root_ident_through_calls(base),
        HirExpr::Call { callee, .. } => root_ident_through_calls(callee),
        _ => None,
    }
}

pub(super) fn eval_1arg_closure_ret(c1: &AbstractVal, arg0: &AbstractVal) -> Option<AbstractVal> {
    if let Some(inner_c0) = c1.map_entries.get("@c") {
        if !inner_c0.str_val.passed_opaque_call() {
            let mut captured = arg0.clone();
            captured.str_val = captured
                .str_val
                .narrow_charset(inner_c0.str_val.alphabet().may);
            let mut out = AbstractVal::unknown();
            out.map_entries.insert("@c".to_string(), Box::new(captured));
            return Some(out);
        }
        return None;
    }
    if !c1.str_val.passed_opaque_call() {
        let mut out = arg0.clone();
        out.str_val = out.str_val.narrow_charset(c1.str_val.alphabet().may);
        return Some(out);
    }
    None
}

pub(super) fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth_paren = 0i32;
    let mut depth_brace = 0i32;
    let mut depth_brack = 0i32;
    let mut depth_angle = 0i32;
    let mut in_s = false;
    let mut in_d = false;
    let mut esc = false;
    let mut start = 0usize;
    for (i, ch) in s.char_indices() {
        if esc {
            esc = false;
            continue;
        }
        if (in_s || in_d) && ch == '\\' {
            esc = true;
            continue;
        }
        if ch == '\'' && !in_d {
            in_s = !in_s;
            continue;
        }
        if ch == '"' && !in_s {
            in_d = !in_d;
            continue;
        }
        if in_s || in_d {
            continue;
        }
        match ch {
            '(' => depth_paren += 1,
            ')' => depth_paren = (depth_paren - 1).max(0),
            '{' => depth_brace += 1,
            '}' => depth_brace = (depth_brace - 1).max(0),
            '[' => depth_brack += 1,
            ']' => depth_brack = (depth_brack - 1).max(0),
            '<' => depth_angle += 1,
            '>' => depth_angle = (depth_angle - 1).max(0),
            ',' if depth_paren == 0 && depth_brace == 0 && depth_brack == 0 && depth_angle == 0 => {
                let part = s[start..i].trim();
                if !part.is_empty() {
                    out.push(part);
                }
                start = i + 1;
            }
            _ => {}
        }
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        out.push(tail);
    }
    out
}

fn recover_closure_header_params(
    language: &str,
    source: &str,
    closure_span: Span,
    first_stmt_span: Span,
) -> Vec<(String, Option<String>)> {
    if closure_span.start >= first_stmt_span.start {
        return Vec::new();
    }
    let Some(hdr) = source.get(closure_span.start as usize..first_stmt_span.start as usize) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let is_valid_id = |s: &str| {
        !s.is_empty()
            && s.bytes()
                .next()
                .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_' || b == b'$')
            && s.bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'$')
    };

    if matches!(language, "typescript" | "javascript") {
        let Some(arrow_pos) = hdr.find("=>") else {
            return out;
        };
        let before = hdr[..arrow_pos].trim();
        let inner = if let Some(lp) = before.find('(') {
            let mut depth = 0i32;
            let mut match_rp = None;
            for (i, ch) in before[lp..].char_indices() {
                if ch == '(' {
                    depth += 1;
                } else if ch == ')' {
                    depth -= 1;
                    if depth == 0 {
                        match_rp = Some(lp + i);
                        break;
                    }
                }
            }
            match match_rp {
                Some(rp) if rp > lp => &before[lp + 1..rp],
                _ => return out,
            }
        } else {
            let single = before.split_whitespace().last().unwrap_or("");
            if is_valid_id(single) {
                out.push((single.to_string(), None));
            }
            return out;
        };
        for seg in split_top_level_commas(inner) {
            let s = seg.trim().trim_start_matches("...").trim();
            let before_eq = s.split('=').next().unwrap_or(s).trim();
            let (name_part, ty_part) = match before_eq.split_once(':') {
                Some((n, t)) => (n.trim().trim_end_matches('?').trim(), Some(t.trim())),
                None => (before_eq.trim().trim_end_matches('?').trim(), None),
            };
            if is_valid_id(name_part) {
                out.push((name_part.to_string(), ty_part.map(str::to_string)));
            }
        }
    } else if language == "rust" {
        if let Some(p1) = hdr.find('|')
            && let Some(p2_rel) = hdr[p1 + 1..].find('|')
        {
            let inner = &hdr[p1 + 1..p1 + 1 + p2_rel];
            for seg in split_top_level_commas(inner) {
                let (name_part, ty_part) = match seg.split_once(':') {
                    Some((n, t)) => (n.trim(), Some(t.trim())),
                    None => (seg.trim(), None),
                };
                let clean = name_part.split_whitespace().last().unwrap_or("");
                if is_valid_id(clean) {
                    out.push((clean.to_string(), ty_part.map(str::to_string)));
                }
            }
        }
    } else if language == "ruby" {
        let mut inner = if let Some(lp) = hdr.find('(')
            && let Some(rp_rel) = hdr[lp + 1..].find(')')
        {
            Some(&hdr[lp + 1..lp + 1 + rp_rel])
        } else if let Some(p1) = hdr.find('|')
            && let Some(p2_rel) = hdr[p1 + 1..].find('|')
        {
            Some(&hdr[p1 + 1..p1 + 1 + p2_rel])
        } else {
            None
        };
        if inner.is_none() {
            let lb = (closure_span.start as usize).saturating_sub(48);
            if let Some(pre) = source.get(lb..closure_span.start as usize)
                && let Some(arr) = pre.rfind("->")
                && let Some(lp_rel) = pre[arr + 2..].find('(')
                && let Some(rp_rel) = pre[arr + 2 + lp_rel + 1..].find(')')
            {
                inner = Some(&pre[arr + 2 + lp_rel + 1..arr + 2 + lp_rel + 1 + rp_rel]);
            }
        }
        if let Some(inn) = inner {
            for seg in split_top_level_commas(inn) {
                let clean = seg
                    .split('=')
                    .next()
                    .unwrap_or(seg)
                    .trim()
                    .trim_start_matches(['*', '&']);
                if is_valid_id(clean) {
                    out.push((clean.to_string(), None));
                }
            }
        }
    } else if language == "cpp" {
        if let Some(rb) = hdr.find(']')
            && let Some(lp_rel) = hdr[rb + 1..].find('(')
            && let Some(rp_rel) = hdr[rb + 1 + lp_rel + 1..].find(')')
        {
            let lp = rb + 1 + lp_rel;
            let inner = &hdr[lp + 1..lp + 1 + rp_rel];
            for seg in split_top_level_commas(inner) {
                let before_eq = seg.split('=').next().unwrap_or(seg).trim();
                let clean = before_eq
                    .rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                    .find(|t| !t.is_empty())
                    .unwrap_or("");
                if is_valid_id(clean) {
                    let ty_only = before_eq.strip_suffix(clean).unwrap_or(before_eq).trim();
                    out.push((clean.to_string(), Some(ty_only.to_string())));
                }
            }
        }
    } else if language == "go"
        && let Some(lp) = hdr.find('(')
        && let Some(rp_rel) = hdr[lp + 1..].find(')')
    {
        let inner = &hdr[lp + 1..lp + 1 + rp_rel];
        for seg in split_top_level_commas(inner) {
            let mut parts = seg.split_whitespace();
            if let Some(first) = parts.next()
                && is_valid_id(first)
            {
                let ty = parts.collect::<Vec<_>>().join(" ");
                out.push((first.to_string(), (!ty.is_empty()).then_some(ty)));
            }
        }
    }
    out
}

fn symbolic_sizeof_type_name(op: &SizeOfOperand) -> Option<String> {
    match op {
        SizeOfOperand::Type(t) => {
            let clean = clean_type_name(t);
            if clean.is_empty() { None } else { Some(clean) }
        }
        SizeOfOperand::Expr(e) => match e.as_ref() {
            HirExpr::Ident { name, .. } if !name.is_empty() => Some(name.clone()),
            _ => None,
        },
    }
}

fn parse_suffixed_float_literal(raw: &str) -> Option<f64> {
    let s = raw.trim();
    if s.len() < 2 {
        return None;
    }
    let last = s.as_bytes()[s.len() - 1];
    if !matches!(last, b'f' | b'F' | b'd' | b'D' | b'm' | b'M') {
        return None;
    }
    let num_part = &s[..s.len() - 1];
    if !num_part.bytes().any(|b| b.is_ascii_digit()) {
        return None;
    }
    num_part.parse::<f64>().ok()
}

fn eval_sizeof(op: &SizeOfOperand, env: &Env, ctx: &AnalyzeContext<'_>) -> Option<usize> {
    match op {
        SizeOfOperand::Type(t) => {
            let parsed = parse_type(ctx.language, t);
            if let Some(sz) = parsed.element_byte_size() {
                return Some(sz);
            }
            let clean = clean_type_name(t);
            ctx.summaries.structs.struct_sizes.get(&clean).copied()
        }
        SizeOfOperand::Expr(e) => {
            if let HirExpr::Ident { name, .. } = e.as_ref() {
                if let Some(v) = env.vars.get(name) {
                    if let Typestate::Live {
                        cap_bytes: Some(cb),
                        ..
                    } = v.typestate
                        && let Some(b) = cb.as_exact()
                    {
                        return Some(b as usize);
                    }
                    if let Some(ref ty) = v.hir_type
                        && let Some(sz) = ty.element_byte_size()
                    {
                        return Some(sz);
                    }
                }
                if let Some(sz) = ctx.summaries.structs.struct_sizes.get(name) {
                    return Some(*sz);
                }
                let parsed = parse_type(ctx.language, name);
                if let Some(sz) = parsed.element_byte_size() {
                    return Some(sz);
                }
            }
            None
        }
    }
}

pub(super) fn eval_pure_const_num(
    expr: &HirExpr,
    env: &Env,
    macros: &MacroTable,
    language: &str,
) -> Option<i128> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Int(n),
            ..
        } => Some(*n as i128),
        HirExpr::Lit {
            value: HirLiteral::Bool(b),
            ..
        } => Some(if *b { 1 } else { 0 }),
        HirExpr::Ident { name, .. } => {
            if let Some(v) = env.vars.get(name)
                && let Some(n) = v.num.as_exact()
            {
                return Some(n);
            }
            if let Some(MacroVal::Int { val: n, .. }) = macros.lookup(name) {
                return Some(n);
            }
            if matches!(language, "c" | "cpp")
                && let Some((v, _)) = parse_c_limit_const(name)
            {
                return Some(v);
            }
            None
        }
        HirExpr::Field { base, field, .. } => {
            let limit_base = match base.as_ref() {
                HirExpr::Ident { name, .. } => Some(name.as_str()),
                HirExpr::Raw { text, .. } => Some(text.trim()),
                _ => None,
            };
            if let Some(base_n) = limit_base {
                if let Some((lim_val, _, _)) = parse_polyglot_int_limit(language, base_n, field) {
                    return Some(lim_val);
                }
                if is_array_length_prop(language, field)
                    && let Some(cap) = env
                        .vars
                        .get(base_n)
                        .and_then(|v| v.typestate.cap_elems_upper())
                {
                    return Some(cap);
                }
            }
            None
        }
        HirExpr::Raw { text, .. } => {
            let (b, f) = text.trim().split_once('.')?;
            parse_polyglot_int_limit(language, b.trim(), f.trim()).map(|(v, _, _)| v)
        }
        HirExpr::SizeOf {
            operand: SizeOfOperand::Expr(inner),
            ..
        } => {
            if let HirExpr::Ident { name, .. } = inner.as_ref()
                && let Some(v) = env.vars.get(name)
                && let Some(cb) = v.typestate.cap_bytes_upper()
            {
                return Some(cb);
            }
            None
        }
        HirExpr::Cast { expr: inner, .. } => eval_pure_const_num(inner, env, macros, language),
        HirExpr::Unary {
            op: UnaryOp::Neg,
            operand,
            ..
        } => eval_pure_const_num(operand, env, macros, language).map(|v| -v),
        HirExpr::Unary {
            op: UnaryOp::Plus,
            operand,
            ..
        } => eval_pure_const_num(operand, env, macros, language),
        HirExpr::Binary {
            op, left, right, ..
        } => {
            let a = eval_pure_const_num(left, env, macros, language)?;
            let b = eval_pure_const_num(right, env, macros, language)?;
            match op {
                BinOp::Add => Some(a.saturating_add(b)),
                BinOp::Sub => Some(a.saturating_sub(b)),
                BinOp::Mul => Some(a.saturating_mul(b)),
                BinOp::Div if b != 0 => Some(a / b),
                BinOp::Mod if b != 0 => Some(a % b),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn parse_simple_ptr_arith(
    expr_txt: &str,
    env: &Env,
    macros: &MacroTable,
) -> Option<(String, DualInterval)> {
    let s = expr_txt.trim();
    if let Some(pos) = s.find('+') {
        let base = s[..pos].trim();
        let rhs = s[pos + 1..].trim();
        if let Some(k) = eval_str_const_num(rhs, env, macros) {
            return Some((base.to_string(), DualInterval::exact(k)));
        }
        if let Some(v) = env.vars.get(rhs) {
            return Some((base.to_string(), v.num));
        }
    } else if let Some(pos) = s.rfind('-')
        && pos > 0
    {
        let base = s[..pos].trim();
        let rhs = s[pos + 1..].trim();
        if let Some(k) = eval_str_const_num(rhs, env, macros) {
            return Some((base.to_string(), DualInterval::exact(-k)));
        }
        if let Some(v) = env.vars.get(rhs) {
            return Some((base.to_string(), v.num.neg_iv()));
        }
    } else if s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') && !s.is_empty() {
        return Some((s.to_string(), DualInterval::exact(0)));
    }
    None
}

pub(super) fn eval_str_const_num(s: &str, env: &Env, macros: &MacroTable) -> Option<i128> {
    let t = s.trim();
    if let Ok(n) = t.parse::<i128>() {
        return Some(n);
    }
    if let Some(v) = env.vars.get(t)
        && let Some(n) = v.num.as_exact()
    {
        return Some(n);
    }
    if let Some(MacroVal::Int { val: n, .. }) = macros.lookup(t) {
        return Some(n);
    }
    if let Some((l, r)) = t.split_once('+')
        && let (Some(a), Some(b)) = (
            eval_str_const_num(l, env, macros),
            eval_str_const_num(r, env, macros),
        )
    {
        return a.checked_add(b);
    }
    if let Some((l, r)) = t.rsplit_once('-')
        && !l.trim().is_empty()
        && let (Some(a), Some(b)) = (
            eval_str_const_num(l, env, macros),
            eval_str_const_num(r, env, macros),
        )
    {
        return a.checked_sub(b);
    }
    None
}

/// Pure byte parser expanding PHP double-quoted string interpolation (`"$x"`, `"{$x}"`,
/// `"$this->prop"`, `"{$this->prop}"`) into a `StringTemplate` using `env.vars`.
fn expand_php_double_quoted_interp(s: &str, env: &Env) -> Option<StringTemplate> {
    let bytes = s.as_bytes();
    let n = bytes.len();
    let mut i = 0usize;
    let mut lit_start = 0usize;
    let mut acc = StringTemplate::Const(String::new());
    let mut saw_interp = false;

    let lookup_php_var = |raw_key: &str| -> Option<&AbstractVal> {
        env.vars.get(raw_key).or_else(|| {
            raw_key
                .strip_prefix('$')
                .and_then(|stripped| env.vars.get(stripped))
        })
    };

    while i < n {
        if bytes[i] == b'\\' && i + 1 < n {
            i += 2;
            continue;
        }
        let (braced, var_start) = if bytes[i] == b'{' && i + 1 < n && bytes[i + 1] == b'$' {
            (true, i + 1)
        } else if bytes[i] == b'$' {
            (false, i)
        } else {
            i += 1;
            continue;
        };
        let mut j = var_start + 1;
        if j >= n || !(bytes[j].is_ascii_alphabetic() || bytes[j] == b'_') {
            i += 1;
            continue;
        }
        while j < n && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
            j += 1;
        }
        let base_var = &s[var_start..j];
        let mut full_key = base_var.to_string();
        if j + 2 < n
            && bytes[j] == b'-'
            && bytes[j + 1] == b'>'
            && (bytes[j + 2].is_ascii_alphabetic() || bytes[j + 2] == b'_')
        {
            let prop_start = j + 2;
            let mut k = prop_start;
            while k < n && (bytes[k].is_ascii_alphanumeric() || bytes[k] == b'_') {
                k += 1;
            }
            full_key.push('.');
            full_key.push_str(&s[prop_start..k]);
            j = k;
        }
        let end_idx = if braced {
            if j < n && bytes[j] == b'}' {
                j + 1
            } else {
                i += 1;
                continue;
            }
        } else {
            j
        };
        let resolved = lookup_php_var(&full_key).or_else(|| {
            full_key
                .strip_prefix('$')
                .and_then(|no_dollar| env.vars.get(no_dollar))
        });
        if let Some(v) = resolved {
            if i > lit_start {
                acc = acc.concat(&StringTemplate::Const(s[lit_start..i].to_string()));
            }
            acc = acc.concat(&v.str_val);
            saw_interp = true;
            lit_start = end_idx;
            i = end_idx;
        } else {
            i = end_idx;
        }
    }
    if !saw_interp {
        return None;
    }
    if lit_start < n {
        acc = acc.concat(&StringTemplate::Const(s[lit_start..].to_string()));
    }
    Some(acc)
}

/// Evaluates a Rust `if cond { then_expr } else { else_expr }` expression lowered as a multi-token
/// `HirExpr::Ident` by rewriting branch tail expressions into `_r = ...;` inside a real Rust `if`
/// statement so all `exec_if` allowlist/regex/guard refinements apply identically!
fn eval_rust_compound_if_ident(
    raw: &str,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) -> Option<AbstractVal> {
    let lang = ironoak::Language::by_name("rust")?;
    let bytes = raw.as_bytes();
    let mut rewritten = String::with_capacity(raw.len() + 32);
    let mut i = 0usize;
    let mut blocks = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'{' {
            let mut depth = 0i32;
            let mut j = i;
            let mut in_s = false;
            let mut esc = false;
            while j < bytes.len() {
                let b = bytes[j];
                if in_s {
                    if esc {
                        esc = false;
                    } else if b == b'\\' {
                        esc = true;
                    } else if b == b'"' {
                        in_s = false;
                    }
                } else if b == b'"' {
                    in_s = true;
                } else if b == b'{' {
                    depth += 1;
                } else if b == b'}' {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                j += 1;
            }
            if depth != 0 || j <= i {
                return None;
            }
            let inner = raw[i + 1..j].trim();
            if inner.contains(';') {
                return None;
            }
            rewritten.push_str("{ _r = ");
            rewritten.push_str(inner);
            rewritten.push_str("; }");
            blocks += 1;
            i = j + 1;
        } else {
            let ch = raw[i..].chars().next()?;
            rewritten.push(ch);
            i += ch.len_utf8();
        }
    }
    if blocks < 2 {
        return None;
    }
    let wrapped = format!("fn _() {{\nlet mut _r;\n{rewritten}\n}}\n");
    let mut parser = ironoak::Parser::with_limits(
        lang,
        ironoak::Limits::for_source_len(wrapped.len().max(256)),
    );
    let tree = parser.parse(&wrapped).ok()?;
    let hir = ironoak_hir::lower_to_hir("rust", &tree, &wrapped);
    let f = hir.functions.first()?;
    let mut sub_env = env.clone();
    let mut dummy = Vec::new();
    let mut sub_ctx = AnalyzeContext {
        language: ctx.language,
        graph_file: ctx.graph_file,
        macros: ctx.macros,
        headers: ctx.headers,
        summaries: ctx.summaries,
        findings: &mut dummy,
        return_vals: None,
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
    exec_stmts(&f.body, &mut sub_env, &mut sub_ctx);
    sub_env.vars.get("_r").cloned()
}
