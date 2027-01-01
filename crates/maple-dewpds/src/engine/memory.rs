use crate::domain::{
    AbstractVal, AllocOrigin, DualInterval, Env, INF, Interval, NEG_INF, Typestate,
};
use crate::epistemic::{RawFinding, check_ax1_partial_index_guard, check_ax6_div_zero, expr_key};
use ironoak_hir::{BinOp, HirExpr, HirStmt, HirType, HirTypeKind, IntOverflowBehavior, Span};
use maple_core::axioms::{is_c_free, is_csharp_has_value_prop, is_receiver_ident};
use maple_core::{AnalysisLayer, ViolationKind};
use std::collections::BTreeSet;

use super::call::unwrap_casts;
use super::stmt::{LoopParts, collect_index_written_bases, expr_mentions_ident};
use super::types::{is_wide_char_type, pointee_byte_size, raw_ty_is_unsigned};
use super::{AnalyzeContext, FreeKind};

/// EAP-RP Asymmetric Early-Return Heap Leak Oracle (`CWE-401`):
/// Fires at a conditional `return` when a local C/C++ heap allocation `v` is proven function-owned
/// (freed on another path in the same function via `env.fn_freed_vars`), is strictly `Typestate::Live`
/// (NOT `Null`, NOT `MaybeNull`, NOT `Freed`), was never stored to an escaping destination, and is not returned.
pub(super) fn check_c_early_return_leaks(
    env: &Env,
    ret_expr: Option<&HirExpr>,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    if !env.in_conditional_branch || env.fn_freed_vars.is_empty() {
        return;
    }
    let mut reported_allocs: BTreeSet<u32> = BTreeSet::new();
    for (name, v) in &env.vars {
        if !env.local_vars.contains(name)
            || env.ref_params.contains(name)
            || !env.fn_freed_vars.contains(name)
        {
            continue;
        }
        if !v.is_heap_alloc
            || v.stored_to_escape
            || !(v.passed_raw_to_call || v.used_by_local_sink)
            || !matches!(
                v.typestate,
                Typestate::Live {
                    is_stack: false,
                    ..
                }
            )
        {
            continue;
        }
        if ret_expr.is_some_and(|re| expr_mentions_ident(re, name)) {
            continue;
        }
        let Some(aid) = v.alloc_id else {
            continue;
        };
        let alias_escaped_or_freed = env.vars.values().any(|other| {
            other.alloc_id == Some(aid)
                && (other.stored_to_escape
                    || matches!(other.typestate, Typestate::Freed | Typestate::MaybeFreed))
        });
        if !alias_escaped_or_freed && reported_allocs.insert(aid) {
            out.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::MemoryLeak,
                rule_tag: "eap_rp_early_return_leak".to_string(),
                span,
                line_override: None,
                message: format!(
                    "Layer A EAP-RP CWE-401: early return leaks function-owned heap allocation `{name}` (freed on normal path)"
                ),
            });
        }
    }
}

/// Polyglot Layer A CWE-476: guaranteed `Typestate::Null` dereference across ALL languages
/// (skips C/C++ already reported by `check_pointer_deref`, optional chaining `?.`, and C# `.HasValue`).
pub(super) fn check_guaranteed_null_deref(
    bv: &AbstractVal,
    base_span: Span,
    access_span: Span,
    field_opt: Option<&str>,
    optional: bool,
    ctx: &mut AnalyzeContext<'_>,
) {
    // Rust `Option::None` is a value enum (methods like `.is_none()`, `.unwrap_or()` are safe),
    // never a null pointer dereference.
    if matches!(ctx.language, "c" | "cpp" | "rust")
        || (ctx.language == "go" && bv.go_zero_nil_ptr)
        || ctx.in_top_level
        || optional
        || bv.typestate != Typestate::Null
    {
        return;
    }
    // C# `Nullable<T>.HasValue` is a null check, NEVER a null dereference!
    if ctx.language == "csharp" && field_opt.is_some_and(is_csharp_has_value_prop) {
        return;
    }
    // Optional chaining `?.` or `?[`: safe by language specification!
    if let Some(between) = ctx
        .graph_file
        .source
        .get(base_span.end as usize..access_span.end as usize)
        && (between.trim_start().starts_with("?.") || between.trim_start().starts_with("?["))
    {
        return;
    }
    ctx.findings.push(RawFinding {
        layer: AnalysisLayer::CoreDualWpds,
        violation: ViolationKind::NullDeref,
        rule_tag: "null_deref".to_string(),
        span: access_span,
        line_override: None,
        message: "Layer A must-bug: dereference or method call on guaranteed null value"
            .to_string(),
    });
}

/// Round 7 Host Language Type Contract: Explicit Language-Typed Nullables (`T | null`, `T?`, `Optional[T]`).
/// Strictly restricted to local/parameter variables whose OWN declaration in the current function
/// is explicitly nullable (`env.local_nullable_vars`), never `this`/`self`, globals, or field chains.
pub(super) fn check_explicit_nullable_deref(
    base_expr: &HirExpr,
    bv: &AbstractVal,
    field_opt: Option<&str>,
    access_span: Span,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    if !matches!(
        ctx.language,
        "typescript" | "kotlin" | "swift" | "csharp" | "python"
    ) {
        return;
    }
    if ctx.in_top_level {
        return;
    }
    let HirExpr::Ident {
        name,
        span: base_span,
    } = base_expr
    else {
        return;
    };
    if is_receiver_ident(name) || !env.local_nullable_vars.contains(name) {
        return;
    }
    if ctx.language == "csharp" && field_opt.is_some_and(is_csharp_has_value_prop) {
        return;
    }
    // Guaranteed-null is already reported by `check_guaranteed_null_deref`.
    if bv.typestate == Typestate::Null {
        return;
    }
    let Some(ref ty) = bv.hir_type else {
        return;
    };
    if !ty.is_nullable
        || bv.checked_nonnull
        || bv.opaque_guarded
        || matches!(bv.typestate, Typestate::Live { .. })
    {
        return;
    }
    // Epistemic abstinence for uncorrelated opaque external predicates:
    // if a local nullable variable is guaranteed non-null under one branch of an earlier
    // opaque guard (`guard_worlds`) and is dereferenced inside a distinct opaque branch,
    // we cannot prove both external conditions hold simultaneously.
    if env.in_conditional_branch
        && bv.param_tag.is_none()
        && env.guard_worlds.iter().any(|w| {
            w.vars.get(name).is_some_and(|wv| {
                wv.checked_nonnull || matches!(wv.typestate, Typestate::Live { .. })
            })
        })
    {
        return;
    }
    if let Some(between) = ctx
        .graph_file
        .source
        .get(base_span.end as usize..access_span.end as usize)
    {
        let trimmed = between.trim_start();
        // Optional chaining `?.` / `?[` or non-null assertions `!.` / `!!`.
        if trimmed.starts_with("?.") || trimmed.starts_with("?[") || trimmed.starts_with('!') {
            return;
        }
    }
    ctx.findings.push(RawFinding {
        layer: AnalysisLayer::CoreDualWpds,
        violation: ViolationKind::NullDeref,
        rule_tag: "explicit_nullable_deref".to_string(),
        span: access_span,
        line_override: None,
        message: format!(
            "Layer A Host Type Contract: explicitly nullable `{}` dereferenced without dominating null guard",
            ty.raw
        ),
    });
}

/// Round 7 Go `(T, error)` channel dereference check.
pub(super) fn check_go_err_deref(bv: &AbstractVal, span: Span, ctx: &mut AnalyzeContext<'_>) {
    if ctx.language == "go" && bv.go_err_maybe_nil_ptr && !bv.checked_nonnull {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::NullDeref,
            rule_tag: "go_err_channel_nil_deref".to_string(),
            span,
            line_override: None,
            message: "Layer A Go `(T, error)` contract: pointer dereferenced while error channel may be non-nil".to_string(),
        });
    }
}

pub(super) fn eval_c_alloc_call(
    fn_name: &str,
    arg_vals: &[AbstractVal],
    type_hint: Option<&HirType>,
    span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> AbstractVal {
    if ctx.emit_findings {
        let sz_arg = match fn_name.as_bytes().first() {
            Some(b'r') => arg_vals.get(1),
            _ => arg_vals.first(),
        };
        if let Some(sz_v) = sz_arg {
            check_uncontrolled_alloc_size(sz_v, span, env, ctx);
        }
    }
    let mut out = AbstractVal::unknown();
    out.is_pointer = true;
    out.is_heap_alloc = true;
    out.alloc_id = Some(env.fresh_alloc_id());
    out.alloc_origin = AllocOrigin::HeapMalloc;
    out.from_calloc_unchecked = true;
    if let Some((n, t_name)) = arg_vals.first().and_then(|a| a.sym_sizeof_factor.as_ref())
        && *n == 1
    {
        out.sym_sizeof_type = Some(t_name.clone());
    }

    match fn_name.as_bytes().first() {
        Some(b'c') => {
            let count = arg_vals.first().map(|a| a.num).unwrap_or(DualInterval::TOP);
            let sz = arg_vals.get(1).map(|a| a.num).unwrap_or(DualInterval::TOP);
            let bytes = count.mul_iv(sz);
            let es = sz
                .as_exact()
                .and_then(|s| if s > 0 { Some(s as usize) } else { None });
            if let Some((_, ref t_name)) = arg_vals.get(1).and_then(|a| a.sym_sizeof_factor.clone())
            {
                out.sym_sizeof_type = Some(t_name.clone());
            }
            out.typestate = Typestate::MaybeNull {
                cap_bytes: Some(bytes),
                cap_elems: Some(count),
                elem_size: es,
                from_malloc: true,
            };
        }
        Some(b'r') => {
            if let Some(aid) = arg_vals.first().and_then(|a| a.alloc_id) {
                mark_alloc_escaped(aid, env);
                mark_alloc_stored_to_escape(aid, env);
            }
            let bytes = arg_vals.get(1).map(|a| a.num).unwrap_or(DualInterval::TOP);
            out.typestate = Typestate::MaybeNull {
                cap_bytes: Some(bytes),
                cap_elems: None,
                elem_size: None,
                from_malloc: true,
            };
        }
        _ => {
            let bytes = arg_vals.first().map(|a| a.num).unwrap_or(DualInterval::TOP);
            let sym_factor = arg_vals.first().and_then(|a| a.sym_sizeof_factor.clone());
            let es = type_hint.and_then(|t| pointee_byte_size(ctx, t, Some(&t.raw)));
            out.elements_uninit = true;
            if let Some(t) = type_hint
                && t.kind == HirTypeKind::Char
            {
                out.is_wide_str = Some(is_wide_char_type(t));
            }
            if let Some((_, ref t_name)) = sym_factor {
                out.sym_sizeof_type = Some(t_name.clone());
            }
            let elems = es
                .and_then(|s| {
                    if s > 0 {
                        Some(DualInterval {
                            must: bytes
                                .must
                                .map(|m| Interval::range(m.lo / s as i128, m.hi / s as i128)),
                            may: Interval::range(
                                bytes.may.lo / s as i128,
                                bytes.may.hi / s as i128,
                            ),
                        })
                    } else {
                        None
                    }
                })
                .or_else(|| {
                    sym_factor
                        .filter(|(n, _)| *n > 0)
                        .map(|(n, _)| DualInterval::exact(n))
                });
            out.typestate = Typestate::MaybeNull {
                cap_bytes: Some(bytes),
                cap_elems: elems,
                elem_size: es,
                from_malloc: true,
            };
        }
    }
    out
}

pub(super) fn mark_alloc_escaped(aid: u32, env: &mut Env) {
    for v in env.vars.values_mut() {
        if v.alloc_id == Some(aid) {
            v.heap_escaped = true;
        }
    }
    for w in &mut env.guard_worlds {
        for v in w.vars.values_mut() {
            if v.alloc_id == Some(aid) {
                v.heap_escaped = true;
            }
        }
    }
}

pub(super) fn mark_alloc_stored_to_escape(aid: u32, env: &mut Env) {
    for v in env.vars.values_mut() {
        if v.alloc_id == Some(aid) {
            v.stored_to_escape = true;
        }
    }
    for w in &mut env.guard_worlds {
        for v in w.vars.values_mut() {
            if v.alloc_id == Some(aid) {
                v.stored_to_escape = true;
            }
        }
    }
}

fn mark_alloc_freed_aliases(aid: u32, env: &mut Env) {
    for v in env.vars.values_mut() {
        if v.alloc_id == Some(aid) {
            v.typestate = Typestate::Freed;
            v.heap_escaped = true;
        }
    }
    for w in &mut env.guard_worlds {
        for v in w.vars.values_mut() {
            if v.alloc_id == Some(aid) {
                v.typestate = Typestate::Freed;
                v.heap_escaped = true;
            }
        }
    }
}

/// C/C++ CWE-415: Small constant-bound loop (`2 <= N <= 4`) aliased-array double-free check.
/// Fires when a counted `for (k = 0; k < N; k++)` loop calls `free(arr[k])` or `delete/delete[] arr[k]`
/// (without reassigning `arr[...]` in the body) and two indices `0 <= i < j < N` hold the SAME heap `alloc_id`.
pub(super) fn check_c_small_loop_aliased_double_free(
    parts: &LoopParts<'_>,
    body_iv: DualInterval,
    ivar: &str,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    let mut freed_arrs: Vec<(String, Span)> = Vec::new();
    collect_loop_indexed_frees(parts.body, ivar, &mut freed_arrs);
    if freed_arrs.is_empty() {
        return;
    }
    let mut written_bases: BTreeSet<String> = BTreeSet::new();
    collect_index_written_bases(parts.body, &mut written_bases);

    for (arr_name, sp) in freed_arrs {
        if written_bases.contains(&arr_name) {
            continue;
        }
        let Some(arr_v) = env.vars.get(&arr_name) else {
            continue;
        };
        let mut seen_aids: BTreeSet<u32> = BTreeSet::new();
        for idx in body_iv.may.lo..=body_iv.may.hi {
            if let Some(el) = arr_v.map_entries.get(&idx.to_string())
                && el.is_heap_alloc
                && el.typestate != Typestate::Null
                && let Some(aid) = el.alloc_id
                && !seen_aids.insert(aid)
            {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::DoubleFree,
                    rule_tag: "double_free_aliased_array_loop".to_string(),
                    span: sp,
                    line_override: None,
                    message: format!(
                        "Layer A CWE-415: loop frees aliased heap elements of `{arr_name}` sharing allocation id {aid}"
                    ),
                });
                return;
            }
        }
    }
}

fn collect_loop_indexed_frees(stmts: &[HirStmt], ivar: &str, out: &mut Vec<(String, Span)>) {
    for st in stmts {
        match st {
            HirStmt::Expr { expr, .. } => collect_loop_indexed_frees_expr(expr, ivar, out),
            HirStmt::Block { stmts: inner, .. } => collect_loop_indexed_frees(inner, ivar, out),
            _ => {}
        }
    }
}

fn collect_loop_indexed_frees_expr(expr: &HirExpr, ivar: &str, out: &mut Vec<(String, Span)>) {
    match expr {
        HirExpr::Delete {
            expr: inner, span, ..
        } => {
            if let HirExpr::Index { base, index, .. } = unwrap_casts(inner)
                && let HirExpr::Ident { name: arr, .. } = base.as_ref()
                && matches!(index.as_ref(), HirExpr::Ident { name, .. } if name == ivar)
            {
                out.push((arr.clone(), *span));
            }
        }
        HirExpr::Call {
            callee, args, span, ..
        } => {
            if let HirExpr::Ident { name, .. } = callee.as_ref()
                && is_c_free(name)
                && let Some(a0) = args.first()
                && let HirExpr::Index { base, index, .. } = unwrap_casts(&a0.value)
                && let HirExpr::Ident { name: arr, .. } = base.as_ref()
                && matches!(index.as_ref(), HirExpr::Ident { name: idx_n, .. } if idx_n == ivar)
            {
                out.push((arr.clone(), *span));
            }
        }
        HirExpr::Comma { exprs, .. } => {
            for e in exprs {
                collect_loop_indexed_frees_expr(e, ivar, out);
            }
        }
        _ => {}
    }
}

pub(super) fn mark_alloc_passed_raw(aid: u32, env: &mut Env) {
    for v in env.vars.values_mut() {
        if v.alloc_id == Some(aid) {
            v.passed_raw_to_call = true;
        }
    }
    for w in &mut env.guard_worlds {
        for v in w.vars.values_mut() {
            if v.alloc_id == Some(aid) {
                v.passed_raw_to_call = true;
            }
        }
    }
}

pub(super) fn handle_free_var(
    expr: &HirExpr,
    free_kind: FreeKind,
    span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    if !matches!(ctx.language, "c" | "cpp") {
        return;
    }
    if let Some(k) = expr_key(expr)
        && let Some(v) = env.vars.get_mut(&k)
    {
        if v.typestate == Typestate::Null {
            return;
        }
        // CWE-590: Freeing non-heap memory (stack array, `&local`, static/global, string literal,
        // or ISO C++ `[expr.delete]` non-`new` call such as `ALLOCA` passed to `delete`/`delete[]`).
        let is_non_heap_free = matches!(
            v.alloc_origin,
            AllocOrigin::Stack | AllocOrigin::GlobalOrLit
        ) || (v.alloc_origin == AllocOrigin::CppNonNewCall
            && matches!(
                free_kind,
                FreeKind::CppDeleteScalar | FreeKind::CppDeleteArray
            ))
            || (v.may_be_non_heap
                && matches!(
                    free_kind,
                    FreeKind::CFree | FreeKind::CppDeleteScalar | FreeKind::CppDeleteArray
                ));
        if ctx.emit_findings
            && !ctx.in_top_level
            && is_non_heap_free
            && !matches!(v.typestate, Typestate::Freed | Typestate::MaybeFreed)
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::FreeNonHeap,
                rule_tag: "free_non_heap".to_string(),
                span,
                line_override: None,
                message: format!(
                    "Layer A CWE-590: deallocating non-heap ({:?}) memory `{k}`",
                    v.alloc_origin
                ),
            });
        }
        // CWE-762: Mismatched allocation/deallocation routine (`malloc`/`new`/`new[]` vs `free`/`delete`/`delete[]`).
        if ctx.emit_findings
            && !ctx.in_top_level
            && !matches!(v.typestate, Typestate::Freed | Typestate::MaybeFreed)
        {
            let mismatch = matches!(
                (free_kind, v.alloc_origin),
                (
                    FreeKind::CFree,
                    AllocOrigin::HeapNewScalar | AllocOrigin::HeapNewArray,
                ) | (
                    FreeKind::CppDeleteScalar,
                    AllocOrigin::HeapMalloc | AllocOrigin::HeapNewArray,
                ) | (
                    FreeKind::CppDeleteArray,
                    AllocOrigin::HeapMalloc | AllocOrigin::HeapNewScalar,
                )
            );
            if mismatch {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::MismatchedAllocFree,
                    rule_tag: "mismatched_alloc_free".to_string(),
                    span,
                    line_override: None,
                    message: format!(
                        "Layer A CWE-762: `{k}` allocated with {:?} deallocated with {:?}",
                        v.alloc_origin, free_kind
                    ),
                });
            }
        }
        if ctx.emit_findings
            && v.is_heap_alloc
            && let Typestate::Live { offset_elems, .. } = &v.typestate
            && let Some(m) = offset_elems.must
            && (m.lo > 0 || m.hi < 0)
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::FreeNonBasePointer,
                rule_tag: "free_not_at_start".to_string(),
                span,
                line_override: None,
                message: format!(
                    "Layer A CWE-761: `free({k})` called at non-zero allocation offset [{}, {}]",
                    m.lo, m.hi
                ),
            });
        }
        if ctx.emit_findings
            && (v.typestate == Typestate::Freed
                || (!env.in_conditional_branch && v.typestate == Typestate::MaybeFreed))
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::DoubleFree,
                rule_tag: "double_free".to_string(),
                span,
                line_override: None,
                message: format!("Layer A must-bug: double free of `{k}`"),
            });
        }
        let aid = v.alloc_id;
        v.typestate = Typestate::Freed;
        v.heap_escaped = true;
        let updated = v.clone();
        env.set_var_with_worlds(k, updated);
        if let Some(id) = aid {
            mark_alloc_freed_aliases(id, env);
        }
    }
}

pub(super) fn check_pointer_deref(
    pv: &AbstractVal,
    ptr_expr: &HirExpr,
    span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    if !matches!(ctx.language, "c" | "cpp") {
        return;
    }
    match &pv.typestate {
        Typestate::Uninit
            if !env.suppress_uninit
                && expr_key(ptr_expr).is_some_and(|k| {
                    env.local_vars.contains(&k)
                        && !env.addr_or_cond_assigned.contains(&k)
                        && !env.written_in_any_branch.contains(&k)
                }) =>
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::UninitRead,
                rule_tag: "uninit_ptr_deref".to_string(),
                span,
                line_override: None,
                message: "Layer A CWE-457: dereference of uninitialized pointer".to_string(),
            });
        }
        Typestate::Null => {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::NullDeref,
                rule_tag: "null_deref".to_string(),
                span,
                line_override: None,
                message: "Layer A must-bug: dereference of guaranteed NULL pointer".to_string(),
            });
        }
        Typestate::Freed => {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::UseAfterFree,
                rule_tag: "use_after_free".to_string(),
                span,
                line_override: None,
                message: "Layer A must-bug: use-after-free dereference".to_string(),
            });
        }
        Typestate::MaybeNull {
            from_malloc: true, ..
        } if pv.from_calloc_unchecked && !pv.checked_nonnull && env.fn_has_dealloc => {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::NullDeref,
                rule_tag: "cwe690_calloc_unchecked_null".to_string(),
                span,
                line_override: None,
                message:
                    "Layer A CWE-690: unchecked calloc allocation dereferenced without NULL check"
                        .to_string(),
            });
        }
        Typestate::MaybeNull {
            from_malloc: true, ..
        } if ctx.strict_oom => {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::NullDeref,
                rule_tag: "malloc_unchecked_null".to_string(),
                span,
                line_override: None,
                message: "Strict-OOM: heap allocation dereferenced without NULL check".to_string(),
            });
        }
        Typestate::Live {
            offset_elems,
            cap_elems,
            ..
        } => {
            if let Some(raw_cap) = pv.typestate.raw_cap_elems_upper() {
                if let Some(off_must) = offset_elems.must
                    && ((off_must.lo < 0 && cap_elems.is_some() && raw_cap > 1)
                        || off_must.hi >= raw_cap)
                {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::BufferOverflow,
                        rule_tag: "oob_ptr_arith".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Layer A must-bug: pointer arithmetic offset [{}, {}] out of bounds for capacity {raw_cap}",
                            off_must.lo, off_must.hi
                        ),
                    });
                } else if !env.in_conditional_branch
                    && pv.has_neg_ptr_offset
                    && cap_elems.is_some()
                    && raw_cap > 1
                {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::BufferOverflow,
                        rule_tag: "oob_ptr_arith".to_string(),
                        span,
                        line_override: None,
                        message:
                            "Layer A CWE-124/127: dereferencing pointer with negative base offset"
                                .to_string(),
                    });
                } else if env.in_try_depth == 0
                    && pv.parse_witness
                    && let Some(fc) = pv.feasible_core
                    && ((fc.lo < 0 && cap_elems.is_some() && raw_cap > 1) || fc.hi >= raw_cap)
                {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::Epistemic,
                        violation: ViolationKind::BufferOverflow,
                        rule_tag: "oob_ptr_arith_witness".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Epistemic witness: unguarded parsed offset [{}, {}] can exceed pointer capacity {raw_cap}",
                            fc.lo, fc.hi
                        ),
                    });
                }
            }
        }
        _ => {
            if !env.in_conditional_branch && pv.has_neg_ptr_offset {
                ctx.findings.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::BufferOverflow,
                    rule_tag: "oob_ptr_arith".to_string(),
                    span,
                    line_override: None,
                    message: "Layer A CWE-124/127: dereferencing pointer with negative base offset"
                        .to_string(),
                });
            }
        }
    }

    if !pv.checked_nonnull
        && !matches!(pv.typestate, Typestate::Live { is_stack: true, .. })
        && let Some(k) = expr_key(ptr_expr)
    {
        env.derefed_before_null_check.entry(k).or_insert(span);
    }
}

pub(super) fn check_index_access(
    bv: &AbstractVal,
    base_expr: &HirExpr,
    idx_expr: &HirExpr,
    iv: &AbstractVal,
    span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    if !matches!(ctx.language, "c" | "cpp" | "java" | "csharp") {
        return;
    }
    check_pointer_deref(bv, base_expr, span, env, ctx);

    // In Java/C#, only run fixed-capacity array checks when `bv` is an array (not a String literal!).
    if matches!(ctx.language, "java" | "csharp") && bv.str_val.as_const().is_some() {
        return;
    }

    // R4 `L3` `CWE-129` `array_size` boundary (`if (data >= 0) { arr = new T[data]; } ... arr[0] = 5;`).
    if matches!(ctx.language, "java" | "csharp")
        && bv.min_cap_zero_witness
        && iv.num.must.is_some_and(|m| m.hi >= 0)
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::OutOfBoundsRead,
            rule_tag: "oob_index_zero_alloc_witness".to_string(),
            span,
            line_override: None,
            message: "Epistemic L3 CWE-129: array allocated with unguarded size >= 0 may have length 0 at index access"
                .to_string(),
        });
        return;
    }

    let Some(cap) = bv.typestate.cap_elems_upper() else {
        return;
    };

    if let Some(m) = iv.num.must
        && (m.lo < 0 || m.hi >= cap)
    {
        let violation = match bv.typestate {
            Typestate::Live {
                is_stack: false, ..
            }
            | Typestate::MaybeNull { .. } => ViolationKind::BufferOverflow,
            _ => ViolationKind::OutOfBoundsRead,
        };
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation,
            rule_tag: "oob_index".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A must-bug: array index [{}, {}] out of bounds for capacity {cap}",
                m.lo, m.hi
            ),
        });
        return;
    }

    // Java/C# finite concrete-constant `may` bounds exceeding known array range `[0, cap)` across branches
    // (e.g. `if (FLAG) data = 100; else data = 0;` or `if (FLAG) data = -1; else data = 0;`).
    if matches!(ctx.language, "java" | "csharp")
        && iv.num.must.is_none()
        && iv.num.may.lo > NEG_INF / 2
        && iv.num.may.hi < INF / 2
        && iv.num.may.lo <= iv.num.may.hi
        && ((iv.num.may.hi >= cap && !iv.checked_upper)
            || (iv.num.may.lo < 0 && !iv.checked_lower_nonneg))
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::OutOfBoundsRead,
            rule_tag: "oob_index_finite_may".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A CWE-129: finite feasible index range [{}, {}] exceeds fixed array capacity {cap}",
                iv.num.may.lo, iv.num.may.hi
            ),
        });
        return;
    }

    // CWE-131 / CWE-122 / CWE-193: feasible minimum allocation capacity across joined concrete allocations
    // (e.g. `if (cond) data = (int*)malloc(10); else data = (int*)malloc(40);` with `elem_size > 1`,
    // off-by-one NUL terminator `hi - lo == 1`, or a counted loop `0..hi` matching the larger branch's exact cap).
    let elem_sz_gt_1_or_off_by_one_or_exact_hi_loop = matches!(
        bv.typestate,
        Typestate::Live {
            elem_size: Some(es),
            ..
        } | Typestate::MaybeNull {
            elem_size: Some(es),
            ..
        } if es > 1
    ) || matches!(
        bv.typestate,
        Typestate::Live {
            cap_elems: Some(c),
            ..
        } | Typestate::MaybeNull {
            cap_elems: Some(c),
            ..
        } if c.may.hi - c.may.lo == 1
            || iv
                .num
                .must
                .is_some_and(|m| m.lo == 0 && m.hi + 1 == c.may.hi && c.may.lo < c.may.hi)
    );
    if matches!(ctx.language, "c" | "cpp")
        && elem_sz_gt_1_or_off_by_one_or_exact_hi_loop
        && !env.in_conditional_branch
        && let Some(min_cap) = bv.typestate.min_cap_elems_feasible()
        && let Some(m) = iv.num.must
        && m.hi >= min_cap
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::BufferOverflow,
            rule_tag: "oob_index_min_alloc".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A CWE-122/131: index [{}, {}] exceeds feasible minimum allocation capacity {min_cap}",
                m.lo, m.hi
            ),
        });
        return;
    }

    if env.in_try_depth == 0
        && iv.parse_witness
        && let Some(fc) = iv.feasible_core
        && (fc.lo < 0 || fc.hi >= cap)
    {
        let violation = match bv.typestate {
            Typestate::Live {
                is_stack: false, ..
            }
            | Typestate::MaybeNull { .. } => ViolationKind::BufferOverflow,
            _ => ViolationKind::OutOfBoundsRead,
        };
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation,
            rule_tag: "oob_index_witness".to_string(),
            span,
            line_override: None,
            message: format!(
                "Epistemic witness: unguarded parsed index [{}, {}] can exceed fixed array capacity {cap}",
                fc.lo, fc.hi
            ),
        });
        return;
    }

    if matches!(ctx.language, "c" | "cpp")
        && !env.in_conditional_branch
        && iv.is_c_zero_arg_int
        && !iv.checked_upper
        && !iv.opaque_guarded
        && iv.num.as_exact().is_none()
        && iv.num.may.hi >= cap
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::BufferOverflow,
            rule_tag: "oob_index_zero_arg_ext".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A CWE-121: unguarded 0-arg external integer index exceeds fixed array capacity {cap}"
            ),
        });
        return;
    }

    check_ax1_partial_index_guard(idx_expr, iv, cap, env, ctx.language, span, ctx.findings);
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ArithOverflowOp {
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy)]
pub(super) struct OverflowCtx {
    pub(super) op: ArithOverflowOp,
    pub(super) in_try_depth: usize,
    pub(super) target_bits: Option<u8>,
}

pub(super) fn check_signed_overflow(
    ctx: &mut AnalyzeContext<'_>,
    octx: OverflowCtx,
    lv: &AbstractVal,
    rv: &AbstractVal,
    out: &AbstractVal,
    span: Span,
) {
    let in_try_depth = octx.in_try_depth;
    let target_bits = octx.target_bits;
    let res = out.num;
    let feasible_core = out.feasible_core;
    let has_witness = out.parse_witness;
    let sem = ironoak_hir::language_semantics(ctx.language);
    if sem.default_int_bits.is_none()
        || matches!(
            sem.signed_int_overflow,
            IntOverflowBehavior::ArbitraryPrecision | IntOverflowBehavior::Float64
        )
    {
        return;
    }
    let is_float = |v: &AbstractVal| {
        v.hir_type
            .as_ref()
            .is_some_and(|t| matches!(t.kind, HirTypeKind::Float(_)))
    };
    if is_float(lv) || is_float(rv) {
        return;
    }
    let is_u = |v: &AbstractVal| {
        v.is_unsigned
            || v.hir_type
                .as_ref()
                .is_some_and(|t| t.is_signed_int() == Some(false) || raw_ty_is_unsigned(&t.raw))
    };
    let csharp_unsigned_bits: Option<u8> = if ctx.language == "csharp" && (is_u(lv) || is_u(rv)) {
        lv.hir_type
            .as_ref()
            .and_then(|t| match t.kind {
                HirTypeKind::UnsignedInt(b) if b > 0 => Some(b),
                _ => None,
            })
            .or_else(|| {
                rv.hir_type.as_ref().and_then(|t| match t.kind {
                    HirTypeKind::UnsignedInt(b) if b > 0 => Some(b),
                    _ => None,
                })
            })
    } else {
        None
    };
    let c_unsigned_underflow_exact = matches!(ctx.language, "c" | "cpp")
        && octx.op == ArithOverflowOp::Sub
        && is_u(lv)
        && lv.num.as_exact() == Some(0)
        && rv.num.must.is_some_and(|m| m.lo >= 1);
    let c_unsigned_max_exact = matches!(ctx.language, "c" | "cpp")
        && (is_u(lv) || is_u(rv))
        && (lv.num.as_exact() == Some(u32::MAX as i128)
            || rv.num.as_exact() == Some(u32::MAX as i128)
            || lv.num.as_exact() == Some(u64::MAX as i128)
            || rv.num.as_exact() == Some(u64::MAX as i128)
            || lv.may_hit_type_max
            || rv.may_hit_type_max
            || lv.may_hit_type_min
            || c_unsigned_underflow_exact);
    let c_unsigned_witness_bits: Option<u8> = if matches!(ctx.language, "c" | "cpp")
        && (has_witness || c_unsigned_max_exact)
        && (is_u(lv) || is_u(rv))
    {
        let b = if lv.is_64bit || rv.is_64bit || target_bits == Some(64) {
            64u8
        } else {
            target_bits.unwrap_or(32u8)
        };
        Some(b)
    } else {
        None
    };
    let rust_unsigned_witness_bits: Option<u8> = if ctx.language == "rust"
        && has_witness
        && !lv.checked_upper
        && !rv.checked_upper
        && (is_u(lv) || is_u(rv))
    {
        lv.hir_type
            .as_ref()
            .and_then(|t| match t.kind {
                HirTypeKind::UnsignedInt(b) if b > 0 => Some(b),
                _ => None,
            })
            .or_else(|| {
                rv.hir_type.as_ref().and_then(|t| match t.kind {
                    HirTypeKind::UnsignedInt(b) if b > 0 => Some(b),
                    _ => None,
                })
            })
    } else {
        None
    };
    let eff_unsigned_bits = csharp_unsigned_bits
        .or(c_unsigned_witness_bits)
        .or(rust_unsigned_witness_bits);
    if (is_u(lv) || is_u(rv)) && eff_unsigned_bits.is_none() {
        return;
    }
    let default_bits = sem.default_int_bits.unwrap_or(32);
    let (bits, t_min, t_max): (u8, i128, i128) = if let Some(ubits) = eff_unsigned_bits {
        let umax = match ubits {
            8 => u8::MAX as i128,
            16 => u16::MAX as i128,
            64 => u64::MAX as i128,
            _ => u32::MAX as i128,
        };
        (ubits, 0, umax)
    } else {
        // JLS §5.6.2 / ECMA-334 / ISO C11 §6.3.1.1 Integer Promotion:
        // binary arithmetic without a narrower target cast/LHS promotes sub-int operands to `default_bits` (32)!
        let b = if lv.is_64bit || rv.is_64bit || target_bits == Some(64) {
            64u8
        } else if let Some(tb) = target_bits {
            tb
        } else {
            let inferred = match (lv.signed_bits, rv.signed_bits) {
                (Some(a), Some(b)) => a.max(b),
                (Some(a), None) | (None, Some(a)) => a,
                (None, None) => default_bits,
            };
            if ctx.language == "go" {
                inferred
            } else {
                inferred.max(default_bits)
            }
        };
        let (mn, mx): (i128, i128) = match b {
            8 => (i8::MIN as i128, i8::MAX as i128),
            16 => (i16::MIN as i128, i16::MAX as i128),
            64 => (i64::MIN as i128, i64::MAX as i128),
            _ => (i32::MIN as i128, i32::MAX as i128),
        };
        (b, mn, mx)
    };
    if let Some(m) = res.must
        && (m.hi > t_max || m.lo < t_min)
        && (!c_unsigned_max_exact || c_unsigned_underflow_exact || m.hi > t_max)
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::SignedIntOverflow,
            rule_tag: format!("int_overflow_i{bits}"),
            span,
            line_override: None,
            message: format!(
                "Layer A must-bug: signed {bits}-bit integer overflow [{}, {}] exceeds [{t_min}, {t_max}]",
                m.lo, m.hi
            ),
        });
        return;
    }
    if in_try_depth == 0 && res.must.is_none() {
        let lv_matches_width = lv.signed_bits.unwrap_or(bits) >= bits
            || target_bits.is_some_and(|tb| lv.signed_bits == Some(tb));
        let rv_matches_width = rv.signed_bits.unwrap_or(bits) >= bits
            || target_bits.is_some_and(|tb| rv.signed_bits == Some(tb));
        let limit_witness = match octx.op {
            ArithOverflowOp::Add => {
                (lv.may_hit_type_max && lv_matches_width && rv.num.must.is_some_and(|m| m.lo >= 1))
                    || (rv.may_hit_type_max
                        && rv_matches_width
                        && lv.num.must.is_some_and(|m| m.lo >= 1))
            }
            ArithOverflowOp::Sub => {
                lv.may_hit_type_min && lv_matches_width && rv.num.must.is_some_and(|m| m.lo >= 1)
            }
            ArithOverflowOp::Mul => {
                ((lv.may_hit_type_max || lv.may_hit_type_min)
                    && lv_matches_width
                    && rv.num.must.is_some_and(|m| m.lo >= 2 || m.hi <= -2))
                    || ((rv.may_hit_type_max || rv.may_hit_type_min)
                        && rv_matches_width
                        && lv.num.must.is_some_and(|m| m.lo >= 2 || m.hi <= -2))
                    || (lv.may_hit_type_max && rv.may_hit_type_max && lv_matches_width)
                    || (lv.may_hit_type_min && rv.may_hit_type_min && lv_matches_width)
            }
        };
        if limit_witness {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::Epistemic,
                violation: ViolationKind::SignedIntOverflow,
                rule_tag: format!("int_overflow_limit_witness_i{bits}"),
                span,
                line_override: None,
                message: format!(
                    "Epistemic witness: unguarded feasible {bits}-bit type limit constant overflows [{t_min}, {t_max}]"
                ),
            });
            return;
        }
    }
    if in_try_depth == 0
        && has_witness
        && let Some(fc) = feasible_core
        && (fc.hi > t_max || fc.lo < t_min)
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::SignedIntOverflow,
            rule_tag: format!("int_overflow_witness_i{bits}"),
            span,
            line_override: None,
            message: format!(
                "Epistemic witness: unguarded parsed {bits}-bit integer arithmetic [{}, {}] can exceed [{t_min}, {t_max}]",
                fc.lo, fc.hi
            ),
        });
    }
}

pub(super) fn check_div_zero(
    ctx: &mut AnalyzeContext<'_>,
    denom: &AbstractVal,
    env: &Env,
    span: Span,
) {
    if !denom.checked_nonzero
        && (denom.is_exact_zero_float || denom.num.must.is_some_and(|m| m.as_exact() == Some(0)))
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::DivisionByZero,
            rule_tag: "div_zero".to_string(),
            span,
            line_override: None,
            message: "Layer A must-bug: division by exact zero (0 or 0.0)".to_string(),
        });
        return;
    }
    if env.in_try_depth == 0
        && denom.parse_witness
        && !denom.checked_nonzero
        && let Some(fc) = denom.feasible_core
        && fc.lo <= 0
        && fc.hi >= 0
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::DivisionByZero,
            rule_tag: "div_zero_witness".to_string(),
            span,
            line_override: None,
            message: "Epistemic witness: unguarded parsed denominator can be zero".to_string(),
        });
        return;
    }
    check_ax6_div_zero(denom, env, ctx.language, span, ctx.findings);
}

/// Round 9 CWE-197: Narrowing primitive cast (`(byte)`, `(short)`, `(sbyte)`, `(float)`)
/// with feasible out-of-range value or unguarded `W1`/`W2` parse witness.
/// Strictly abstains on `(char)` (R6 Gate 4) and guarded values.
pub(super) fn check_numeric_truncation(
    v: &AbstractVal,
    dest_ty: &HirType,
    span: Span,
    ctx: &mut AnalyzeContext<'_>,
) {
    if dest_ty.is_pointer() || dest_ty.is_array() {
        return;
    }
    let src_is_float = v
        .hir_type
        .as_ref()
        .is_some_and(|t| matches!(t.kind, HirTypeKind::Float(_)));
    let (dest_bits, dest_min, dest_max): (u8, i128, i128) = match dest_ty.kind {
        HirTypeKind::SignedInt(8) => (8, i8::MIN as i128, i8::MAX as i128),
        HirTypeKind::Char if matches!(ctx.language, "c" | "cpp") => {
            (8, i8::MIN as i128, i8::MAX as i128)
        }
        HirTypeKind::SignedInt(16) => (16, i16::MIN as i128, i16::MAX as i128),
        HirTypeKind::SignedInt(32) => (32, i32::MIN as i128, i32::MAX as i128),
        HirTypeKind::SignedInt(64) if src_is_float => (64, i64::MIN as i128, i64::MAX as i128),
        HirTypeKind::UnsignedInt(8) if ctx.language == "csharp" => (8, 0, u8::MAX as i128),
        HirTypeKind::UnsignedInt(16) if ctx.language == "csharp" => (16, 0, u16::MAX as i128),
        HirTypeKind::UnsignedInt(32) if ctx.language == "csharp" => (32, 0, u32::MAX as i128),
        HirTypeKind::UnsignedInt(64) if ctx.language == "csharp" && src_is_float => {
            (64, 0, u64::MAX as i128)
        }
        HirTypeKind::Float(32) => (32, -(i32::MAX as i128), i32::MAX as i128),
        _ => return,
    };
    let is_float_to_int = src_is_float
        && matches!(
            dest_ty.kind,
            HirTypeKind::SignedInt(_) | HirTypeKind::UnsignedInt(_)
        );
    let src_bits: u8 = if let Some(ref sty) = v.hir_type {
        match sty.kind {
            HirTypeKind::SignedInt(b) | HirTypeKind::UnsignedInt(b) | HirTypeKind::Float(b)
                if b > 0 =>
            {
                b
            }
            HirTypeKind::SignedInt(0) => 32,
            HirTypeKind::UnsignedInt(0) => 64,
            _ => {
                if v.is_64bit {
                    64
                } else {
                    v.signed_bits.unwrap_or(0)
                }
            }
        }
    } else if v.is_64bit {
        64
    } else {
        v.signed_bits.unwrap_or(0)
    };
    if !is_float_to_int && src_bits <= dest_bits {
        return;
    }
    if v.checked_upper && v.checked_lower_nonneg {
        return;
    }
    // Class A-f32: IEEE-754 `double` -> `float` (`f64` -> `f32`) narrowing cast when value exceeds `f32::MAX`
    // (including `float.MaxValue + 5`, `double.MaxValue`, or unguarded external/parsed `double`).
    if dest_ty.kind == HirTypeKind::Float(32) && src_is_float && src_bits >= 64 {
        if v.exceeds_f32_max
            || v.float_const
                .is_some_and(|fv| fv.is_infinite() || fv.abs() > f32::MAX as f64)
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::NumericTruncation,
                rule_tag: "numeric_truncation_f64_to_f32".to_string(),
                span,
                line_override: None,
                message: "Layer A CWE-197: narrowing IEEE-754 f64 value exceeding f32::MAX to f32"
                    .to_string(),
            });
            return;
        }
        if (v.parse_witness || v.is_static_ext_float)
            && !v.checked_upper
            && !v.checked_lower_nonneg
            && v.num.as_exact().is_none()
            && v.float_const.is_none()
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::Epistemic,
                violation: ViolationKind::NumericTruncation,
                rule_tag: "numeric_truncation_f64_to_f32_witness".to_string(),
                span,
                line_override: None,
                message: "Epistemic CWE-197: unguarded external IEEE-754 f64 value narrowed to f32"
                    .to_string(),
            });
            return;
        }
    }
    // Class A-float: IEEE-754 constant float/double exceeding integer target range
    // (e.g. `double data = float.MaxValue + 5; (byte)data;` or `float data = long.MaxValue + 5f; (long)data;`).
    if is_float_to_int
        && ((v.exceeds_i64_max && dest_bits <= 64)
            || v.float_const
                .is_some_and(|fv| fv.is_infinite() || fv < dest_min as f64 || fv > dest_max as f64))
    {
        let fv = v.float_const.unwrap_or(f64::INFINITY);
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::NumericTruncation,
            rule_tag: "numeric_truncation_float".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A CWE-197: narrowing IEEE-754 floating-point constant {fv:e} to {dest_bits}-bit integer [{dest_min}, {dest_max}]"
            ),
        });
        return;
    }
    // Class A-static-ext-float: unguarded 0-arg static external float/double narrowed to fixed-width int
    // (e.g. `double data = IO.GetRandomDouble(); (byte)data;`).
    if is_float_to_int
        && v.is_static_ext_float
        && !v.checked_upper
        && !v.checked_lower_nonneg
        && v.num.as_exact().is_none()
        && v.float_const.is_none()
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::NumericTruncation,
            rule_tag: "numeric_truncation_ext_float".to_string(),
            span,
            line_override: None,
            message: format!(
                "Epistemic CWE-197: unguarded external IEEE-754 float narrowed to {dest_bits}-bit integer [{dest_min}, {dest_max}]"
            ),
        });
        return;
    }
    // Class A: concrete out-of-range constant (or joined finite concrete constants in C/C++, e.g. `[-1, 32772]`,
    // or Java/C# explicit limit-constant expressions like `byte.MaxValue + 5` joined across `_09`..`_14`;
    // require extreme limit magnitude >= 32767 in C/C++ so intentional byte masks like `(int8_t)0xff` never FP).
    let finite_iv = v.num.must.or(
        if (matches!(ctx.language, "c" | "cpp")
            || (matches!(ctx.language, "java" | "csharp") && v.from_limit_const))
            && !v.checked_upper
            && v.num.may.lo > NEG_INF / 2
            && v.num.may.hi < INF / 2
            && v.num.may.lo <= v.num.may.hi
        {
            Some(v.num.may)
        } else {
            None
        },
    );
    if let Some(m) = finite_iv
        && (m.lo < dest_min || m.hi > dest_max)
    {
        if matches!(ctx.language, "c" | "cpp")
            && !v.from_limit_const
            && m.lo > -(i16::MAX as i128)
            && m.hi < i16::MAX as i128
        {
            return;
        }
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::NumericTruncation,
            rule_tag: "numeric_truncation".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A CWE-197: narrowing {src_bits}-bit value [{}, {}] to {dest_bits}-bit target [{dest_min}, {dest_max}]",
                m.lo, m.hi
            ),
        });
        return;
    }
    // Class B: unguarded W1/W2 parse witness exceeding target width (including IEEE-754 float->int!).
    if v.parse_witness
        && !v.checked_upper
        && let Some(fc) = v.feasible_core
        && (fc.lo < dest_min || fc.hi > dest_max || is_float_to_int)
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::NumericTruncation,
            rule_tag: "numeric_truncation_witness".to_string(),
            span,
            line_override: None,
            message: format!(
                "Epistemic CWE-197: unguarded parsed {src_bits}-bit value [{}, {}] narrowed to {dest_bits}-bit target [{dest_min}, {dest_max}]",
                fc.lo, fc.hi
            ),
        });
    }
}

/// Round 9 CWE-789: Uncontrolled allocation size (`new T[data]`, `malloc(data)`, single-int `new Ctor(data)`).
pub(super) fn check_uncontrolled_alloc_size(
    sz_v: &AbstractVal,
    span: Span,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    if env.in_try_depth > 0 || sz_v.checked_upper {
        return;
    }
    if let Some(m) = sz_v.num.must
        && (m.lo < 0 || m.hi >= i32::MAX as i128)
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::UncontrolledAllocSize,
            rule_tag: "uncontrolled_alloc_size".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A CWE-789: uncontrolled allocation size [{}, {}]",
                m.lo, m.hi
            ),
        });
        return;
    }
    if sz_v.may_hit_type_max {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::UncontrolledAllocSize,
            rule_tag: "uncontrolled_alloc_size_limit_witness".to_string(),
            span,
            line_override: None,
            message:
                "Epistemic CWE-789: unguarded feasible type-MAX allocation size lacks upper bound"
                    .to_string(),
        });
        return;
    }
    if sz_v.parse_witness
        && let Some(fc) = sz_v.feasible_core
        && (fc.lo < 0 || fc.hi >= 65_536)
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::UncontrolledAllocSize,
            rule_tag: "uncontrolled_alloc_size_witness".to_string(),
            span,
            line_override: None,
            message: format!(
                "Epistemic CWE-789: unguarded parsed allocation size [{}, {}] lacks upper bound",
                fc.lo, fc.hi
            ),
        });
    } else if sz_v.is_c_zero_arg_size {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::UncontrolledAllocSize,
            rule_tag: "uncontrolled_alloc_size_witness".to_string(),
            span,
            line_override: None,
            message: "Epistemic CWE-789: unguarded external size_t allocation lacks upper bound"
                .to_string(),
        });
    }
}

/// Round 9 CWE-400: Uncontrolled loop bound (`for (i = 0; i < count; i++)` with unguarded `W1`/`W2` or `MAX_VALUE`).
pub(super) fn check_uncontrolled_loop_bound(
    cond: &HirExpr,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    if env.in_try_depth > 0 {
        return;
    }
    let HirExpr::Binary {
        op: op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge),
        left,
        right,
        span,
    } = cond
    else {
        return;
    };
    let bound_expr = match op {
        BinOp::Lt | BinOp::Le => right.as_ref(),
        BinOp::Gt | BinOp::Ge => left.as_ref(),
        _ => return,
    };
    let Some(bk) = expr_key(bound_expr) else {
        return;
    };
    let Some(bv) = env.vars.get(&bk) else {
        return;
    };
    if bv.checked_upper {
        return;
    }
    if let Some(m) = bv.num.must
        && m.hi >= i32::MAX as i128
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::UncontrolledLoopBound,
            rule_tag: "uncontrolled_loop_bound".to_string(),
            span: *span,
            line_override: None,
            message: format!(
                "Layer A CWE-400: loop bound `{bk}` has extreme constant upper value {}",
                m.hi
            ),
        });
        return;
    }
    if bv.parse_witness
        && !matches!(ctx.language, "javascript" | "typescript")
        && let Some(fc) = bv.feasible_core
        && fc.hi >= 65_536
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::UncontrolledLoopBound,
            rule_tag: "uncontrolled_loop_bound_witness".to_string(),
            span: *span,
            line_override: None,
            message: format!(
                "Epistemic CWE-400: unguarded parsed loop bound `{bk}` (up to {}) lacks upper limit",
                fc.hi
            ),
        });
    }
}

/// Clears `points_to_uninit` and `points_to_uninit_ptr` on all pointers in `env.vars` currently pointing to `target`.
pub(super) fn clear_points_to_uninit_for(target: &str, env: &mut Env) {
    for v in env.vars.values_mut() {
        if v.points_to_uninit.as_deref() == Some(target) {
            v.points_to_uninit = None;
        }
        if v.points_to_uninit_ptr.as_deref() == Some(target) {
            v.points_to_uninit_ptr = None;
        }
    }
}

/// ISO C CWE-121: Checks struct/union member access through a pointer cast from a strictly smaller fixed buffer
/// (`char buf[10]; S *p = (S *)buf; ret = p->c;` where `offsetof(S, c) + sizeof(p->c) > 10`).
pub(super) fn check_c_struct_cast_small_buf(
    bv: &AbstractVal,
    field: &str,
    span: Span,
    ctx: &mut AnalyzeContext<'_>,
) {
    if let Some(buf_bytes) = bv.cast_from_buf_bytes
        && let Some(ref struct_name) = bv.class_name
        && let Some((_off, end_byte)) = ctx.summaries.structs.field_byte_range(struct_name, field)
        && end_byte > buf_bytes
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::BufferOverflow,
            rule_tag: "c_struct_cast_small_buf".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A ISO C CWE-121: field `{struct_name}.{field}` ends at byte {end_byte}, exceeding cast buffer size {buf_bytes}"
            ),
        });
    }
}

/// Layer A pure-spec `CWE-476`: unguarded dereference of a potentially-null finite lookup or regex match.
pub(super) fn check_maybe_null_lookup_deref(
    bv: &AbstractVal,
    base_span: Span,
    access_span: Span,
    optional: bool,
    ctx: &mut AnalyzeContext<'_>,
) {
    if !bv.maybe_null_lookup || bv.checked_nonnull || bv.opaque_guarded || optional {
        return;
    }
    if let Some(between) = ctx
        .graph_file
        .source
        .get(base_span.end as usize..access_span.end as usize)
    {
        let trimmed = between.trim_start();
        if trimmed.starts_with("?.")
            || trimmed.starts_with("?[")
            || (ctx.language != "typescript" && trimmed.starts_with('!'))
        {
            return;
        }
    }
    ctx.findings.push(RawFinding {
        layer: AnalysisLayer::CoreDualWpds,
        violation: ViolationKind::NullDeref,
        rule_tag: "finite_lookup_null_deref".to_string(),
        span: access_span,
        line_override: None,
        message: "Layer A CWE-476: potentially-null finite lookup or regex match dereferenced without null guard"
            .to_string(),
    });
}
