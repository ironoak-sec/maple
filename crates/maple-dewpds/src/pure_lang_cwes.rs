//! Pure Language-Specification Layer A CWE Oracles — ZERO stdlib/framework names!
//!
//! - `CWE-674`: Unconditional self-recursion with zero base-case return.
//! - `CWE-835`: Pure-CPU infinite loop (zero exits, zero external/I/O calls).
//! - `CWE-617`: Unconditionally reachable `assert(0)` / `assert(false)`.
//! - `CWE-843a`: In-repo function-pointer call arity or hard ABI-kind mismatch (`void* <-> T*` allowed).
//! - `CWE-134`: Self-witnessing variadic format polymorphism (intra-file AND whole-workspace!).
//! - `EAP-RP` (`CWE-667`): 4-axiom Dyck-1 double-lock & whole-workspace AB-BA lock-order deadlock cycles.

use std::collections::{BTreeMap, BTreeSet};

use ironoak_hir::{
    AssignOp, BinOp, HirExpr, HirFile, HirFn, HirLiteral, HirStmt, HirTarget, HirType, HirTypeKind,
    HirVisibility, Span, UnaryOp, parse_type,
};
use maple_core::axioms::{
    is_assert_kw, is_c_alloc, is_c_free, is_null_ident, is_receiver_ident, is_string_type_name,
    strip_c_type_qualifier_prefix,
};
use maple_core::{AnalysisLayer, CodeGraph, ViolationKind, is_test_path};

use crate::csmi::parse_format_literal;
use crate::domain::{AbstractVal, Provenance};
use crate::epistemic::{RawFinding, expr_key};

/// Workspace-wide 4-axiom EAP-RP lock/unlock pairs and lock-order edges.
#[derive(Clone, Debug, Default)]
pub struct LockGraph {
    /// Witnessed `(acquire_fn, release_fn)` pairs discovered purely structurally (`L != U`).
    pub pairs: BTreeSet<(String, String)>,
    /// Named global/static mutex variables seen in C/C++ files.
    pub global_locks: BTreeSet<String>,
    /// Directed lock-nesting edges `(held_lock, acquired_lock)` with `(file_id, fn_name, span)`.
    pub order_edges: BTreeMap<(String, String), (usize, String, Span)>,
    /// Workspace functions that acquire or release a global lock (`fn_name -> touched lock vars`).
    pub fn_touched_locks: BTreeMap<String, BTreeSet<String>>,
}

/// Workspace-wide generalized `EAP-RP` value-returning resource-family graph (`CWE-404` & `CWE-675`).
#[derive(Clone, Debug, Default)]
pub struct ResourceGraph {
    pub pairs: BTreeSet<(String, String)>,
    pub votes: BTreeMap<(String, String), usize>,
    pub acquire_family: BTreeMap<String, String>,
    pub release_family: BTreeMap<String, String>,
    pub consecutive_in_nontest: BTreeSet<String>,
    pub(crate) inrepo_accessors: BTreeSet<String>,
    pub(crate) inrepo_rel_param_types: BTreeMap<String, BTreeSet<String>>,
}

/// Run file-level pure structural Layer A checks (`CWE-674`, `CWE-835`, `EAP-RP` double-lock).
pub fn run_structural_layer_a_checks(
    hir: &HirFile,
    lock_graph: &LockGraph,
    findings: &mut Vec<RawFinding>,
) {
    if !matches!(hir.language, "c" | "cpp") {
        return;
    }
    for f in &hir.functions {
        check_unconditional_recursion(f, findings);
        check_pure_cpu_infinite_loops(&f.body, findings);
        check_intra_double_lock(&f.body, lock_graph, findings);
    }
}

/// CWE-674: Unconditional self-recursion with zero base-case return/exit before the recursive call.
/// Requires exact arity match, skips ALL-CAPS C/C++ macro wrappers, and for class methods
/// requires an explicit receiver call (`this->m(...)` / `self.m(...)`) rather than an unqualified free call.
fn check_unconditional_recursion(f: &HirFn, out: &mut Vec<RawFinding>) {
    let expected_arity = f.params.len();
    let is_method = f.class_name.is_some() || f.is_method;
    for st in &f.body {
        match st {
            HirStmt::If { .. } | HirStmt::Switch { .. } | HirStmt::Return { value: None, .. } => {
                return;
            }
            HirStmt::Return { value: Some(e), .. } => {
                if let Some(sp) = expr_unconditionally_calls(e, &f.name, expected_arity, is_method)
                {
                    out.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::UnconditionalRecursion,
                        rule_tag: "unconditional_recursion".to_string(),
                        span: sp,
                        line_override: None,
                        message: format!(
                            "Layer A must-bug: function `{}` unconditionally recurses with zero base case",
                            f.name
                        ),
                    });
                }
                return;
            }
            HirStmt::Expr { expr, .. }
            | HirStmt::Assign { value: expr, .. }
            | HirStmt::VarDecl {
                init: Some(expr), ..
            } => {
                if let Some(sp) =
                    expr_unconditionally_calls(expr, &f.name, expected_arity, is_method)
                {
                    out.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::UnconditionalRecursion,
                        rule_tag: "unconditional_recursion".to_string(),
                        span: sp,
                        line_override: None,
                        message: format!(
                            "Layer A must-bug: function `{}` unconditionally recurses with zero base case",
                            f.name
                        ),
                    });
                    return;
                }
            }
            _ => {}
        }
    }
}

fn is_all_caps_macro_name(name: &str) -> bool {
    let mut uppers = 0usize;
    for ch in name.chars() {
        if ch.is_ascii_lowercase() {
            return false;
        }
        if ch.is_ascii_uppercase() {
            uppers += 1;
        }
    }
    uppers >= 2
}

fn expr_unconditionally_calls(
    expr: &HirExpr,
    fn_name: &str,
    expected_arity: usize,
    is_method: bool,
) -> Option<Span> {
    match expr {
        HirExpr::Call {
            callee, args, span, ..
        } => {
            match callee.as_ref() {
                HirExpr::Ident { name, .. } => {
                    // Never treat calls wrapped inside an ALL-CAPS C/C++ macro (`FMT_POSIX_CALL(...)`) as self-recursion.
                    if is_all_caps_macro_name(name) {
                        return None;
                    }
                    if !is_method && name == fn_name && args.len() == expected_arity {
                        return Some(*span);
                    }
                }
                HirExpr::Field { base, field, .. } => {
                    if is_method
                        && field == fn_name
                        && args.len() == expected_arity
                        && let HirExpr::Ident { name: recv, .. } = base.as_ref()
                        && is_receiver_ident(recv)
                    {
                        return Some(*span);
                    }
                }
                _ => {}
            }
            for a in args {
                if let Some(sp) =
                    expr_unconditionally_calls(&a.value, fn_name, expected_arity, is_method)
                {
                    return Some(sp);
                }
            }
            None
        }
        HirExpr::Binary {
            op: BinOp::And | BinOp::Or,
            left,
            ..
        } => expr_unconditionally_calls(left, fn_name, expected_arity, is_method),
        HirExpr::Binary { left, right, .. } => {
            expr_unconditionally_calls(left, fn_name, expected_arity, is_method)
                .or_else(|| expr_unconditionally_calls(right, fn_name, expected_arity, is_method))
        }
        HirExpr::Unary { operand, .. } | HirExpr::Cast { expr: operand, .. } => {
            expr_unconditionally_calls(operand, fn_name, expected_arity, is_method)
        }
        _ => None,
    }
}

/// CWE-835: Pure-CPU infinite loop (`while (1)` / `for (;;)` with zero break/return/goto/throw
/// AND zero external/I/O function calls).
fn check_pure_cpu_infinite_loops(stmts: &[HirStmt], out: &mut Vec<RawFinding>) {
    for st in stmts {
        match st {
            HirStmt::Loop {
                cond,
                iter_var: None,
                body,
                span,
                ..
            } => {
                let always_true = match cond {
                    None => true,
                    Some(HirExpr::Lit {
                        value: HirLiteral::Bool(true),
                        ..
                    }) => true,
                    Some(HirExpr::Lit {
                        value: HirLiteral::Int(n),
                        ..
                    }) if *n != 0 => true,
                    _ => false,
                };
                if always_true && !body.is_empty() && loop_body_is_pure_cpu_no_exit(body) {
                    out.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::InfiniteLoop,
                        rule_tag: "infinite_loop_pure_cpu".to_string(),
                        span: *span,
                        line_override: None,
                        message: "Layer A must-bug: pure-CPU infinite loop with zero exit paths and zero external/I/O calls".to_string(),
                    });
                }
                check_pure_cpu_infinite_loops(body, out);
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                check_pure_cpu_infinite_loops(then_body, out);
                check_pure_cpu_infinite_loops(else_body, out);
            }
            HirStmt::Block { stmts: inner, .. } => {
                check_pure_cpu_infinite_loops(inner, out);
            }
            _ => {}
        }
    }
}

fn loop_body_is_pure_cpu_no_exit(stmts: &[HirStmt]) -> bool {
    for st in stmts {
        match st {
            HirStmt::Break { .. }
            | HirStmt::Return { .. }
            | HirStmt::Goto { .. }
            | HirStmt::Throw { .. } => return false,
            HirStmt::Expr { expr, .. }
            | HirStmt::Assign { value: expr, .. }
            | HirStmt::VarDecl {
                init: Some(expr), ..
            } => {
                if expr_has_any_call_or_raw(expr) {
                    return false;
                }
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_has_any_call_or_raw(cond)
                    || !loop_body_is_pure_cpu_no_exit(then_body)
                    || !loop_body_is_pure_cpu_no_exit(else_body)
                {
                    return false;
                }
            }
            HirStmt::Loop { cond, body, .. } => {
                if cond.as_ref().is_some_and(expr_has_any_call_or_raw)
                    || !loop_body_is_pure_cpu_no_exit(body)
                {
                    return false;
                }
            }
            HirStmt::Block { stmts: inner, .. } => {
                if !loop_body_is_pure_cpu_no_exit(inner) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

fn expr_has_any_call_or_raw(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Call { .. } | HirExpr::Raw { .. } | HirExpr::Delete { .. } => true,
        HirExpr::Binary { left, right, .. } => {
            expr_has_any_call_or_raw(left) || expr_has_any_call_or_raw(right)
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. }
        | HirExpr::AddressOf { expr: operand, .. } => expr_has_any_call_or_raw(operand),
        HirExpr::Index { base, index, .. } => {
            expr_has_any_call_or_raw(base) || expr_has_any_call_or_raw(index)
        }
        HirExpr::Field { base, .. } => expr_has_any_call_or_raw(base),
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            expr_has_any_call_or_raw(cond)
                || expr_has_any_call_or_raw(then_expr)
                || expr_has_any_call_or_raw(else_expr)
        }
        _ => false,
    }
}

/// Collects 1-arg `f(&m)` calls embedded in an expression (e.g. `int rc = lock(&m);`, `if (lock(&m) == 0)`).
fn collect_addr_calls_in_expr(expr: &HirExpr, seq: &mut Vec<(String, String, Span)>) {
    match expr {
        HirExpr::Call {
            callee, args, span, ..
        } => {
            if args.len() == 1
                && let HirExpr::Ident { name: fn_name, .. } = callee.as_ref()
                && let HirExpr::AddressOf { expr: inner, .. } = &args[0].value
                && let Some(lval) = expr_key(inner)
            {
                seq.push((fn_name.clone(), lval, *span));
            }
            collect_addr_calls_in_expr(callee, seq);
            for a in args {
                collect_addr_calls_in_expr(&a.value, seq);
            }
        }
        HirExpr::Binary { left, right, .. } => {
            collect_addr_calls_in_expr(left, seq);
            collect_addr_calls_in_expr(right, seq);
        }
        HirExpr::Unary { operand: inner, .. }
        | HirExpr::Cast { expr: inner, .. }
        | HirExpr::Deref { expr: inner, .. }
        | HirExpr::AddressOf { expr: inner, .. } => collect_addr_calls_in_expr(inner, seq),
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_addr_calls_in_expr(cond, seq);
            collect_addr_calls_in_expr(then_expr, seq);
            collect_addr_calls_in_expr(else_expr, seq);
        }
        _ => {}
    }
}

/// Collects linear 1-arg `f(&m)` statement calls within a single statement list (WITHOUT descending into branches).
/// Kept strictly to standalone expression statements so `build_workspace_lock_graph` only discovers
/// true Dyck-1 `(L, U)` lock/unlock pairs and never turns status-returning helpers into false pairs.
fn extract_linear_addr_calls(stmts: &[HirStmt]) -> Vec<(String, String, Span)> {
    let mut seq = Vec::new();
    for st in stmts {
        if let HirStmt::Expr {
            expr: HirExpr::Call {
                callee, args, span, ..
            },
            ..
        } = st
            && args.len() == 1
            && let HirExpr::Ident { name: fn_name, .. } = callee.as_ref()
            && let HirExpr::AddressOf { expr: inner, .. } = &args[0].value
            && let Some(lval) = expr_key(inner)
        {
            seq.push((fn_name.clone(), lval, *span));
        }
    }
    seq
}

/// Collects 1-arg `f(&m)` calls across BOTH statements AND expressions (`int rc = lock(&m)`, `if (lock(&m) == 0)`),
/// used to avoid false-positive unbalanced-lock reports when an acquire/release occurs inside a condition or initializer.
fn extract_addr_calls_with_exprs(stmts: &[HirStmt]) -> Vec<(String, String, Span)> {
    let mut seq = Vec::new();
    visit_linear_blocks(stmts, &mut |blk| {
        for st in blk {
            match st {
                HirStmt::Expr { expr, .. }
                | HirStmt::Assign { value: expr, .. }
                | HirStmt::VarDecl {
                    init: Some(expr), ..
                }
                | HirStmt::Return {
                    value: Some(expr), ..
                } => collect_addr_calls_in_expr(expr, &mut seq),
                HirStmt::If { cond, .. } => collect_addr_calls_in_expr(cond, &mut seq),
                HirStmt::Loop {
                    cond: Some(cond), ..
                } => collect_addr_calls_in_expr(cond, &mut seq),
                _ => {}
            }
        }
    });
    seq
}

/// Visits every independent linear statement block (never flattening `then` and `else` together).
fn visit_linear_blocks(stmts: &[HirStmt], f: &mut impl FnMut(&[HirStmt])) {
    f(stmts);
    for st in stmts {
        match st {
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                visit_linear_blocks(then_body, f);
                visit_linear_blocks(else_body, f);
            }
            HirStmt::Loop { body, .. } => visit_linear_blocks(body, f),
            HirStmt::Block { stmts: inner, .. } => visit_linear_blocks(inner, f),
            _ => {}
        }
    }
}

fn block_has_early_exit(stmts: &[HirStmt]) -> bool {
    stmts.iter().any(|st| match st {
        HirStmt::Return { .. } | HirStmt::Goto { .. } | HirStmt::Break { .. } => true,
        HirStmt::If {
            then_body,
            else_body,
            ..
        } => block_has_early_exit(then_body) || block_has_early_exit(else_body),
        HirStmt::Block { stmts: inner, .. } => block_has_early_exit(inner),
        _ => false,
    })
}

/// Extracts `(fn_name, lvalue_key, span)` recursively across all statements of a function (for function-wide presence checks).
fn extract_addr_handle_calls(stmts: &[HirStmt]) -> Vec<(String, String, Span)> {
    let mut seq = Vec::new();
    visit_linear_blocks(stmts, &mut |blk| {
        seq.extend(extract_linear_addr_calls(blk));
    });
    seq
}

/// Collects all direct function call names inside `stmts` (for inter-procedural lock delegation guard).
fn collect_direct_callees(stmts: &[HirStmt], out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            HirStmt::Expr { expr, .. }
            | HirStmt::Assign { value: expr, .. }
            | HirStmt::VarDecl {
                init: Some(expr), ..
            }
            | HirStmt::Return {
                value: Some(expr), ..
            } => collect_direct_callees_expr(expr, out),
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_direct_callees_expr(cond, out);
                collect_direct_callees(then_body, out);
                collect_direct_callees(else_body, out);
            }
            HirStmt::Loop { cond, body, .. } => {
                if let Some(c) = cond {
                    collect_direct_callees_expr(c, out);
                }
                collect_direct_callees(body, out);
            }
            HirStmt::Block { stmts: inner, .. } => collect_direct_callees(inner, out),
            _ => {}
        }
    }
}

fn collect_direct_callees_expr(expr: &HirExpr, out: &mut BTreeSet<String>) {
    match expr {
        HirExpr::Call { callee, args, .. } => {
            if let HirExpr::Ident { name, .. } = callee.as_ref() {
                out.insert(name.clone());
            }
            for a in args {
                collect_direct_callees_expr(&a.value, out);
            }
        }
        HirExpr::Binary { left, right, .. } => {
            collect_direct_callees_expr(left, out);
            collect_direct_callees_expr(right, out);
        }
        HirExpr::Unary { operand, .. } | HirExpr::Cast { expr: operand, .. } => {
            collect_direct_callees_expr(operand, out);
        }
        _ => {}
    }
}

/// Whole-workspace 4-Axiom EAP-RP Lock/Resource Pair Discovery & AB-BA Deadlock Cycle Analysis.
pub fn build_workspace_lock_graph(graph: &CodeGraph) -> (LockGraph, Vec<(usize, RawFinding)>) {
    let mut lg = LockGraph::default();
    let mut abba_findings = Vec::new();

    // Axiom 1: Discover global/static lock variables and structurally paired `(L, U)` calls on `&m`.
    let mut pair_votes: BTreeMap<(String, String), usize> = BTreeMap::new();
    for gf in &graph.files {
        if !matches!(gf.language, "c" | "cpp") {
            continue;
        }
        for st in &gf.hir.top_stmts {
            if let HirStmt::VarDecl {
                target: ironoak_hir::HirTarget::Ident(name),
                ..
            } = st
            {
                lg.global_locks.insert(name.clone());
            }
        }
        for f in &gf.hir.functions {
            visit_linear_blocks(&f.body, &mut |blk| {
                let seq = extract_linear_addr_calls(blk);
                let mut by_lval: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
                for (fn_name, lv, _) in &seq {
                    by_lval
                        .entry(lv.as_str())
                        .or_default()
                        .push(fn_name.as_str());
                }
                for calls in by_lval.values() {
                    let distinct: BTreeSet<&str> = calls.iter().copied().collect();
                    if distinct.len() == 2 && calls.len() >= 2 {
                        let first = calls[0];
                        let last = *calls.last().unwrap_or(&first);
                        if first != last {
                            *pair_votes
                                .entry((first.to_string(), last.to_string()))
                                .or_insert(0) += 1;
                        }
                    }
                }
            });
        }
    }

    // Only accept directional pairs `(L, U)` where `(U, L)` does NOT tie or dominate (strict Dyck-1 polarity).
    for ((l, u), &cnt) in &pair_votes {
        let rev = pair_votes
            .get(&(u.clone(), l.clone()))
            .copied()
            .unwrap_or(0);
        if cnt > rev {
            lg.pairs.insert((l.clone(), u.clone()));
        }
    }

    if lg.pairs.is_empty() {
        return (lg, abba_findings);
    }

    // Axiom 3: Collect directed lock-nesting edges `A -> B` across distinct global/static mutexes `A != B`,
    // and record which workspace functions touch which global locks.
    for gf in &graph.files {
        if !matches!(gf.language, "c" | "cpp") {
            continue;
        }
        for f in &gf.hir.functions {
            let seq = extract_addr_handle_calls(&f.body);
            // Track currently held locks per `(L, U)` family.
            let mut held: Vec<(String, String)> = Vec::new(); // (lock_var, release_fn)
            for (fn_name, lv, sp) in &seq {
                if lg.global_locks.contains(lv)
                    && lg.pairs.iter().any(|(l, u)| l == fn_name || u == fn_name)
                {
                    lg.fn_touched_locks
                        .entry(f.name.clone())
                        .or_default()
                        .insert(lv.clone());
                }
                if let Some((_, rel_fn)) = lg.pairs.iter().find(|(l, _)| l == fn_name) {
                    if lg.global_locks.contains(lv) {
                        for (held_lv, held_rel) in &held {
                            if held_lv != lv && held_rel == rel_fn {
                                lg.order_edges
                                    .entry((held_lv.clone(), lv.clone()))
                                    .or_insert((gf.file_id, f.name.clone(), *sp));
                            }
                        }
                    }
                    held.push((lv.clone(), rel_fn.clone()));
                } else if let Some(pos) = held
                    .iter()
                    .rposition(|(h_lv, h_rel)| h_lv == lv && h_rel == fn_name)
                {
                    held.remove(pos);
                }
            }
        }
    }

    // Detect 2-cycle AB-BA deadlocks (`A -> B` AND `B -> A` with `A < B` to report once).
    let mut reported_cycles: BTreeSet<(String, String)> = BTreeSet::new();
    for ((a, b), (fid_ab, fn_ab, sp_ab)) in &lg.order_edges {
        if a < b
            && let Some((_fid_ba, fn_ba, _sp_ba)) = lg.order_edges.get(&(b.clone(), a.clone()))
            && reported_cycles.insert((a.clone(), b.clone()))
        {
            abba_findings.push((
                *fid_ab,
                RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::ImproperLocking,
                    rule_tag: "eap_rp_abba_deadlock".to_string(),
                    span: *sp_ab,
                    line_override: None,
                    message: format!(
                        "Layer A EAP-RP AB-BA lock-order deadlock cycle: `{fn_ab}` acquires `&{a}` -> `&{b}` while `{fn_ba}` acquires `&{b}` -> `&{a}`"
                    ),
                },
            ));
        }
    }

    (lg, abba_findings)
}

/// EAP-RP (`CWE-667`): Intra-function Dyck-1 lock/unlock balance checks (ZERO mutex names!):
/// - Same-block double-acquire `L(&m); ... L(&m);` and double-release `U(&m); ... U(&m);`
/// - Same-block asymmetric conditional acquire/release (`if (c) { L(&m); } U(&m);` or `if (c) { L(&m); U(&m); } U(&m);`)
/// - Unbalanced single-function global lock/unlock (excluding 1-stmt wrappers & delegated callees).
///
/// Strictly never flattens mutually exclusive `then`/`else` branches!
fn check_intra_double_lock(stmts: &[HirStmt], lock_graph: &LockGraph, out: &mut Vec<RawFinding>) {
    let mut emitted_locks: BTreeSet<String> = BTreeSet::new();

    // 1. Check each independent linear statement block (no cross-branch flattening!).
    visit_linear_blocks(stmts, &mut |blk| {
        let seq = extract_linear_addr_calls(blk);
        let mut by_lval: BTreeMap<&str, Vec<(&str, Span)>> = BTreeMap::new();
        for (f, lv, sp) in &seq {
            by_lval
                .entry(lv.as_str())
                .or_default()
                .push((f.as_str(), *sp));
        }
        for (lv, calls) in by_lval {
            if emitted_locks.contains(lv) {
                continue;
            }
            let distinct: BTreeSet<&str> = calls.iter().map(|(f, _)| *f).collect();
            // Case 1: Self-witnessed inside this block (`L(&m) ... L(&m) ... U(&m)`, 2 distinct callees).
            if distinct.len() == 2 && calls.len() >= 3 {
                let mut emitted = false;
                for w in calls.windows(3) {
                    if w[0].0 == w[1].0 && w[2].0 != w[0].0 {
                        out.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::ImproperLocking,
                            rule_tag: "eap_rp_double_lock".to_string(),
                            span: w[1].1,
                            line_override: None,
                            message: format!(
                                "Layer A EAP-RP double-acquire: `{}(&{lv})` called twice consecutively before `{}(&{lv})`",
                                w[0].0, w[2].0
                            ),
                        });
                        emitted_locks.insert(lv.to_string());
                        emitted = true;
                        break;
                    }
                }
                if emitted {
                    continue;
                }
            }
            // Case 2: Workspace-witnessed `(L, U)` pair called twice consecutively in the SAME linear block.
            for w in calls.windows(2) {
                if w[0].0 == w[1].0 && lock_graph.pairs.iter().any(|(l, _)| l == w[0].0) {
                    out.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::ImproperLocking,
                        rule_tag: "eap_rp_double_lock".to_string(),
                        span: w[1].1,
                        line_override: None,
                        message: format!(
                            "Layer A EAP-RP double-acquire: `{}(&{lv})` called twice consecutively without intervening release",
                            w[0].0
                        ),
                    });
                    emitted_locks.insert(lv.to_string());
                    break;
                }
                if w[0].0 == w[1].0
                    && lock_graph.global_locks.contains(lv)
                    && lock_graph.pairs.iter().any(|(_, u)| u == w[0].0)
                {
                    out.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::ImproperLocking,
                        rule_tag: "eap_rp_double_unlock".to_string(),
                        span: w[1].1,
                        line_override: None,
                        message: format!(
                            "Layer A EAP-RP double-release: `{}(&{lv})` called twice consecutively without intervening acquire",
                            w[0].0
                        ),
                    });
                    emitted_locks.insert(lv.to_string());
                    break;
                }
            }
        }

        // Case 3: Within a single linear block, an `if (c) { L(&m); [U(&m);] }` (empty `else`, no early exit)
        // followed immediately/later in the SAME linear block by an unconditional `U(&m)` without an
        // intervening unconditional `L(&m)`!
        let mut cond_locked: BTreeSet<String> = BTreeSet::new();
        let mut uncond_locked: BTreeSet<String> = BTreeSet::new();
        for st in blk {
            match st {
                HirStmt::If {
                    then_body,
                    else_body,
                    ..
                } if else_body.is_empty() && !block_has_early_exit(then_body) => {
                    for (fn_name, lv, _) in extract_linear_addr_calls(then_body) {
                        if lock_graph.global_locks.contains(&lv)
                            && !uncond_locked.contains(&lv)
                            && lock_graph.pairs.iter().any(|(l, _)| l == &fn_name)
                        {
                            cond_locked.insert(lv);
                        }
                    }
                }
                HirStmt::Expr {
                    expr:
                        HirExpr::Call {
                            callee, args, span, ..
                        },
                    ..
                } if args.len() == 1 => {
                    if let HirExpr::Ident { name: fn_name, .. } = callee.as_ref()
                        && let HirExpr::AddressOf { expr: inner, .. } = &args[0].value
                        && let Some(lv) = expr_key(inner)
                        && lock_graph.global_locks.contains(&lv)
                    {
                        if lock_graph.pairs.iter().any(|(l, _)| l == fn_name) {
                            uncond_locked.insert(lv.clone());
                            cond_locked.remove(&lv);
                        } else if lock_graph.pairs.iter().any(|(_, u)| u == fn_name) {
                            if cond_locked.remove(&lv) && !emitted_locks.contains(&lv) {
                                out.push(RawFinding {
                                    layer: AnalysisLayer::CoreDualWpds,
                                    violation: ViolationKind::ImproperLocking,
                                    rule_tag: "eap_rp_conditional_lock_mismatch".to_string(),
                                    span: *span,
                                    line_override: None,
                                    message: format!(
                                        "Layer A EAP-RP asymmetric locking: `{fn_name}(&{lv})` releases a conditionally acquired global lock"
                                    ),
                                });
                                emitted_locks.insert(lv.clone());
                            }
                            uncond_locked.remove(&lv);
                        }
                    }
                }
                _ => {}
            }
        }
    });

    // 2. Case 4: Unbalanced single-function acquire-only or release-only on a global lock (non-wrapper function).
    let non_return_stmts = stmts
        .iter()
        .filter(|st| !matches!(st, HirStmt::Return { .. }))
        .count();
    if non_return_stmts < 2 {
        return;
    }
    let all_calls = extract_addr_calls_with_exprs(stmts);
    if all_calls.is_empty() {
        return;
    }
    let mut callees = BTreeSet::new();
    collect_direct_callees(stmts, &mut callees);
    let mut by_lval_all: BTreeMap<&str, Vec<(&str, Span)>> = BTreeMap::new();
    for (f, lv, sp) in &all_calls {
        by_lval_all
            .entry(lv.as_str())
            .or_default()
            .push((f.as_str(), *sp));
    }
    for (lv, calls) in by_lval_all {
        if emitted_locks.contains(lv) || !lock_graph.global_locks.contains(lv) {
            continue;
        }
        let delegates_lock = callees.iter().any(|c| {
            lock_graph
                .fn_touched_locks
                .get(c)
                .is_some_and(|s| s.contains(lv))
        });
        if delegates_lock {
            continue;
        }
        let acq_span = calls
            .iter()
            .find(|(f, _)| lock_graph.pairs.iter().any(|(l, _)| l == *f))
            .copied();
        let rel_span = calls
            .iter()
            .find(|(f, _)| lock_graph.pairs.iter().any(|(_, u)| u == *f))
            .copied();
        match (acq_span, rel_span) {
            (Some((l_fn, sp)), None) => {
                out.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::ImproperLocking,
                    rule_tag: "eap_rp_lock_never_unlock".to_string(),
                    span: sp,
                    line_override: None,
                    message: format!(
                        "Layer A EAP-RP lock-never-unlock: `{l_fn}(&{lv})` acquires global lock without matching release"
                    ),
                });
            }
            (None, Some((u_fn, sp))) => {
                out.push(RawFinding {
                    layer: AnalysisLayer::CoreDualWpds,
                    violation: ViolationKind::ImproperLocking,
                    rule_tag: "eap_rp_unlock_without_lock".to_string(),
                    span: sp,
                    line_override: None,
                    message: format!(
                        "Layer A EAP-RP unlock-without-lock: `{u_fn}(&{lv})` releases global lock without matching acquire"
                    ),
                });
            }
            _ => {}
        }
    }
}

/// Canonical callee key for self-witnessing format polymorphism across C/C++, Java, and C#.
/// - C/C++: bare identifier (`f(fmt, ...)`).
/// - Java: qualified method (`recv.method(fmt, ...)` or `outer.inner.method(fmt, ...)`).
/// - C#: static method strictly on the language primitive string type (`string`/`String`,
///   per ECMA-334 §8.2.3), excluding 1-arg verbatim writers such as `Console.Write(s)`.
pub fn fmt_callee_key(language: &str, callee: &HirExpr) -> Option<String> {
    match language {
        "c" | "cpp" => match callee {
            HirExpr::Ident { name, .. } => Some(name.clone()),
            _ => None,
        },
        "java" => {
            let HirExpr::Field { base, field, .. } = callee else {
                return None;
            };
            let recv = match base.as_ref() {
                HirExpr::Ident { name, .. } => name.clone(),
                HirExpr::Field {
                    base: outer,
                    field: inner,
                    ..
                } => match outer.as_ref() {
                    HirExpr::Ident { name, .. } => format!("{name}.{inner}"),
                    _ => inner.clone(),
                },
                _ => return None,
            };
            Some(format!("java::{recv}::{field}"))
        }
        "csharp" => match callee {
            HirExpr::Field { base, field, .. } => {
                let recv = match base.as_ref() {
                    HirExpr::Ident { name, .. } => name.as_str(),
                    HirExpr::Raw { text, .. } => text.trim(),
                    _ => return None,
                };
                if !is_string_type_name(recv) {
                    return None;
                }
                Some(format!("csharp::@str::{field}"))
            }
            HirExpr::Ident { name, .. } => {
                let (recv, field) = name.split_once('.')?;
                if !is_string_type_name(recv) || field.is_empty() || field.contains('.') {
                    return None;
                }
                Some(format!("csharp::@str::{field}"))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Returns `true` iff `s` contains an unescaped ECMA-334 composite format item (`{0}`, `{0:x}`, `{0,4}`).
fn has_csharp_brace_fmt_literal(s: &str) -> bool {
    let b = s.as_bytes();
    let mut i = 0usize;
    while i < b.len() {
        if b[i] == b'{' {
            if i + 1 < b.len() && b[i + 1] == b'{' {
                i += 2;
                continue;
            }
            let mut j = i + 1;
            let digit_start = j;
            while j < b.len() && b[j].is_ascii_digit() {
                j += 1;
            }
            if j > digit_start && j < b.len() && matches!(b[j], b'}' | b':' | b',') {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Self-Witnessing Variadic Format Polymorphism (`CWE-134`, ZERO `"printf"`/`"format"` names!).
/// Collects all `(callee_key -> witnessed_fmt_arg_index)` across a single file or whole workspace.
pub fn collect_format_polymorphism_witnesses(hir: &HirFile) -> BTreeMap<String, usize> {
    let mut witnesses: BTreeMap<String, usize> = BTreeMap::new();
    scan_fmt_witnesses_stmts(hir.language, &hir.top_stmts, &mut witnesses);
    for f in &hir.functions {
        scan_fmt_witnesses_stmts(hir.language, &f.body, &mut witnesses);
    }
    for cls in &hir.classes {
        for m in &cls.methods {
            scan_fmt_witnesses_stmts(hir.language, &m.body, &mut witnesses);
        }
    }
    witnesses
}

fn scan_fmt_witnesses_stmts(language: &str, stmts: &[HirStmt], out: &mut BTreeMap<String, usize>) {
    for st in stmts {
        match st {
            HirStmt::Expr { expr, .. }
            | HirStmt::Assign { value: expr, .. }
            | HirStmt::VarDecl {
                init: Some(expr), ..
            }
            | HirStmt::Return {
                value: Some(expr), ..
            } => scan_fmt_witnesses_expr(language, expr, out),
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                scan_fmt_witnesses_expr(language, cond, out);
                scan_fmt_witnesses_stmts(language, then_body, out);
                scan_fmt_witnesses_stmts(language, else_body, out);
            }
            HirStmt::Loop { cond, body, .. } => {
                if let Some(c) = cond {
                    scan_fmt_witnesses_expr(language, c, out);
                }
                scan_fmt_witnesses_stmts(language, body, out);
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                scan_fmt_witnesses_expr(language, scrutinee, out);
                for a in arms {
                    scan_fmt_witnesses_stmts(language, &a.body, out);
                }
                scan_fmt_witnesses_stmts(language, default, out);
            }
            HirStmt::Try {
                resources,
                body,
                catches,
                finally,
                ..
            } => {
                scan_fmt_witnesses_stmts(language, resources, out);
                scan_fmt_witnesses_stmts(language, body, out);
                for c in catches {
                    scan_fmt_witnesses_stmts(language, &c.body, out);
                }
                scan_fmt_witnesses_stmts(language, finally, out);
            }
            HirStmt::ScopedResource {
                resources, body, ..
            } => {
                scan_fmt_witnesses_stmts(language, resources, out);
                scan_fmt_witnesses_stmts(language, body, out);
            }
            HirStmt::Block { stmts: b, .. } | HirStmt::Defer { body: b, .. } => {
                scan_fmt_witnesses_stmts(language, b, out);
            }
            HirStmt::Label {
                stmt: Some(inner), ..
            } => scan_fmt_witnesses_stmts(language, std::slice::from_ref(inner.as_ref()), out),
            _ => {}
        }
    }
}

fn scan_fmt_witnesses_expr(language: &str, expr: &HirExpr, out: &mut BTreeMap<String, usize>) {
    match expr {
        HirExpr::Call { callee, args, .. } => {
            if let Some(key) = fmt_callee_key(language, callee)
                && args.len() >= 2
            {
                for (fidx, a) in args.iter().enumerate() {
                    if fidx + 1 < args.len()
                        && let HirExpr::Lit {
                            value: HirLiteral::Str(s),
                            ..
                        } = &a.value
                    {
                        let is_fmt_lit = if language == "csharp" {
                            has_csharp_brace_fmt_literal(s)
                        } else {
                            parse_format_literal(s).is_some()
                        };
                        if is_fmt_lit {
                            out.entry(key).or_insert(fidx);
                            break;
                        }
                    }
                }
            }
            if let HirExpr::Field { base, .. } = callee.as_ref() {
                scan_fmt_witnesses_expr(language, base, out);
            }
            for a in args {
                scan_fmt_witnesses_expr(language, &a.value, out);
            }
        }
        HirExpr::Binary { left, right, .. } => {
            scan_fmt_witnesses_expr(language, left, out);
            scan_fmt_witnesses_expr(language, right, out);
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::AssignExpr { value: operand, .. } => {
            scan_fmt_witnesses_expr(language, operand, out);
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            scan_fmt_witnesses_expr(language, cond, out);
            scan_fmt_witnesses_expr(language, then_expr, out);
            scan_fmt_witnesses_expr(language, else_expr, out);
        }
        _ => {}
    }
}

/// Check CWE-134 at a call site using self-witnessed format-polymorphism index `fidx`.
pub fn check_variadic_format_polymorphism(
    fn_name: &str,
    args: &[ironoak_hir::HirArg],
    arg_vals: &[AbstractVal],
    witnesses: &BTreeMap<String, usize>,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    let Some(&fidx) = witnesses.get(fn_name) else {
        return;
    };
    if args.len() != fidx + 1 {
        return;
    }
    let arg_expr = &args[fidx].value;
    if matches!(arg_expr, HirExpr::Lit { .. } | HirExpr::Field { .. }) {
        return;
    }
    let av = &arg_vals[fidx];
    if av.str_val.is_sql_ldap_xpath_raw() && av.num.as_exact().is_none() {
        out.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::FormatString,
            rule_tag: "self_witnessed_format_string".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A CWE-134: variadic callee `{fn_name}` (witnessed with format literal at arg {fidx}) called with non-constant string at arg {fidx}"
            ),
        });
    }
}

/// Strict-external CWE-134 format-polymorphism check for Java/C# qualified format callees:
/// requires concrete external origin (`FreshExt` / `NativeExternal` / `OpaqueExternal`, never
/// generic `EntryParam`) and `!passed_opaque_call()` for 0 FP on library/framework helpers.
pub fn check_variadic_format_polymorphism_strict_ext(
    callee_key: &str,
    args: &[ironoak_hir::HirArg],
    arg_vals: &[AbstractVal],
    witnesses: &BTreeMap<String, usize>,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    let Some(&fidx) = witnesses.get(callee_key) else {
        return;
    };
    if args.len() != fidx + 1 {
        return;
    }
    let arg_expr = &args[fidx].value;
    if matches!(arg_expr, HirExpr::Lit { .. } | HirExpr::Field { .. }) {
        return;
    }
    let av = &arg_vals[fidx];
    if av.str_val.as_const().is_none()
        && av.num.as_exact().is_none()
        && !av.str_val.passed_opaque_call()
        && matches!(
            av.str_val.provenance(),
            Provenance::FreshExt | Provenance::NativeExternal | Provenance::OpaqueExternal
        )
    {
        out.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::FormatString,
            rule_tag: "self_witnessed_format_string".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A CWE-134: format callee `{callee_key}` (witnessed with format literal at arg {fidx}) called with external non-constant string at arg {fidx}"
            ),
        });
    }
}

/// CWE-843a: In-repo function-pointer call arity or hard ABI-kind mismatch (`void* <-> T*` allowed).
/// Strictly abstains on C/C++ variadic functions (`...`) whose parameter count is open-ended.
pub fn check_fn_ptr_type_mismatch(
    target_fn: &HirFn,
    arg_vals: &[AbstractVal],
    language: &str,
    source: &str,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    if let Some(fn_src) = source.get(target_fn.span.start as usize..target_fn.span.end as usize) {
        let header = fn_src.split('{').next().unwrap_or(fn_src);
        if header.contains("...") {
            return;
        }
    }
    let eff_params: Vec<_> = target_fn
        .params
        .iter()
        .filter(|p| {
            let ty_is_void = p.parsed_type(language).is_some_and(|t| {
                !t.is_pointer() && matches!(t.kind, ironoak_hir::HirTypeKind::Void)
            });
            let bare_void = p.ty.is_none() && {
                let pt = ironoak_hir::parse_type(language, &p.name);
                !pt.is_pointer() && matches!(pt.kind, ironoak_hir::HirTypeKind::Void)
            };
            !ty_is_void && !bare_void
        })
        .collect();
    if arg_vals.len() != eff_params.len() {
        out.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::TypeConfusionFnPtr,
            rule_tag: "fn_ptr_abi_mismatch".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A CWE-843a: indirect call to `{}` passes {} args, expected {}",
                target_fn.name,
                arg_vals.len(),
                eff_params.len()
            ),
        });
        return;
    }
    for (idx, (p, av)) in eff_params.iter().zip(arg_vals.iter()).enumerate() {
        let Some(p_ty) = p.parsed_type(language) else {
            continue;
        };
        let Some(ref a_ty) = av.hir_type else {
            continue;
        };
        if hard_abi_mismatch(&p_ty, a_ty) {
            out.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::TypeConfusionFnPtr,
                rule_tag: "fn_ptr_abi_mismatch".to_string(),
                span,
                line_override: None,
                message: format!(
                    "Layer A CWE-843a: indirect call to `{}` arg {idx} ABI mismatch (`{}` vs `{}`)",
                    target_fn.name, a_ty.raw, p_ty.raw
                ),
            });
            return;
        }
    }
}

fn hard_abi_mismatch(expected: &HirType, actual: &HirType) -> bool {
    if expected.is_pointer() && actual.is_pointer() {
        return false;
    }
    (expected.is_pointer() && actual.is_primitive_scalar())
        || (actual.is_pointer() && expected.is_primitive_scalar())
}

/// Context for checking explicit C/C++ function-pointer cast mismatches (`CWE-843a`).
pub struct FnPtrCastCheck<'a> {
    pub target_name: &'a str,
    pub cast_ret_raw: &'a str,
    pub cast_params_raw: &'a [String],
    pub decl_ret_raw: Option<&'a str>,
    pub decl_params_raw: &'a [Option<String>],
    pub is_variadic: bool,
    pub language: &'a str,
    pub span: Span,
}

/// CWE-843a: Explicit C/C++ function-pointer cast mismatch (`func = (RetTy (*)(Args))target_fn; func(...);`).
/// Compares the cast return type & parameter arity/ABI against `target_fn`'s declared workspace C signature.
/// Strictly permits standard C `void * <-> T *` same-indirection generic callbacks and variadic targets.
pub fn check_fn_ptr_cast_mismatch(chk: &FnPtrCastCheck<'_>, out: &mut Vec<RawFinding>) {
    if chk.is_variadic {
        return;
    }
    let cast_ret = ironoak_hir::parse_type(chk.language, chk.cast_ret_raw);
    let decl_ret = chk
        .decl_ret_raw
        .map(|r| ironoak_hir::parse_type(chk.language, r))
        .unwrap_or_else(|| ironoak_hir::parse_type(chk.language, ""));

    let ret_mismatch = fn_ptr_ret_conflict(&cast_ret, &decl_ret);
    let non_empty_cast_params: Vec<&str> = chk
        .cast_params_raw
        .iter()
        .map(|s| s.trim())
        .filter(|s| {
            !s.is_empty()
                && !matches!(
                    ironoak_hir::parse_type(chk.language, s).kind,
                    ironoak_hir::HirTypeKind::Void
                )
        })
        .collect();
    let non_empty_decl_params: Vec<Option<&str>> = chk
        .decl_params_raw
        .iter()
        .map(|p| p.as_deref().map(str::trim))
        .filter(|p| {
            !p.is_some_and(|s| {
                let pt = ironoak_hir::parse_type(chk.language, s);
                !pt.is_pointer() && matches!(pt.kind, ironoak_hir::HirTypeKind::Void)
            })
        })
        .collect();
    let arity_mismatch = !non_empty_cast_params.is_empty()
        && non_empty_cast_params.len() != non_empty_decl_params.len();
    let param_mismatch = !non_empty_cast_params.is_empty()
        && non_empty_cast_params.len() == non_empty_decl_params.len()
        && non_empty_cast_params
            .iter()
            .zip(non_empty_decl_params.iter())
            .any(|(cp_raw, dp_opt)| {
                let Some(dp_raw) = dp_opt else {
                    return false;
                };
                let cp = ironoak_hir::parse_type(chk.language, cp_raw);
                let dp = ironoak_hir::parse_type(chk.language, dp_raw);
                fn_ptr_ret_conflict(&cp, &dp)
            });

    if ret_mismatch || arity_mismatch || param_mismatch {
        out.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::TypeConfusionFnPtr,
            rule_tag: "fn_ptr_cast_abi_mismatch".to_string(),
            span: chk.span,
            line_override: None,
            message: format!(
                "Layer A CWE-843a: function pointer cast of `{}` mismatches declared ABI (`{}` vs `{}`)",
                chk.target_name, cast_ret.raw, decl_ret.raw
            ),
        });
    }
}

fn fn_ptr_ret_conflict(cast_ret: &HirType, decl_ret: &HirType) -> bool {
    use ironoak_hir::HirTypeKind;
    let cast_is_void = !cast_ret.is_pointer() && matches!(cast_ret.kind, HirTypeKind::Void);
    let decl_is_void = !decl_ret.is_pointer() && matches!(decl_ret.kind, HirTypeKind::Void);
    if cast_is_void != decl_is_void {
        return true;
    }
    if cast_ret.pointer_depth != decl_ret.pointer_depth {
        return true;
    }
    if cast_ret.is_pointer() && decl_ret.is_pointer() {
        // Allow `void * <-> T *` generic callbacks; flag incompatible concrete pointee kinds (`float**` vs `char**`).
        if matches!(cast_ret.kind, HirTypeKind::Void) || matches!(decl_ret.kind, HirTypeKind::Void)
        {
            return false;
        }
        return (matches!(cast_ret.kind, HirTypeKind::Float(_))
            != matches!(decl_ret.kind, HirTypeKind::Float(_)))
            || (matches!(cast_ret.kind, HirTypeKind::Char)
                != matches!(decl_ret.kind, HirTypeKind::Char));
    }
    matches!(cast_ret.kind, HirTypeKind::Float(_)) != matches!(decl_ret.kind, HirTypeKind::Float(_))
}

/// CWE-617: Unconditionally reachable `assert(0)` / `assert(false)`.
pub fn check_unconditional_assert_zero(
    fn_name: &str,
    args: &[ironoak_hir::HirArg],
    cond_val: Option<bool>,
    in_conditional_branch: bool,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    if is_assert_kw(fn_name)
        && (args.len() == 1 || args.len() == 2)
        && !in_conditional_branch
        && cond_val == Some(false)
    {
        out.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::ReachableAssert,
            rule_tag: "reachable_assert_zero".to_string(),
            span,
            line_override: None,
            message: "Layer A CWE-617: unconditionally reachable assert(false/0)".to_string(),
        });
    }
}

// ============================================================================
// Generalized EAP-RP Resource-Family Algebra (`CWE-404` & `CWE-675`)
// ============================================================================

fn unwrap_cast_expr(mut expr: &HirExpr) -> &HirExpr {
    while let HirExpr::Cast { expr: inner, .. } = expr {
        expr = inner;
    }
    expr
}

fn is_sentinel_ident(name: &str) -> bool {
    if is_null_ident(name) {
        return true;
    }
    let bytes = name.as_bytes();
    if bytes.len() < 2 || !bytes[0].is_ascii_uppercase() {
        return false;
    }
    let mut uppers = 0usize;
    for &b in bytes {
        if b.is_ascii_lowercase() {
            return false;
        }
        if b.is_ascii_uppercase() {
            uppers += 1;
        } else if !b.is_ascii_digit() && b != b'_' {
            return false;
        }
    }
    uppers >= 2
}

fn is_sentinel_expr(expr: &HirExpr) -> bool {
    match unwrap_cast_expr(expr) {
        HirExpr::Lit {
            value: HirLiteral::Null | HirLiteral::Int(0),
            ..
        } => true,
        HirExpr::Lit {
            value: HirLiteral::Int(-1),
            ..
        } => true,
        HirExpr::Unary {
            op: UnaryOp::Neg,
            operand,
            ..
        } => matches!(
            operand.as_ref(),
            HirExpr::Lit {
                value: HirLiteral::Int(1),
                ..
            }
        ),
        HirExpr::Ident { name, .. } => is_sentinel_ident(name),
        _ => false,
    }
}

fn extract_acq_call_name(expr: &HirExpr) -> Option<String> {
    if let HirExpr::Call {
        callee,
        is_new: false,
        ..
    } = unwrap_cast_expr(expr)
        && let HirExpr::Ident { name, .. } = callee.as_ref()
        && !is_c_alloc(name)
        && !is_c_free(name)
        && !is_all_caps_macro_name(name)
    {
        return Some(name.clone());
    }
    None
}

fn extract_1arg_release_call(expr: &HirExpr) -> Option<(String, String, Span)> {
    if let HirExpr::Call {
        callee,
        args,
        is_new: false,
        span,
        ..
    } = unwrap_cast_expr(expr)
        && args.len() == 1
        && let HirExpr::Ident { name: rel_fn, .. } = callee.as_ref()
        && !is_c_alloc(rel_fn)
        && !is_c_free(rel_fn)
        && !is_all_caps_macro_name(rel_fn)
        && let HirExpr::Ident { name: var_name, .. } = unwrap_cast_expr(&args[0].value)
    {
        return Some((rel_fn.clone(), var_name.clone(), *span));
    }
    None
}

fn extract_cond_acq(cond: &HirExpr) -> Option<(String, String)> {
    match cond {
        HirExpr::AssignExpr {
            target: HirTarget::Ident(v),
            op: AssignOp::Assign,
            value,
            ..
        } => extract_acq_call_name(value).map(|acq| (v.clone(), acq)),
        HirExpr::Binary { left, right, .. } => {
            extract_cond_acq(left).or_else(|| extract_cond_acq(right))
        }
        HirExpr::Unary { operand, .. } | HirExpr::Cast { expr: operand, .. } => {
            extract_cond_acq(operand)
        }
        _ => None,
    }
}

fn is_null_sentinel_eq_guard(cond: &HirExpr, var: &str) -> bool {
    match cond {
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => matches!(unwrap_cast_expr(operand), HirExpr::Ident { name, .. } if name == var),
        HirExpr::Binary {
            op: BinOp::Eq,
            left,
            right,
            ..
        } => {
            (matches!(unwrap_cast_expr(left), HirExpr::Ident { name, .. } if name == var)
                && is_sentinel_expr(right))
                || (matches!(unwrap_cast_expr(right), HirExpr::Ident { name, .. } if name == var)
                    && is_sentinel_expr(left))
        }
        HirExpr::Binary {
            op: BinOp::Lt,
            left,
            right,
            ..
        } => {
            matches!(unwrap_cast_expr(left), HirExpr::Ident { name, .. } if name == var)
                && matches!(
                    unwrap_cast_expr(right),
                    HirExpr::Lit {
                        value: HirLiteral::Int(0),
                        ..
                    }
                )
        }
        _ => false,
    }
}

fn is_non_sentinel_guard_for(cond: &HirExpr, var: &str) -> bool {
    match cond {
        HirExpr::Ident { name, .. } => name == var,
        HirExpr::Binary {
            op: BinOp::Ne,
            left,
            right,
            ..
        } => {
            (matches!(unwrap_cast_expr(left), HirExpr::Ident { name, .. } if name == var)
                && is_sentinel_expr(right))
                || (matches!(unwrap_cast_expr(right), HirExpr::Ident { name, .. } if name == var)
                    && is_sentinel_expr(left))
        }
        HirExpr::Binary {
            op: BinOp::Ge,
            left,
            right,
            ..
        } => {
            matches!(unwrap_cast_expr(left), HirExpr::Ident { name, .. } if name == var)
                && matches!(
                    unwrap_cast_expr(right),
                    HirExpr::Lit {
                        value: HirLiteral::Int(0),
                        ..
                    }
                )
        }
        HirExpr::Binary {
            op: BinOp::Gt,
            left,
            right,
            ..
        } => {
            matches!(unwrap_cast_expr(left), HirExpr::Ident { name, .. } if name == var)
                && is_sentinel_expr(right)
        }
        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } => is_non_sentinel_guard_for(left, var) || is_non_sentinel_guard_for(right, var),
        _ => false,
    }
}

fn expr_mentions_var(expr: &HirExpr, var: &str) -> bool {
    match expr {
        HirExpr::Ident { name, .. } => name == var,
        HirExpr::Field { base, .. }
        | HirExpr::Deref { expr: base, .. }
        | HirExpr::AddressOf { expr: base, .. }
        | HirExpr::Unary { operand: base, .. }
        | HirExpr::Cast { expr: base, .. }
        | HirExpr::Delete { expr: base, .. } => expr_mentions_var(base, var),
        HirExpr::Index { base, index, .. } => {
            expr_mentions_var(base, var) || expr_mentions_var(index, var)
        }
        HirExpr::Binary { left, right, .. } => {
            expr_mentions_var(left, var) || expr_mentions_var(right, var)
        }
        HirExpr::Call { callee, args, .. } => {
            expr_mentions_var(callee, var) || args.iter().any(|a| expr_mentions_var(&a.value, var))
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            expr_mentions_var(cond, var)
                || expr_mentions_var(then_expr, var)
                || expr_mentions_var(else_expr, var)
        }
        HirExpr::AssignExpr { target, value, .. } => {
            target_mentions_var(target, var) || expr_mentions_var(value, var)
        }
        HirExpr::Comma { exprs, .. }
        | HirExpr::List {
            elements: exprs, ..
        } => exprs.iter().any(|e| expr_mentions_var(e, var)),
        _ => false,
    }
}

fn target_mentions_var(target: &HirTarget, var: &str) -> bool {
    match target {
        HirTarget::Ident(n) => n == var,
        HirTarget::Field { base, .. } => expr_mentions_var(base, var),
        HirTarget::Index { base, index } => {
            expr_mentions_var(base, var) || expr_mentions_var(index, var)
        }
        _ => false,
    }
}

fn stmts_mention_var(stmts: &[HirStmt], var: &str) -> bool {
    stmts.iter().any(|st| match st {
        HirStmt::VarDecl { init, .. } => init.as_ref().is_some_and(|e| expr_mentions_var(e, var)),
        HirStmt::Assign { target, value, .. } => {
            target_mentions_var(target, var) || expr_mentions_var(value, var)
        }
        HirStmt::Expr { expr, .. } => expr_mentions_var(expr, var),
        HirStmt::Return { value, .. } => value.as_ref().is_some_and(|e| expr_mentions_var(e, var)),
        HirStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            expr_mentions_var(cond, var)
                || stmts_mention_var(then_body, var)
                || stmts_mention_var(else_body, var)
        }
        HirStmt::Loop {
            init,
            cond,
            update,
            body,
            ..
        } => {
            init.as_deref()
                .is_some_and(|s| stmts_mention_var(std::slice::from_ref(s), var))
                || cond.as_ref().is_some_and(|e| expr_mentions_var(e, var))
                || update
                    .as_deref()
                    .is_some_and(|s| stmts_mention_var(std::slice::from_ref(s), var))
                || stmts_mention_var(body, var)
        }
        HirStmt::Switch {
            scrutinee,
            arms,
            default,
            ..
        } => {
            expr_mentions_var(scrutinee, var)
                || arms.iter().any(|a| stmts_mention_var(&a.body, var))
                || stmts_mention_var(default, var)
        }
        HirStmt::Block { stmts: b, .. }
        | HirStmt::ScopedResource { body: b, .. }
        | HirStmt::Defer { body: b, .. } => stmts_mention_var(b, var),
        HirStmt::Try {
            resources,
            body,
            catches,
            finally,
            ..
        } => {
            stmts_mention_var(resources, var)
                || stmts_mention_var(body, var)
                || catches.iter().any(|c| stmts_mention_var(&c.body, var))
                || stmts_mention_var(finally, var)
        }
        HirStmt::Label { stmt: Some(s), .. } => {
            stmts_mention_var(std::slice::from_ref(s.as_ref()), var)
        }
        _ => false,
    })
}

/// Returns `true` iff `var` is read, used, returned, or dereferenced after the current statement
/// along a reachable execution continuation (stopping cleanly on `var = ...` overwrites or exits).
/// When `ignore_rel_fn` is `Some(r)`, consecutive `r(var)` calls do not count as live-handle uses
/// for terminal-ratio calculation.
fn var_has_subsequent_use(
    var: &str,
    rest: &[HirStmt],
    outer_conts: &[&[HirStmt]],
    ignore_rel_fn: Option<&str>,
) -> bool {
    enum FlowOutcome {
        Used,
        TerminatedOrKilled,
        Fallthrough,
    }

    fn check_seq(var: &str, stmts: &[HirStmt], ignore_rel_fn: Option<&str>) -> FlowOutcome {
        for st in stmts {
            match st {
                HirStmt::Assign {
                    target: HirTarget::Ident(t),
                    op: AssignOp::Assign,
                    value,
                    ..
                } if t == var => {
                    if expr_mentions_var(value, var) {
                        return FlowOutcome::Used;
                    }
                    return FlowOutcome::TerminatedOrKilled;
                }
                HirStmt::Assign { target, value, .. } => {
                    if target_mentions_var(target, var) || expr_mentions_var(value, var) {
                        return FlowOutcome::Used;
                    }
                }
                HirStmt::VarDecl {
                    target: HirTarget::Ident(t),
                    init,
                    ..
                } => {
                    if init.as_ref().is_some_and(|e| expr_mentions_var(e, var)) {
                        return FlowOutcome::Used;
                    }
                    if t == var {
                        return FlowOutcome::TerminatedOrKilled;
                    }
                }
                HirStmt::VarDecl { init, .. } => {
                    if init.as_ref().is_some_and(|e| expr_mentions_var(e, var)) {
                        return FlowOutcome::Used;
                    }
                }
                HirStmt::Expr { expr, .. } => {
                    let is_ignored_same_rel = ignore_rel_fn.is_some_and(|rf| {
                        extract_1arg_release_call(expr)
                            .is_some_and(|(r2, v2, _)| r2 == rf && v2 == var)
                    });
                    if !is_ignored_same_rel && expr_mentions_var(expr, var) {
                        return FlowOutcome::Used;
                    }
                    if let HirExpr::Call { callee, .. } = unwrap_cast_expr(expr)
                        && let HirExpr::Ident { name, .. } = callee.as_ref()
                        && maple_core::axioms::is_c_noreturn(name)
                    {
                        return FlowOutcome::TerminatedOrKilled;
                    }
                }
                HirStmt::Return { value, .. } => {
                    if let Some(e) = value {
                        let is_bare_ident_for_ratio = ignore_rel_fn.is_some()
                            && matches!(unwrap_cast_expr(e), HirExpr::Ident { name, .. } if name == var);
                        if !is_bare_ident_for_ratio && expr_mentions_var(e, var) {
                            return FlowOutcome::Used;
                        }
                    }
                    return FlowOutcome::TerminatedOrKilled;
                }
                HirStmt::Goto { .. }
                | HirStmt::Break { .. }
                | HirStmt::Continue { .. }
                | HirStmt::Throw { .. } => {
                    return FlowOutcome::TerminatedOrKilled;
                }
                HirStmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    if expr_mentions_var(cond, var) {
                        return FlowOutcome::Used;
                    }
                    let t_out = check_seq(var, then_body, ignore_rel_fn);
                    if matches!(t_out, FlowOutcome::Used) {
                        return FlowOutcome::Used;
                    }
                    let e_out = check_seq(var, else_body, ignore_rel_fn);
                    if matches!(e_out, FlowOutcome::Used) {
                        return FlowOutcome::Used;
                    }
                    if matches!(t_out, FlowOutcome::TerminatedOrKilled)
                        && matches!(e_out, FlowOutcome::TerminatedOrKilled)
                    {
                        return FlowOutcome::TerminatedOrKilled;
                    }
                }
                HirStmt::Block { stmts: inner, .. } => {
                    let b_out = check_seq(var, inner, ignore_rel_fn);
                    if !matches!(b_out, FlowOutcome::Fallthrough) {
                        return b_out;
                    }
                }
                HirStmt::Loop {
                    init,
                    cond,
                    update,
                    body,
                    ..
                } => {
                    if init
                        .as_deref()
                        .is_some_and(|s| stmts_mention_var(std::slice::from_ref(s), var))
                        || cond.as_ref().is_some_and(|e| expr_mentions_var(e, var))
                        || update
                            .as_deref()
                            .is_some_and(|s| stmts_mention_var(std::slice::from_ref(s), var))
                        || stmts_mention_var(body, var)
                    {
                        return FlowOutcome::Used;
                    }
                }
                HirStmt::Switch {
                    scrutinee,
                    arms,
                    default,
                    ..
                } => {
                    if expr_mentions_var(scrutinee, var)
                        || arms.iter().any(|a| stmts_mention_var(&a.body, var))
                        || stmts_mention_var(default, var)
                    {
                        return FlowOutcome::Used;
                    }
                }
                HirStmt::Label {
                    stmt: Some(inner), ..
                } => {
                    let l_out = check_seq(var, std::slice::from_ref(inner.as_ref()), ignore_rel_fn);
                    if !matches!(l_out, FlowOutcome::Fallthrough) {
                        return l_out;
                    }
                }
                _ => {}
            }
        }
        FlowOutcome::Fallthrough
    }

    match check_seq(var, rest, ignore_rel_fn) {
        FlowOutcome::Used => return true,
        FlowOutcome::TerminatedOrKilled => return false,
        FlowOutcome::Fallthrough => {}
    }
    for cont in outer_conts {
        match check_seq(var, cont, ignore_rel_fn) {
            FlowOutcome::Used => return true,
            FlowOutcome::TerminatedOrKilled => return false,
            FlowOutcome::Fallthrough => {}
        }
    }
    false
}

struct VoteAccum {
    votes: BTreeMap<(String, String), usize>,
    all_total: BTreeMap<String, usize>,
    all_term: BTreeMap<String, usize>,
    nontest_total: BTreeMap<String, usize>,
    nontest_term: BTreeMap<String, usize>,
    consecutive_in_nontest: BTreeSet<String>,
}

impl VoteAccum {
    fn new() -> Self {
        Self {
            votes: BTreeMap::new(),
            all_total: BTreeMap::new(),
            all_term: BTreeMap::new(),
            nontest_total: BTreeMap::new(),
            nontest_term: BTreeMap::new(),
            consecutive_in_nontest: BTreeSet::new(),
        }
    }
}

fn collect_resource_votes_block(
    stmts: &[HirStmt],
    outer_conts: &[&[HirStmt]],
    in_loop: bool,
    is_nontest: bool,
    local_static_fns: &BTreeSet<String>,
    acq_vars: &mut BTreeMap<String, String>,
    acc: &mut VoteAccum,
) {
    for (idx, st) in stmts.iter().enumerate() {
        let rest = &stmts[idx + 1..];
        let mut next_conts: Vec<&[HirStmt]> = Vec::with_capacity(outer_conts.len() + 1);
        next_conts.push(rest);
        next_conts.extend_from_slice(outer_conts);

        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(v),
                init: Some(init_e),
                ..
            } => {
                if let Some(acq) = extract_acq_call_name(init_e)
                    && !local_static_fns.contains(&acq)
                {
                    acq_vars.insert(v.clone(), acq);
                } else {
                    acq_vars.remove(v);
                }
            }
            HirStmt::Assign {
                target: HirTarget::Ident(v),
                op: AssignOp::Assign,
                value,
                ..
            } => {
                if let Some(acq) = extract_acq_call_name(value)
                    && !local_static_fns.contains(&acq)
                {
                    acq_vars.insert(v.clone(), acq);
                } else {
                    acq_vars.remove(v);
                }
            }
            HirStmt::Expr { expr, .. } => {
                if let Some((rel_fn, var_name, _)) = extract_1arg_release_call(expr)
                    && !local_static_fns.contains(&rel_fn)
                {
                    let loop_reused = in_loop
                        && stmts_mention_var(&stmts[..idx], &var_name)
                        && !var_reassigned_in_slice(&var_name, rest);
                    let used_after_strict =
                        loop_reused || var_has_subsequent_use(&var_name, rest, outer_conts, None);
                    let used_after_ratio = loop_reused
                        || var_has_subsequent_use(&var_name, rest, outer_conts, Some(&rel_fn));
                    let is_terminal_vote = !used_after_strict;
                    let is_terminal_ratio = !used_after_ratio;

                    *acc.all_total.entry(rel_fn.clone()).or_insert(0) += 1;
                    if is_terminal_ratio {
                        *acc.all_term.entry(rel_fn.clone()).or_insert(0) += 1;
                    }
                    if is_nontest {
                        *acc.nontest_total.entry(rel_fn.clone()).or_insert(0) += 1;
                        if is_terminal_ratio {
                            *acc.nontest_term.entry(rel_fn.clone()).or_insert(0) += 1;
                        }
                        if !acq_vars.contains_key(&var_name)
                            && has_consecutive_same_release_in_slice(&rel_fn, &var_name, rest)
                        {
                            acc.consecutive_in_nontest.insert(rel_fn.clone());
                        }
                    }
                    if is_terminal_vote
                        && let Some(acq_fn) = acq_vars.get(&var_name)
                        && acq_fn != &rel_fn
                    {
                        *acc.votes
                            .entry((acq_fn.clone(), rel_fn.clone()))
                            .or_insert(0) += 1;
                    }
                }
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let mut then_acq = acq_vars.clone();
                let mut else_acq = acq_vars.clone();
                if let Some((v, acq)) = extract_cond_acq(cond)
                    && !local_static_fns.contains(&acq)
                {
                    then_acq.insert(v, acq);
                }
                collect_resource_votes_block(
                    then_body,
                    &next_conts,
                    in_loop,
                    is_nontest,
                    local_static_fns,
                    &mut then_acq,
                    acc,
                );
                collect_resource_votes_block(
                    else_body,
                    &next_conts,
                    in_loop,
                    is_nontest,
                    local_static_fns,
                    &mut else_acq,
                    acc,
                );
                if else_body.is_empty() && stmts_unconditionally_exit(then_body) {
                    // Early-return null/error guard: outer `acq_vars` remain active!
                } else if is_const_true_cond(cond) {
                    *acq_vars = then_acq;
                } else if is_const_false_cond(cond) {
                    *acq_vars = else_acq;
                } else {
                    for (k, v_t) in &then_acq {
                        if else_acq.get(k) == Some(v_t) {
                            acq_vars.insert(k.clone(), v_t.clone());
                        }
                    }
                }
            }
            HirStmt::Loop { body, .. } => {
                let mut loop_acq = acq_vars.clone();
                collect_resource_votes_block(
                    body,
                    &next_conts,
                    true,
                    is_nontest,
                    local_static_fns,
                    &mut loop_acq,
                    acc,
                );
            }
            HirStmt::Block { stmts: inner, .. } => {
                collect_resource_votes_block(
                    inner,
                    &next_conts,
                    in_loop,
                    is_nontest,
                    local_static_fns,
                    acq_vars,
                    acc,
                );
            }
            HirStmt::Switch { arms, default, .. } => {
                for a in arms {
                    let mut arm_acq = acq_vars.clone();
                    collect_resource_votes_block(
                        &a.body,
                        &next_conts,
                        in_loop,
                        is_nontest,
                        local_static_fns,
                        &mut arm_acq,
                        acc,
                    );
                }
                let mut def_acq = acq_vars.clone();
                collect_resource_votes_block(
                    default,
                    &next_conts,
                    in_loop,
                    is_nontest,
                    local_static_fns,
                    &mut def_acq,
                    acc,
                );
            }
            HirStmt::Label {
                stmt: Some(inner), ..
            } => {
                collect_resource_votes_block(
                    std::slice::from_ref(inner.as_ref()),
                    &next_conts,
                    in_loop,
                    is_nontest,
                    local_static_fns,
                    acq_vars,
                    acc,
                );
            }
            _ => {}
        }
    }
}

fn var_reassigned_in_slice(var: &str, stmts: &[HirStmt]) -> bool {
    stmts.iter().any(|st| {
        matches!(
            st,
            HirStmt::Assign {
                target: HirTarget::Ident(t),
                op: AssignOp::Assign,
                ..
            } if t == var
        )
    })
}

fn has_consecutive_same_release_in_slice(rel_fn: &str, var: &str, rest: &[HirStmt]) -> bool {
    for st in rest {
        match st {
            HirStmt::Expr { expr, .. } => {
                if let Some((r2, v2, _)) = extract_1arg_release_call(expr)
                    && r2 == rel_fn
                    && v2 == var
                {
                    return true;
                }
                if expr_mentions_var(expr, var) {
                    return false;
                }
            }
            HirStmt::Assign {
                target: HirTarget::Ident(t),
                ..
            } if t == var => return false,
            HirStmt::If { cond, .. } if expr_mentions_var(cond, var) => return false,
            HirStmt::Return { .. } | HirStmt::Goto { .. } | HirStmt::Break { .. } => return false,
            _ => {}
        }
    }
    false
}

fn stmts_unconditionally_exit(stmts: &[HirStmt]) -> bool {
    stmts.iter().any(|st| match st {
        HirStmt::Return { .. }
        | HirStmt::Goto { .. }
        | HirStmt::Break { .. }
        | HirStmt::Continue { .. }
        | HirStmt::Throw { .. } => true,
        HirStmt::Expr { expr, .. } => matches!(
            unwrap_cast_expr(expr),
            HirExpr::Call { callee, .. }
                if matches!(callee.as_ref(), HirExpr::Ident { name, .. } if maple_core::axioms::is_c_noreturn(name))
        ),
        HirStmt::Block { stmts: inner, .. } => stmts_unconditionally_exit(inner),
        _ => false,
    })
}

fn is_const_true_cond(cond: &HirExpr) -> bool {
    match cond {
        HirExpr::Lit {
            value: HirLiteral::Bool(true),
            ..
        } => true,
        HirExpr::Lit {
            value: HirLiteral::Int(n),
            ..
        } => *n != 0,
        HirExpr::Binary {
            op: BinOp::Eq,
            left,
            right,
            ..
        } => match (left.as_ref(), right.as_ref()) {
            (
                HirExpr::Lit {
                    value: HirLiteral::Int(a),
                    ..
                },
                HirExpr::Lit {
                    value: HirLiteral::Int(b),
                    ..
                },
            ) => a == b,
            _ => false,
        },
        _ => false,
    }
}

fn is_const_false_cond(cond: &HirExpr) -> bool {
    match cond {
        HirExpr::Lit {
            value: HirLiteral::Bool(false),
            ..
        } => true,
        HirExpr::Lit {
            value: HirLiteral::Int(0),
            ..
        } => true,
        HirExpr::Binary {
            op: BinOp::Ne,
            left,
            right,
            ..
        } => match (left.as_ref(), right.as_ref()) {
            (
                HirExpr::Lit {
                    value: HirLiteral::Int(a),
                    ..
                },
                HirExpr::Lit {
                    value: HirLiteral::Int(b),
                    ..
                },
            ) => a == b,
            _ => false,
        },
        _ => false,
    }
}

fn collect_static_fn_names(hir: &HirFile) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for f in &hir.functions {
        if !f.name.is_empty() && (f.is_static || f.visibility == HirVisibility::Private) {
            out.insert(f.name.clone());
        }
    }
    collect_local_var_names_stmts(&hir.top_stmts, &mut out);
    out
}

fn collect_local_var_names_stmts(stmts: &[HirStmt], out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(v),
                ..
            }
            | HirStmt::Assign {
                target: HirTarget::Ident(v),
                ..
            } => {
                if !v.is_empty() {
                    out.insert(v.clone());
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_local_var_names_stmts(then_body, out);
                collect_local_var_names_stmts(else_body, out);
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
                collect_local_var_names_stmts(body, out);
            }
            HirStmt::Switch { arms, default, .. } => {
                for a in arms {
                    collect_local_var_names_stmts(&a.body, out);
                }
                collect_local_var_names_stmts(default, out);
            }
            HirStmt::Label {
                stmt: Some(inner), ..
            } => {
                collect_local_var_names_stmts(std::slice::from_ref(inner.as_ref()), out);
            }
            _ => {}
        }
    }
}

fn collect_fn_excluded_callees(f: &HirFn, base_excluded: &BTreeSet<String>) -> BTreeSet<String> {
    let mut out = base_excluded.clone();
    for p in &f.params {
        if !p.name.is_empty() {
            out.insert(p.name.clone());
        }
    }
    collect_local_var_names_stmts(&f.body, &mut out);
    out
}

fn is_single_expr_accessor_fn(f: &HirFn) -> bool {
    f.body.len() == 1
        && matches!(
            &f.body[0],
            HirStmt::Return { value: Some(e), .. } if !expr_has_any_call_or_raw(e)
        )
}

fn canonical_c_struct_ptr_name(language: &str, raw_ty: &str) -> Option<String> {
    let parsed = parse_type(language, raw_ty);
    if parsed.pointer_depth == 0 || !matches!(parsed.kind, HirTypeKind::Named) {
        return None;
    }
    let mut s = raw_ty.trim().trim_end_matches(['*', '&', ' ']).trim();
    while let Some(rest) = strip_c_type_qualifier_prefix(s) {
        s = rest;
    }
    let base = s.split_whitespace().last().unwrap_or("").trim();
    if base.is_empty() {
        None
    } else {
        Some(base.to_string())
    }
}

/// Whole-workspace `EAP-RP` resource acquisition/release family discovery (`CWE-404` & `CWE-675`).
pub fn build_workspace_resource_graph(graph: &CodeGraph) -> ResourceGraph {
    let mut acc = VoteAccum::new();
    let mut inrepo_accessors: BTreeSet<String> = BTreeSet::new();
    let mut inrepo_rel_param_types: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for gf in &graph.files {
        if !matches!(gf.language, "c" | "cpp") {
            continue;
        }
        let is_nontest = !is_test_path(&gf.path);
        let local_static_fns = collect_static_fn_names(&gf.hir);
        for f in &gf.hir.functions {
            if !f.name.is_empty() && !f.body.is_empty() {
                if is_single_expr_accessor_fn(f) {
                    inrepo_accessors.insert(f.name.clone());
                }
                if f.params.len() == 1
                    && let Some(ty_str) = f.params[0].ty.as_deref()
                    && let Some(sname) = canonical_c_struct_ptr_name(gf.language, ty_str)
                {
                    inrepo_rel_param_types
                        .entry(f.name.clone())
                        .or_default()
                        .insert(sname);
                }
            }
            let mut acq_vars = BTreeMap::new();
            let excluded_callees = collect_fn_excluded_callees(f, &local_static_fns);
            collect_resource_votes_block(
                &f.body,
                &[],
                false,
                is_nontest,
                &excluded_callees,
                &mut acq_vars,
                &mut acc,
            );
        }
        for cls in &gf.hir.classes {
            for m in &cls.methods {
                let mut acq_vars = BTreeMap::new();
                let excluded_callees = collect_fn_excluded_callees(m, &local_static_fns);
                collect_resource_votes_block(
                    &m.body,
                    &[],
                    false,
                    is_nontest,
                    &excluded_callees,
                    &mut acq_vars,
                    &mut acc,
                );
            }
        }
    }

    // Filter candidate releasers by >= 90% terminal ratio (preferring non-test statistics).
    let mut valid_releasers: BTreeSet<String> = BTreeSet::new();
    for (r, &tot) in &acc.all_total {
        let nt_tot = acc.nontest_total.get(r).copied().unwrap_or(0);
        if nt_tot > 0 {
            let nt_term = acc.nontest_term.get(r).copied().unwrap_or(0);
            if nt_term.saturating_mul(10) >= nt_tot.saturating_mul(9) {
                valid_releasers.insert(r.clone());
            }
        } else if tot > 0 {
            let term = acc.all_term.get(r).copied().unwrap_or(0);
            if term.saturating_mul(10) >= tot.saturating_mul(9) {
                valid_releasers.insert(r.clone());
            }
        }
    }

    let mut rg = ResourceGraph {
        votes: acc.votes,
        consecutive_in_nontest: acc.consecutive_in_nontest,
        inrepo_accessors,
        inrepo_rel_param_types,
        ..ResourceGraph::default()
    };

    // Group votes by constructor `A` and enforce strict dominance.
    let mut by_acq: BTreeMap<&str, Vec<(&str, usize)>> = BTreeMap::new();
    for ((a, r), &cnt) in &rg.votes {
        if valid_releasers.contains(r) && !rg.inrepo_accessors.contains(a) {
            by_acq
                .entry(a.as_str())
                .or_default()
                .push((r.as_str(), cnt));
        }
    }

    for (a, mut cands) in by_acq {
        cands.sort_by(|x, y| y.1.cmp(&x.1).then_with(|| x.0.cmp(y.0)));
        let Some(&(r1, v1)) = cands.first() else {
            continue;
        };
        if v1 < 2 {
            continue;
        }
        let rev = rg
            .votes
            .get(&(r1.to_string(), a.to_string()))
            .copied()
            .unwrap_or(0);
        if v1 <= rev {
            continue;
        }
        let strictly_dominant = cands.iter().skip(1).all(|&(_, v2)| v1 > v2);
        if strictly_dominant {
            rg.pairs.insert((a.to_string(), r1.to_string()));
            rg.acquire_family.insert(a.to_string(), r1.to_string());
            rg.release_family.insert(r1.to_string(), r1.to_string());
        }
    }

    rg
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ResourceHandleState {
    Live { acq_fn: String, family: String },
    Released { rel_fn: String, rel_span: Span },
}

fn join_resource_states(
    a: &BTreeMap<String, ResourceHandleState>,
    b: &BTreeMap<String, ResourceHandleState>,
) -> BTreeMap<String, ResourceHandleState> {
    let mut out = BTreeMap::new();
    for (k, va) in a {
        if let Some(vb) = b.get(k) {
            match (va, vb) {
                (
                    ResourceHandleState::Live {
                        acq_fn: a1,
                        family: f1,
                    },
                    ResourceHandleState::Live {
                        acq_fn: a2,
                        family: f2,
                    },
                ) if f1 == f2 => {
                    let acq_fn = if a1 == a2 { a1.clone() } else { a2.clone() };
                    out.insert(
                        k.clone(),
                        ResourceHandleState::Live {
                            acq_fn,
                            family: f1.clone(),
                        },
                    );
                }
                (
                    ResourceHandleState::Released {
                        rel_fn: r1,
                        rel_span: s1,
                    },
                    ResourceHandleState::Released {
                        rel_fn: r2,
                        rel_span: s2,
                    },
                ) if r1 == r2 => {
                    let rel_span = if s1.start >= s2.start { *s1 } else { *s2 };
                    out.insert(
                        k.clone(),
                        ResourceHandleState::Released {
                            rel_fn: r1.clone(),
                            rel_span,
                        },
                    );
                }
                _ => {}
            }
        }
    }
    out
}

fn separated_by_preproc_else(source: &str, first_end: u32, second_start: u32) -> bool {
    if source.is_empty() || first_end >= second_start {
        return false;
    }
    let s = (first_end as usize).min(source.len());
    let e = (second_start as usize).min(source.len());
    let slice = &source[s..e];
    let mut depth: i32 = 0;
    let mut saw_else_at_zero = false;
    for line in slice.lines() {
        let t = line.trim_start();
        let Some(after_hash) = t.strip_prefix('#') else {
            continue;
        };
        let kw = after_hash
            .trim_start()
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .next()
            .unwrap_or("");
        if matches!(kw.as_bytes(), [b'i', b'f']) || kw == "ifdef" || kw == "ifndef" {
            depth += 1;
        } else if kw == "endif" {
            if depth == 0 && saw_else_at_zero {
                saw_else_at_zero = false;
            }
            depth -= 1;
            if depth < 0 {
                depth = 0;
            }
        } else if (kw == "else" || kw == "elif") && depth == 0 {
            saw_else_at_zero = true;
        }
    }
    saw_else_at_zero
}

/// Checks a single `(acq_fn, rel_fn)` pair against `ResourceGraph` for `CWE-404` (`MismatchedResourceRelease`).
pub fn check_mismatched_resource_release(
    acq_fn: &str,
    rel_fn: &str,
    rg: &ResourceGraph,
    span: Span,
    out: &mut Vec<RawFinding>,
) -> bool {
    if rg.inrepo_accessors.contains(acq_fn) {
        return false;
    }
    let Some(f1) = rg.acquire_family.get(acq_fn) else {
        return false;
    };
    let Some(f2) = rg.release_family.get(rel_fn) else {
        return false;
    };
    if f1 == f2 {
        return false;
    }
    if let (Some(t1), Some(t2)) = (
        rg.inrepo_rel_param_types.get(f1),
        rg.inrepo_rel_param_types.get(rel_fn),
    ) && t1.intersection(t2).next().is_some()
    {
        return false;
    }
    // Verify disjoint family `F2` has >= 1 constructor `A' != acq_fn` where `votes(A', R2) > votes(A', R1)`.
    let has_disjoint_ctor = rg.acquire_family.iter().any(|(a_prime, fam)| {
        fam == f2 && a_prime != acq_fn && {
            let v_r2 = rg
                .votes
                .get(&(a_prime.clone(), rel_fn.to_string()))
                .copied()
                .unwrap_or(0);
            let v_r1 = rg
                .votes
                .get(&(a_prime.clone(), f1.clone()))
                .copied()
                .unwrap_or(0);
            v_r2 > v_r1
        }
    });
    if !has_disjoint_ctor {
        return false;
    }
    let v1 = rg
        .votes
        .get(&(acq_fn.to_string(), f1.clone()))
        .copied()
        .unwrap_or(0);
    let v2 = rg
        .votes
        .get(&(acq_fn.to_string(), rel_fn.to_string()))
        .copied()
        .unwrap_or(0);
    if v1 > v2 {
        out.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::MismatchedResourceRelease,
            rule_tag: "eap_rp_mismatched_resource_release".to_string(),
            span,
            line_override: None,
            message: format!(
                "Layer A EAP-RP CWE-404: resource from `{acq_fn}` (family `{f1}`) released by disjoint releaser `{rel_fn}` (family `{f2}`)"
            ),
        });
        return true;
    }
    false
}

/// Checks a file's functions & methods for `CWE-404` (`MismatchedResourceRelease`) and
/// `CWE-675` (`DoubleResourceRelease`) using the workspace `ResourceGraph`.
pub fn check_resource_lifecycle(hir: &HirFile, rg: &ResourceGraph, findings: &mut Vec<RawFinding>) {
    check_resource_lifecycle_with_source(hir, "", rg, findings);
}

/// Source-aware variant of [`check_resource_lifecycle`] that suppresses `CWE-675` across
/// mutually exclusive preprocessor `#if ... #else/#elif ... #endif` branches.
pub fn check_resource_lifecycle_with_source(
    hir: &HirFile,
    source: &str,
    rg: &ResourceGraph,
    findings: &mut Vec<RawFinding>,
) {
    if !matches!(hir.language, "c" | "cpp") || rg.release_family.is_empty() {
        return;
    }
    let local_static_fns = collect_static_fn_names(hir);
    for f in &hir.functions {
        let mut state = BTreeMap::new();
        let excluded_callees = collect_fn_excluded_callees(f, &local_static_fns);
        check_resource_stmts(&f.body, source, rg, &excluded_callees, &mut state, findings);
    }
    for cls in &hir.classes {
        for m in &cls.methods {
            let mut state = BTreeMap::new();
            let excluded_callees = collect_fn_excluded_callees(m, &local_static_fns);
            check_resource_stmts(&m.body, source, rg, &excluded_callees, &mut state, findings);
        }
    }
}

fn check_resource_stmts(
    stmts: &[HirStmt],
    source: &str,
    rg: &ResourceGraph,
    local_static_fns: &BTreeSet<String>,
    state: &mut BTreeMap<String, ResourceHandleState>,
    out: &mut Vec<RawFinding>,
) {
    for (idx, st) in stmts.iter().enumerate() {
        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(v),
                init: Some(init_e),
                ..
            } => {
                if let Some(acq) = extract_acq_call_name(init_e)
                    && !local_static_fns.contains(&acq)
                    && let Some(fam) = rg.acquire_family.get(&acq)
                {
                    state.insert(
                        v.clone(),
                        ResourceHandleState::Live {
                            acq_fn: acq,
                            family: fam.clone(),
                        },
                    );
                } else {
                    state.remove(v);
                }
            }
            HirStmt::Assign {
                target: HirTarget::Ident(v),
                op: AssignOp::Assign,
                value,
                ..
            } => {
                if let Some(acq) = extract_acq_call_name(value)
                    && !local_static_fns.contains(&acq)
                    && let Some(fam) = rg.acquire_family.get(&acq)
                {
                    state.insert(
                        v.clone(),
                        ResourceHandleState::Live {
                            acq_fn: acq,
                            family: fam.clone(),
                        },
                    );
                } else {
                    state.remove(v);
                }
            }
            HirStmt::Expr { expr, .. } => {
                if let Some((rel_fn, var_name, span)) = extract_1arg_release_call(expr)
                    && !local_static_fns.contains(&rel_fn)
                {
                    match state.get(&var_name).cloned() {
                        Some(ResourceHandleState::Live { acq_fn, family }) => {
                            if check_mismatched_resource_release(&acq_fn, &rel_fn, rg, span, out)
                                || family == rel_fn
                                || rg.release_family.contains_key(&rel_fn)
                            {
                                state.insert(
                                    var_name,
                                    ResourceHandleState::Released {
                                        rel_fn,
                                        rel_span: span,
                                    },
                                );
                            }
                        }
                        Some(ResourceHandleState::Released {
                            rel_fn: prev_rel,
                            rel_span: prev_span,
                        }) => {
                            if prev_rel == rel_fn
                                && rg.release_family.contains_key(&rel_fn)
                                && !rg.consecutive_in_nontest.contains(&rel_fn)
                            {
                                if separated_by_preproc_else(source, prev_span.end, span.start) {
                                    state.insert(
                                        var_name,
                                        ResourceHandleState::Released {
                                            rel_fn,
                                            rel_span: span,
                                        },
                                    );
                                } else {
                                    out.push(RawFinding {
                                        layer: AnalysisLayer::CoreDualWpds,
                                        violation: ViolationKind::DoubleResourceRelease,
                                        rule_tag: "eap_rp_double_resource_release".to_string(),
                                        span,
                                        line_override: None,
                                        message: format!(
                                            "Layer A EAP-RP CWE-675: resource `{var_name}` released twice via `{rel_fn}` without intervening re-acquisition or guard"
                                        ),
                                    });
                                    state.remove(&var_name);
                                }
                            }
                        }
                        None => {
                            if rg.release_family.contains_key(&rel_fn) {
                                state.insert(
                                    var_name,
                                    ResourceHandleState::Released {
                                        rel_fn,
                                        rel_span: span,
                                    },
                                );
                            }
                        }
                    }
                }
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let cond_acq = extract_cond_acq(cond);
                if is_const_true_cond(cond) {
                    if let Some((v, acq)) = cond_acq
                        && !local_static_fns.contains(&acq)
                        && let Some(fam) = rg.acquire_family.get(&acq)
                    {
                        state.insert(
                            v,
                            ResourceHandleState::Live {
                                acq_fn: acq,
                                family: fam.clone(),
                            },
                        );
                    }
                    check_resource_stmts(then_body, source, rg, local_static_fns, state, out);
                    continue;
                }
                if is_const_false_cond(cond) {
                    check_resource_stmts(else_body, source, rg, local_static_fns, state, out);
                    continue;
                }

                let mut then_st = state.clone();
                let mut else_st = state.clone();
                if let Some((ref v, ref acq)) = cond_acq
                    && !local_static_fns.contains(acq)
                    && let Some(fam) = rg.acquire_family.get(acq)
                {
                    then_st.insert(
                        v.clone(),
                        ResourceHandleState::Live {
                            acq_fn: acq.clone(),
                            family: fam.clone(),
                        },
                    );
                }
                let keys: Vec<String> = state.keys().cloned().collect();
                for k in keys {
                    if matches!(state.get(&k), Some(ResourceHandleState::Released { .. }))
                        && expr_mentions_var(cond, &k)
                    {
                        then_st.remove(&k);
                        else_st.remove(&k);
                    } else if matches!(state.get(&k), Some(ResourceHandleState::Live { .. })) {
                        if is_null_sentinel_eq_guard(cond, &k) {
                            then_st.remove(&k);
                        } else if is_non_sentinel_guard_for(cond, &k) {
                            else_st.remove(&k);
                        }
                    }
                }

                check_resource_stmts(then_body, source, rg, local_static_fns, &mut then_st, out);
                check_resource_stmts(else_body, source, rg, local_static_fns, &mut else_st, out);

                let then_exits = stmts_unconditionally_exit(then_body);
                let else_exits = stmts_unconditionally_exit(else_body);
                if then_exits && !else_exits {
                    *state = else_st;
                } else if else_exits && !then_exits {
                    *state = then_st;
                } else if then_exits && else_exits {
                    state.clear();
                } else {
                    *state = join_resource_states(&then_st, &else_st);
                }
            }
            HirStmt::Loop { body, .. } => {
                // Never carry `Released` across loop iterations, and drop modified handles afterwards.
                let mut loop_st = BTreeMap::new();
                for (k, v) in state.iter() {
                    if matches!(v, ResourceHandleState::Live { .. }) {
                        loop_st.insert(k.clone(), v.clone());
                    }
                }
                check_resource_stmts(body, source, rg, local_static_fns, &mut loop_st, out);
                state.retain(|k, _| !stmts_mention_var(body, k));
            }
            HirStmt::Block { stmts: inner, .. } => {
                check_resource_stmts(inner, source, rg, local_static_fns, state, out);
            }
            HirStmt::Switch { arms, default, .. } => {
                let base = state.clone();
                for a in arms {
                    let mut arm_st = base.clone();
                    check_resource_stmts(&a.body, source, rg, local_static_fns, &mut arm_st, out);
                }
                let mut def_st = base;
                check_resource_stmts(default, source, rg, local_static_fns, &mut def_st, out);
                state.retain(|k, _| {
                    !arms.iter().any(|a| stmts_mention_var(&a.body, k))
                        && !stmts_mention_var(default, k)
                });
            }
            HirStmt::Label {
                stmt: Some(inner), ..
            } => {
                check_resource_stmts(
                    std::slice::from_ref(inner.as_ref()),
                    source,
                    rg,
                    local_static_fns,
                    state,
                    out,
                );
            }
            HirStmt::Return { .. } | HirStmt::Throw { .. } => {
                state.clear();
            }
            HirStmt::Goto { label, .. } => {
                let jumps_to_next = stmts.get(idx + 1).is_some_and(
                    |next_st| matches!(next_st, HirStmt::Label { name, .. } if name == label),
                );
                if !jumps_to_next {
                    state.clear();
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use maple_core::{ScanConfig, build_from_memory};

    #[test]
    fn resource_graph_cwe404_cwe675_structural_and_dominance() {
        let corpus = vec![
            (
                "app.c".to_string(),
                "c",
                r#"
                void good_f1(void) {
                    FILE *f = fopen("a.txt", "r");
                    if (f != NULL) { fclose(f); }
                }
                void good_f2(void) {
                    FILE *f = fopen("b.txt", "r");
                    fclose((FILE *)f);
                }
                void good_f3(void) {
                    FILE *f = freopen("c.txt", "w", stdin);
                    if (f != NULL) { fclose(f); }
                }
                void good_f4(void) {
                    FILE *f = freopen("d.txt", "w", stdin);
                    fclose(f);
                }
                void good_w1(void) {
                    HANDLE h = CreateFile("x", 0, 0, 0, 0, 0, 0);
                    if (h != INVALID_HANDLE_VALUE) { CloseHandle(h); }
                }
                void good_w2(void) {
                    HANDLE h = CreateFile("y", 0, 0, 0, 0, 0, 0);
                    CloseHandle((HANDLE)h);
                }
                void helper_not_releaser(void) {
                    FILE *f = fopen("z.txt", "r");
                    fflush(f);
                    fclose(f);
                }
                void good_f5(void) {
                    FILE *f = fopen("e.txt", "r");
                    fclose(f);
                }
                void good_f6(void) {
                    FILE *f = fopen("f.txt", "r");
                    fclose(f);
                }
                void good_f7(void) {
                    FILE *f = fopen("g.txt", "r");
                    fclose(f);
                }
                void good_f8(void) {
                    FILE *f = fopen("h.txt", "r");
                    fclose(f);
                }
                "#
                .to_string(),
            ),
            (
                "bad_404.c".to_string(),
                "c",
                r#"
                void bad_mismatch(void) {
                    FILE *data = fopen("m.txt", "w+");
                    if (data != NULL) {
                        CloseHandle((HANDLE)data);
                    }
                }
                void bad_double(void) {
                    FILE *data = fopen("d.txt", "w+");
                    fclose(data);
                    fclose(data);
                }
                void good_guarded_after_close(void) {
                    FILE *data = fopen("g.txt", "w+");
                    fclose(data);
                    if (data != NULL) {
                        fclose(data);
                    }
                }
                void good_reassigned_after_close(void) {
                    FILE *data = fopen("r.txt", "w+");
                    fclose(data);
                    data = NULL;
                    fclose(data);
                }
                "#
                .to_string(),
            ),
        ];
        let graph = build_from_memory(corpus, &ScanConfig::default());
        let rg = build_workspace_resource_graph(&graph);
        assert!(rg.acquire_family.len() >= 3, "rg={rg:?}");
        assert!(!rg.release_family.is_empty());

        let mut findings = Vec::new();
        check_resource_lifecycle(&graph.files[1].hir, &rg, &mut findings);
        assert_eq!(
            findings
                .iter()
                .filter(|f| f.violation == ViolationKind::MismatchedResourceRelease)
                .count(),
            1
        );
        assert_eq!(
            findings
                .iter()
                .filter(|f| f.violation == ViolationKind::DoubleResourceRelease)
                .count(),
            1
        );

        let preproc_src = r#"
void seed_1(void) { FILE *f = fopen("a", "r"); if (f) fclose(f); }
void seed_2(void) { FILE *f = fopen("b", "r"); if (f) fclose(f); }
FILE *bad_src(FILE *d) { d = fopen("c", "w+"); fclose(d); return d; }
void load_cfg(const char *path) {
    FILE *fp = fopen(path, "r");
    if (!fp) return;
#ifdef USE_V3
    {
        int ok = 1;
        fclose(fp);
        if (!ok) return;
    }
#else
    fclose(fp);
#endif
}
"#;
        let preproc_graph = build_from_memory(
            vec![("preproc_unit.c".to_string(), "c", preproc_src.to_string())],
            &ScanConfig::default(),
        );
        let preproc_rg = build_workspace_resource_graph(&preproc_graph);
        assert!(!preproc_rg.release_family.is_empty());
        let mut preproc_findings = Vec::new();
        check_resource_lifecycle_with_source(
            &preproc_graph.files[0].hir,
            &preproc_graph.files[0].source,
            &preproc_rg,
            &mut preproc_findings,
        );
        assert!(
            !preproc_findings
                .iter()
                .any(|f| f.violation == ViolationKind::DoubleResourceRelease),
            "unexpected CWE-675 across #ifdef/#else: {preproc_findings:?}"
        );

        let struct_src = r#"
typedef struct node { void *val; } node;
typedef struct client { int fd; } client;
void *get_node_val(node *n) { return n->val; }
void close_a(client *c) { free_c(c); }
void close_b(client *c) { free_c2(c); }
client *new_client(void) { return make_c(); }
void seed_c1(void) { client *c = new_client(); close_a(c); }
void seed_c2(void) { client *c = new_client(); close_a(c); }
void seed_c3(node *n) { client *c = get_node_val(n); close_b(c); }
void seed_c4(node *n) { client *c = get_node_val(n); close_b(c); }
void use_both(node *n) {
    client *c = get_node_val(n);
    close_a(c);
}
void use_new_with_b(void) {
    client *c = new_client();
    close_b(c);
}
"#;
        let struct_graph = build_from_memory(
            vec![("struct_unit.c".to_string(), "c", struct_src.to_string())],
            &ScanConfig::default(),
        );
        let struct_rg = build_workspace_resource_graph(&struct_graph);
        let mut struct_findings = Vec::new();
        check_resource_lifecycle_with_source(
            &struct_graph.files[0].hir,
            &struct_graph.files[0].source,
            &struct_rg,
            &mut struct_findings,
        );
        assert!(
            !struct_findings
                .iter()
                .any(|f| f.violation == ViolationKind::MismatchedResourceRelease),
            "unexpected CWE-404 on accessor or same-struct-ptr cleanup: {struct_findings:?}"
        );
    }
}
