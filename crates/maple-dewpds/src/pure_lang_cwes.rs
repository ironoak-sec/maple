//! Pure Language-Specification Layer A CWE Oracles — ZERO stdlib/framework names!
//!
//! - `CWE-674`: Unconditional self-recursion with zero base-case return.
//! - `CWE-835`: Pure-CPU infinite loop (zero exits, zero external/I/O calls).
//! - `CWE-617`: Unconditionally reachable `assert(0)` / `assert(false)`.
//! - `CWE-843a`: In-repo function-pointer call arity or hard ABI-kind mismatch (`void* <-> T*` allowed).
//! - `CWE-134`: Self-witnessing variadic format polymorphism (intra-file AND whole-workspace!).
//! - `EAP-RP` (`CWE-667`): 4-axiom Dyck-1 double-lock & whole-workspace AB-BA lock-order deadlock cycles.

use std::collections::{BTreeMap, BTreeSet};

use ironoak_hir::{BinOp, HirExpr, HirFile, HirFn, HirLiteral, HirStmt, HirType, Span};
use maple_core::axioms::{is_assert_kw, is_receiver_ident, is_string_type_name};
use maple_core::{AnalysisLayer, CodeGraph, ViolationKind};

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
