//! Layer B — Hardened Epistemic Belief Ghost Lattice (`Ax1a`–`Ax6b`).
//!
//! Pure belief-contradiction axioms (ZERO hardcoded function/API/framework names):
//! - `Ax1a`: Lower-only index guard (`if (i >= 0) arr[i]`) where `may(i)` does not discharge `i < C`.
//! - `Ax1b+W-`: Upper-only signed index guard (`if (i < C)` or `if ((i - k) >= C)`) ONLY with
//!   negative-admitting witness `W_-`.
//! - `Ax2a`/`Ax2b`: Temporal deref-before-null-check & eager bitwise `&` null-guard.
//! - `Ax3`: Same-guard sibling null asymmetry (`!a[0]` and `a[1]->f` in same boolean guard).
//! - `Ax4`: Cast-aware zero-entropy / post-overflow vacuous guard (`p < 0`, `p == -1` without cast,
//!   `u < 0`, `var = a * b; if (var > INT_MAX - 1)` on 32-bit int without pre-mul guard).
//! - `Ax5a-mul`: `if (v > 0) v * k` (`k >= 2` or `v * v`) with `may(v) * k > T_max`.
//! - `Ax6a`: `if (v >= 0)` / `if (v <= 0)` without `v != 0` before `a / v`.
//! - `Ax6b`: Guard-disjunct-safe literal-zero fallthrough (abstains inside correlated/opaque branches).

use std::collections::BTreeSet;

use ironoak_hir::{BinOp, HirExpr, HirLiteral, HirTypeKind, IntOverflowBehavior, Span, UnaryOp};
use maple_core::axioms::is_null_ident;
use maple_core::{AnalysisLayer, ViolationKind};

use crate::domain::{AbstractVal, Env, INF, NEG_INF};

/// Internal raw finding record before minting into a sealed [`maple_core::Finding`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RawFinding {
    pub layer: AnalysisLayer,
    pub violation: ViolationKind,
    pub rule_tag: String,
    pub span: Span,
    pub line_override: Option<u32>,
    pub message: String,
}

/// Canonicalize an expression path for syntactic comparison (unwrapping casts).
pub fn expr_key(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.clone()),
        HirExpr::Field { base, field, .. } => Some(format!("{}.{}", expr_key(base)?, field)),
        HirExpr::Index { base, index, .. } => {
            let idx_s = match index.as_ref() {
                HirExpr::Lit {
                    value: HirLiteral::Int(n),
                    ..
                } => n.to_string(),
                HirExpr::Ident { name, .. } => name.clone(),
                _ => return None,
            };
            Some(format!("{}[{}]", expr_key(base)?, idx_s))
        }
        HirExpr::Deref { expr, .. } => Some(format!("*{}", expr_key(expr)?)),
        HirExpr::Cast { expr, .. } => expr_key(expr),
        _ => None,
    }
}

/// Canonicalize an expression path WITHOUT unwrapping casts (required for Ax4a/Ax4b
/// so explicit signed casts `(ssize_t)u < 0` NEVER trigger `ax4_unsigned_lt_zero`!).
pub fn expr_key_no_cast(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.clone()),
        HirExpr::Field { base, field, .. } => {
            Some(format!("{}.{}", expr_key_no_cast(base)?, field))
        }
        HirExpr::Index { base, index, .. } => {
            let idx_s = match index.as_ref() {
                HirExpr::Lit {
                    value: HirLiteral::Int(n),
                    ..
                } => n.to_string(),
                HirExpr::Ident { name, .. } => name.clone(),
                _ => return None,
            };
            Some(format!("{}[{}]", expr_key_no_cast(base)?, idx_s))
        }
        HirExpr::Deref { expr, .. } => Some(format!("*{}", expr_key_no_cast(expr)?)),
        _ => None,
    }
}

/// Extract an explicit constant integer literal (`0` or `-1`) — NEVER matches a variable or cast!
fn literal_int_exact(expr: &HirExpr) -> Option<i128> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Int(n),
            ..
        } => Some(*n as i128),
        HirExpr::Unary {
            op: UnaryOp::Neg,
            operand,
            ..
        } => literal_int_exact(operand).map(|v| -v),
        _ => None,
    }
}

pub fn is_null_lit(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Null | HirLiteral::Int(0),
            ..
        } => true,
        HirExpr::Ident { name, .. } => is_null_ident(name),
        _ => false,
    }
}

/// Ax2b: Check for eager bitwise `&` null-guard: `(p != NULL) & (p->f ...)` or `(p != NULL) & (*p ...)`.
pub fn check_ax2_bitwise_null_guard(cond: &HirExpr, out: &mut Vec<RawFinding>) {
    match cond {
        HirExpr::Binary {
            op: BinOp::BitAnd,
            left,
            right,
            span,
        } => {
            if let Some(var) = extract_nonnull_check_var(left)
                && expr_derefs_var(right, &var)
            {
                out.push(RawFinding {
                    layer: AnalysisLayer::Epistemic,
                    violation: ViolationKind::NullDeref,
                    rule_tag: "ax2_bitwise_null_guard".to_string(),
                    span: *span,
                    line_override: None,
                    message: format!(
                        "Ax2 epistemic contradiction: eager bitwise `&` evaluates dereference of `{var}` even when NULL"
                    ),
                });
            }
            check_ax2_bitwise_null_guard(left, out);
            check_ax2_bitwise_null_guard(right, out);
        }
        HirExpr::Binary { left, right, .. } => {
            check_ax2_bitwise_null_guard(left, out);
            check_ax2_bitwise_null_guard(right, out);
        }
        HirExpr::Unary { operand, .. } => check_ax2_bitwise_null_guard(operand, out),
        _ => {}
    }
}

fn extract_nonnull_check_var(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Binary {
            op: BinOp::Ne,
            left,
            right,
            ..
        } => {
            if is_null_lit(right) {
                expr_key(left)
            } else if is_null_lit(left) {
                expr_key(right)
            } else {
                None
            }
        }
        HirExpr::Ident { name, .. } => Some(name.clone()),
        _ => None,
    }
}

fn expr_derefs_var(expr: &HirExpr, var: &str) -> bool {
    match expr {
        HirExpr::Deref { expr: inner, .. } => expr_key(inner).as_deref() == Some(var),
        HirExpr::Field { base, .. } => {
            if expr_key(base).as_deref() == Some(var) {
                return true;
            }
            expr_derefs_var(base, var)
        }
        HirExpr::Index { base, index, .. } => {
            expr_key(base).as_deref() == Some(var)
                || expr_derefs_var(base, var)
                || expr_derefs_var(index, var)
        }
        HirExpr::Binary { left, right, .. } => {
            expr_derefs_var(left, var) || expr_derefs_var(right, var)
        }
        HirExpr::Unary { operand, .. } => expr_derefs_var(operand, var),
        HirExpr::Call { callee, args, .. } => {
            expr_derefs_var(callee, var) || args.iter().any(|a| expr_derefs_var(&a.value, var))
        }
        _ => false,
    }
}

/// Ax3: Same-guard sibling null asymmetry.
pub fn check_ax3_sibling_null_asymmetry(cond: &HirExpr, out: &mut Vec<RawFinding>) {
    let mut terms = Vec::new();
    flatten_or_terms(cond, &mut terms);
    if terms.len() >= 2 {
        check_asymmetry_in_sequence(&terms, true, out);
        return;
    }
    let mut and_terms = Vec::new();
    flatten_and_terms(cond, &mut and_terms);
    if and_terms.len() >= 2 {
        check_asymmetry_in_sequence(&and_terms, false, out);
    }
}

fn flatten_or_terms<'a>(expr: &'a HirExpr, out: &mut Vec<&'a HirExpr>) {
    if let HirExpr::Binary {
        op: BinOp::Or,
        left,
        right,
        ..
    } = expr
    {
        flatten_or_terms(left, out);
        flatten_or_terms(right, out);
    } else {
        out.push(expr);
    }
}

fn flatten_and_terms<'a>(expr: &'a HirExpr, out: &mut Vec<&'a HirExpr>) {
    if let HirExpr::Binary {
        op: BinOp::And,
        left,
        right,
        ..
    } = expr
    {
        flatten_and_terms(left, out);
        flatten_and_terms(right, out);
    } else {
        out.push(expr);
    }
}

fn check_asymmetry_in_sequence(terms: &[&HirExpr], is_or_chain: bool, out: &mut Vec<RawFinding>) {
    let mut checked_slots: BTreeSet<(String, i64)> = BTreeSet::new();
    let mut checked_bases: BTreeSet<String> = BTreeSet::new();

    for term in terms {
        let mut derefs: Vec<(String, i64, Span)> = Vec::new();
        collect_indexed_field_derefs(term, &mut derefs);
        for (base_k, idx2, sp) in derefs {
            if checked_bases.contains(&base_k) && !checked_slots.contains(&(base_k.clone(), idx2)) {
                out.push(RawFinding {
                    layer: AnalysisLayer::Epistemic,
                    violation: ViolationKind::NullDeref,
                    rule_tag: "ax3_sibling_null_asymmetry".to_string(),
                    span: sp,
                    line_override: None,
                    message: format!(
                        "Ax3 epistemic contradiction: sibling slot of `{base_k}` was NULL-checked in this guard, but `{base_k}[{idx2}]` is dereferenced unchecked"
                    ),
                });
                return;
            }
        }
        let slot = if is_or_chain {
            extract_null_checked_indexed_slot(term)
        } else {
            extract_nonnull_checked_indexed_slot(term)
        };
        if let Some((base_k, idx)) = slot {
            checked_bases.insert(base_k.clone());
            checked_slots.insert((base_k, idx));
        }
    }
}

fn extract_null_checked_indexed_slot(expr: &HirExpr) -> Option<(String, i64)> {
    match expr {
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => extract_indexed_slot(operand),
        HirExpr::Binary {
            op: BinOp::Eq,
            left,
            right,
            ..
        } => {
            if is_null_lit(right) {
                extract_indexed_slot(left)
            } else if is_null_lit(left) {
                extract_indexed_slot(right)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn extract_nonnull_checked_indexed_slot(expr: &HirExpr) -> Option<(String, i64)> {
    match expr {
        HirExpr::Binary {
            op: BinOp::Ne,
            left,
            right,
            ..
        } => {
            if is_null_lit(right) {
                extract_indexed_slot(left)
            } else if is_null_lit(left) {
                extract_indexed_slot(right)
            } else {
                None
            }
        }
        HirExpr::Index { .. } => extract_indexed_slot(expr),
        _ => None,
    }
}

fn extract_indexed_slot(expr: &HirExpr) -> Option<(String, i64)> {
    if let HirExpr::Index { base, index, .. } = expr
        && let HirExpr::Lit {
            value: HirLiteral::Int(k),
            ..
        } = index.as_ref()
    {
        return Some((expr_key(base)?, *k));
    }
    None
}

fn collect_indexed_field_derefs(expr: &HirExpr, out: &mut Vec<(String, i64, Span)>) {
    match expr {
        HirExpr::Field { base, span, .. } => {
            if let Some((b, k)) = extract_indexed_slot(base) {
                out.push((b, k, *span));
            }
            collect_indexed_field_derefs(base, out);
        }
        HirExpr::Deref { expr: inner, span } => {
            if let Some((b, k)) = extract_indexed_slot(inner) {
                out.push((b, k, *span));
            }
            collect_indexed_field_derefs(inner, out);
        }
        HirExpr::Binary { left, right, .. } => {
            collect_indexed_field_derefs(left, out);
            collect_indexed_field_derefs(right, out);
        }
        HirExpr::Unary { operand, .. } => collect_indexed_field_derefs(operand, out),
        HirExpr::Call { callee, args, .. } => {
            collect_indexed_field_derefs(callee, out);
            for a in args {
                collect_indexed_field_derefs(&a.value, out);
            }
        }
        HirExpr::Index { base, index, .. } => {
            collect_indexed_field_derefs(base, out);
            collect_indexed_field_derefs(index, out);
        }
        _ => {}
    }
}

fn expr_call_name_no_cast(mut expr: &HirExpr) -> Option<&str> {
    loop {
        match expr {
            HirExpr::AssignExpr { value, .. } => expr = value,
            HirExpr::Call {
                callee,
                is_new: false,
                ..
            } => {
                if let HirExpr::Ident { name, .. } = callee.as_ref() {
                    return Some(name.as_str());
                }
                return None;
            }
            _ => return None,
        }
    }
}

fn classify_ax4_no_cast(
    expr: &HirExpr,
    env: &Env,
    fn_returns_pointer: &BTreeSet<String>,
    fn_returns_unsigned: &BTreeSet<String>,
) -> Option<(String, bool, bool)> {
    if let Some(k) = expr_key_no_cast(expr)
        && let Some(v) = env.vars.get(&k)
        && (v.is_pointer || v.is_unsigned)
    {
        return Some((k, v.is_pointer, v.is_unsigned));
    }
    if let HirExpr::AssignExpr { value, .. } = expr {
        return classify_ax4_no_cast(value, env, fn_returns_pointer, fn_returns_unsigned);
    }
    if let Some(fname) = expr_call_name_no_cast(expr) {
        let is_ptr = fn_returns_pointer.contains(fname);
        let is_uns = !is_ptr && fn_returns_unsigned.contains(fname);
        if is_ptr || is_uns {
            return Some((format!("{fname}(...)"), is_ptr, is_uns));
        }
    }
    None
}

/// Ax4: Cast-aware zero-entropy / vacuous guard & post-overflow check.
pub fn check_ax4_vacuous_guard(
    cond: &HirExpr,
    env: &Env,
    eval_num: &dyn Fn(&HirExpr, &Env) -> Option<i128>,
    language: &str,
    out: &mut Vec<RawFinding>,
) {
    let empty = BTreeSet::new();
    check_ax4_vacuous_guard_with_ws(cond, env, eval_num, language, &empty, &empty, out);
}

/// Workspace-aware Ax4: extends [`check_ax4_vacuous_guard`] to direct `HirExpr::Call` expressions
/// whose callees belong to `fn_returns_pointer` or `fn_returns_unsigned` (`CWE-253`).
pub fn check_ax4_vacuous_guard_with_ws(
    cond: &HirExpr,
    env: &Env,
    eval_num: &dyn Fn(&HirExpr, &Env) -> Option<i128>,
    language: &str,
    fn_returns_pointer: &BTreeSet<String>,
    fn_returns_unsigned: &BTreeSet<String>,
    out: &mut Vec<RawFinding>,
) {
    if !matches!(language, "c" | "cpp") {
        return;
    }
    match cond {
        HirExpr::Binary {
            op,
            left,
            right,
            span,
        } => {
            if matches!(op, BinOp::Lt | BinOp::Le)
                && let Some(rhs_val) = literal_int_exact(right)
                && ((matches!(op, BinOp::Lt) && rhs_val == 0)
                    || (matches!(op, BinOp::Le) && rhs_val == -1))
                && let Some((k, is_ptr, is_uns)) =
                    classify_ax4_no_cast(left, env, fn_returns_pointer, fn_returns_unsigned)
            {
                if is_ptr {
                    out.push(RawFinding {
                        layer: AnalysisLayer::Epistemic,
                        violation: ViolationKind::VacuousReturnCheck,
                        rule_tag: "ax4_pointer_lt_zero".to_string(),
                        span: *span,
                        line_override: None,
                        message: format!(
                            "Ax4 zero-entropy guard: pointer `{k}` compared `< 0` (always false; NULL check fails)"
                        ),
                    });
                } else if is_uns {
                    out.push(RawFinding {
                        layer: AnalysisLayer::Epistemic,
                        violation: ViolationKind::VacuousReturnCheck,
                        rule_tag: "ax4_unsigned_lt_zero".to_string(),
                        span: *span,
                        line_override: None,
                        message: format!(
                            "Ax4 zero-entropy guard: unsigned `{k}` compared `< 0` (vacuously false)"
                        ),
                    });
                }
            }
            if matches!(op, BinOp::Gt | BinOp::Ge)
                && let Some(lhs_val) = literal_int_exact(left)
                && ((matches!(op, BinOp::Gt) && lhs_val == 0)
                    || (matches!(op, BinOp::Ge) && lhs_val == -1))
                && let Some((k, is_ptr, is_uns)) =
                    classify_ax4_no_cast(right, env, fn_returns_pointer, fn_returns_unsigned)
            {
                if is_ptr {
                    out.push(RawFinding {
                        layer: AnalysisLayer::Epistemic,
                        violation: ViolationKind::VacuousReturnCheck,
                        rule_tag: "ax4_pointer_lt_zero".to_string(),
                        span: *span,
                        line_override: None,
                        message: format!(
                            "Ax4 zero-entropy guard: pointer `{k}` compared `< 0` (always false)"
                        ),
                    });
                } else if is_uns {
                    out.push(RawFinding {
                        layer: AnalysisLayer::Epistemic,
                        violation: ViolationKind::VacuousReturnCheck,
                        rule_tag: "ax4_unsigned_lt_zero".to_string(),
                        span: *span,
                        line_override: None,
                        message: format!(
                            "Ax4 zero-entropy guard: unsigned `{k}` compared `< 0` (vacuously false)"
                        ),
                    });
                }
            }
            // CWE-253: `p == -1` on pointer without `(void*)-1` cast (`literal_int_exact` rejects casts!).
            if matches!(op, BinOp::Eq | BinOp::Ne) {
                let ptr_target = if literal_int_exact(right) == Some(-1) {
                    classify_ax4_no_cast(left, env, fn_returns_pointer, fn_returns_unsigned)
                } else if literal_int_exact(left) == Some(-1) {
                    classify_ax4_no_cast(right, env, fn_returns_pointer, fn_returns_unsigned)
                } else {
                    None
                };
                if let Some((k, true, _)) = ptr_target {
                    out.push(RawFinding {
                        layer: AnalysisLayer::Epistemic,
                        violation: ViolationKind::VacuousReturnCheck,
                        rule_tag: "ax4_pointer_eq_neg_one".to_string(),
                        span: *span,
                        line_override: None,
                        message: format!(
                            "Ax4 CWE-253: pointer `{k}` compared directly to integer `-1` without pointer cast"
                        ),
                    });
                }
            }
            // Ax4c: Post-multiplication vacuous overflow check (`var > INT_MAX - 1`).
            if matches!(op, BinOp::Gt | BinOp::Ge)
                && let Some(rhs_val) = eval_num(right, env)
                && rhs_val >= 2_147_483_646
                && let Some(k) = expr_key(left)
                && let Some(v) = env.vars.get(&k)
                && let Some((ref a, ref b)) = v.from_mul_pair
                && !env.mul_overflow_guarded.contains(&(a.clone(), b.clone()))
                && !env.mul_overflow_guarded.contains(&(b.clone(), a.clone()))
            {
                let is_64bit = v
                    .hir_type
                    .as_ref()
                    .and_then(|t| t.bit_width())
                    .is_some_and(|w| w >= 64);
                if !is_64bit {
                    out.push(RawFinding {
                        layer: AnalysisLayer::Epistemic,
                        violation: ViolationKind::SignedIntOverflow,
                        rule_tag: "ax4_post_overflow_vacuous_guard".to_string(),
                        span: *span,
                        line_override: None,
                        message: format!(
                            "Ax4 post-overflow vacuous guard: `{k}` (= `{a} * {b}`) checked `> INT_MAX - 1` after 32-bit overflow already occurred"
                        ),
                    });
                }
            }
            check_ax4_vacuous_guard_with_ws(
                left,
                env,
                eval_num,
                language,
                fn_returns_pointer,
                fn_returns_unsigned,
                out,
            );
            check_ax4_vacuous_guard_with_ws(
                right,
                env,
                eval_num,
                language,
                fn_returns_pointer,
                fn_returns_unsigned,
                out,
            );
        }
        HirExpr::Unary { operand, .. } => {
            check_ax4_vacuous_guard_with_ws(
                operand,
                env,
                eval_num,
                language,
                fn_returns_pointer,
                fn_returns_unsigned,
                out,
            );
        }
        _ => {}
    }
}

/// Ax1a & Ax1b+W-: Partial index-guard epistemic self-contradiction at `arr[idx]`.
pub fn check_ax1_partial_index_guard(
    idx_expr: &HirExpr,
    idx_val: &AbstractVal,
    cap_upper: i128,
    env: &Env,
    language: &str,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    if !matches!(language, "c" | "cpp" | "java" | "csharp") {
        return;
    }
    if let Some(m) = idx_val.num.must
        && (m.lo < 0 || m.hi >= cap_upper)
    {
        return;
    }
    if idx_val.checked_lower_nonneg
        && !idx_val.checked_upper
        && idx_val.num.may.hi >= cap_upper
        && idx_val.num.may.hi >= INF / 2
    {
        out.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::OutOfBoundsRead,
            rule_tag: "ax1a_lower_only_index_guard".to_string(),
            span,
            line_override: None,
            message: format!(
                "Ax1a epistemic contradiction: index guarded `>= 0` but lacks upper bound `< {cap_upper}`"
            ),
        });
        return;
    }

    let is_shifted_sub = matches!(idx_expr, HirExpr::Binary { op: BinOp::Sub, .. });
    let is_unbounded_below =
        idx_val.num.may.lo <= NEG_INF / 2 || (is_shifted_sub && idx_val.parse_witness);
    let has_neg_witness = idx_val.neg_witness
        || idx_val.parse_witness
        || env.has_sibling_neg_check
        || (is_shifted_sub && idx_val.num.may.lo <= NEG_INF / 2);
    if !idx_val.is_unsigned
        && idx_val.checked_upper
        && !idx_val.checked_lower_nonneg
        && idx_val.num.may.lo < 0
        && is_unbounded_below
        && has_neg_witness
    {
        out.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::OutOfBoundsRead,
            rule_tag: "ax1b_upper_only_signed_guard_with_neg_witness".to_string(),
            span,
            line_override: None,
            message: format!(
                "Ax1b epistemic contradiction: signed index upper-guarded `< {cap_upper}` without `>= 0` check despite negative-admitting witness"
            ),
        });
    }
}

/// Ax5a-mul (CWE-190) & Ax5a-neg-mul (CWE-191):
/// - `if (v > 0) { ... v * k ... }` with `may(v).hi * k > T_max`,
/// - `if (v < 0) { ... v * k ... }` with `may(v).lo * k < T_min` (mirror underflow half-guard).
///
/// Runs across ALL fixed-width signed integer languages (C, C++, Java, C#, Go, Rust, Kotlin, Swift).
pub fn check_ax5a_mul_overflow(
    left: &HirExpr,
    right: &HirExpr,
    lv: &AbstractVal,
    rv: &AbstractVal,
    language: &str,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    let sem = ironoak_hir::language_semantics(language);
    if sem.default_int_bits.is_none()
        || matches!(
            sem.signed_int_overflow,
            IntOverflowBehavior::ArbitraryPrecision | IntOverflowBehavior::Float64
        )
    {
        return;
    }
    let is_float = |v: &AbstractVal| {
        v.float_const.is_some()
            || v.hir_type
                .as_ref()
                .is_some_and(|t| matches!(t.kind, HirTypeKind::Float(_)))
    };
    if lv.is_unsigned || rv.is_unsigned || is_float(lv) || is_float(rv) {
        return;
    }
    let default_bits = sem.default_int_bits.unwrap_or(32);

    // 1. Positive half-guard `if (v > 0) v * k` (CWE-190).
    let (guarded_pos, pos_factor) =
        if lv.checked_lower_gt_zero && !lv.checked_upper && lv.num.may.hi >= INF / 2 {
            if let Some(k) = rv.num.as_exact()
                && k >= 2
            {
                (Some(lv), Some(k))
            } else if expr_key(left).is_some() && expr_key(left) == expr_key(right) {
                (Some(lv), Some(2))
            } else {
                (None, None)
            }
        } else if rv.checked_lower_gt_zero
            && !rv.checked_upper
            && rv.num.may.hi >= INF / 2
            && let Some(k) = lv.num.as_exact()
            && k >= 2
        {
            (Some(rv), Some(k))
        } else {
            (None, None)
        };

    if let (Some(v), Some(k)) = (guarded_pos, pos_factor) {
        let bits = v.signed_bits.unwrap_or(default_bits);
        let t_max: i128 = match bits {
            8 => i8::MAX as i128,
            16 => i16::MAX as i128,
            64 => i64::MAX as i128,
            _ => i32::MAX as i128,
        };
        if v.num.may.hi.saturating_mul(k) > t_max {
            out.push(RawFinding {
                layer: AnalysisLayer::Epistemic,
                violation: ViolationKind::SignedIntOverflow,
                rule_tag: "ax5a_mul_overflow_half_guard".to_string(),
                span,
                line_override: None,
                message: format!(
                    "Ax5a-mul epistemic contradiction: signed {bits}-bit variable guarded `> 0` multiplied without upper-bound overflow guard"
                ),
            });
            return;
        }
    }

    // 2. Negative mirror half-guard `if (v < 0) v * k` (CWE-191 underflow).
    let (guarded_neg, neg_factor) =
        if lv.checked_upper_lt_zero && !lv.checked_lower_nonneg && lv.num.may.lo <= NEG_INF / 2 {
            if let Some(k) = rv.num.as_exact()
                && k >= 2
            {
                (Some(lv), Some(k))
            } else {
                (None, None)
            }
        } else if rv.checked_upper_lt_zero
            && !rv.checked_lower_nonneg
            && rv.num.may.lo <= NEG_INF / 2
            && let Some(k) = lv.num.as_exact()
            && k >= 2
        {
            (Some(rv), Some(k))
        } else {
            (None, None)
        };

    if let (Some(v), Some(k)) = (guarded_neg, neg_factor) {
        let bits = v.signed_bits.unwrap_or(default_bits);
        let t_min: i128 = match bits {
            8 => i8::MIN as i128,
            16 => i16::MIN as i128,
            64 => i64::MIN as i128,
            _ => i32::MIN as i128,
        };
        if v.num.may.lo.saturating_mul(k) < t_min {
            out.push(RawFinding {
                layer: AnalysisLayer::Epistemic,
                violation: ViolationKind::SignedIntOverflow,
                rule_tag: "ax5a_neg_mul_underflow_half_guard".to_string(),
                span,
                line_override: None,
                message: format!(
                    "Ax5a-neg-mul epistemic contradiction: signed {bits}-bit variable guarded `< 0` multiplied without lower-bound underflow guard"
                ),
            });
        }
    }
}

/// Ax6a & Guard-Disjunct-Safe Ax6b (CWE-369).
pub fn check_ax6_div_zero(
    denom: &AbstractVal,
    env: &Env,
    language: &str,
    span: Span,
    out: &mut Vec<RawFinding>,
) {
    if !matches!(
        language,
        "c" | "cpp" | "java" | "csharp" | "go" | "rust" | "kotlin" | "swift" | "python"
    ) {
        return;
    }
    if denom.checked_nonzero {
        return;
    }
    if denom.num.may.lo > 0 || denom.num.may.hi < 0 {
        return;
    }
    if denom.checked_zero_inclusive_half_guard {
        out.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::DivisionByZero,
            rule_tag: "ax6a_div_zero_half_guard".to_string(),
            span,
            line_override: None,
            message: "Ax6a epistemic contradiction: divisor guarded `>= 0` or `<= 0` (admitting 0) without `!= 0` check".to_string(),
        });
    } else if denom.maybe_zero_fallthrough && !env.in_conditional_branch {
        // Guard-disjunct-safe Ax6b: only fire literal-zero fallthrough when division is NOT
        // guarded by an outer/correlated conditional flag (eliminates Redis & Juliet correlated-flag FPs).
        out.push(RawFinding {
            layer: AnalysisLayer::Epistemic,
            violation: ViolationKind::DivisionByZero,
            rule_tag: "ax6b_div_zero_fallthrough".to_string(),
            span,
            line_override: None,
            message: "Ax6b epistemic contradiction: literal zero initialization can fall through to division without `!= 0` guard".to_string(),
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ironoak_hir::HirArg;

    #[test]
    fn ax4_with_ws_detects_direct_call_and_respects_casts() {
        let mut ptrs = BTreeSet::new();
        ptrs.insert(String::from("my_ptr_fn"));
        let mut uns = BTreeSet::new();
        uns.insert(String::from("my_len_fn"));

        let sp = Span::new(0, 10);
        let call_ptr = HirExpr::Call {
            callee: Box::new(HirExpr::Ident {
                name: String::from("my_ptr_fn"),
                span: sp,
            }),
            args: Vec::<HirArg>::new(),
            is_new: false,
            optional: false,
            span: sp,
        };
        let cond_ptr_lt_zero = HirExpr::Binary {
            op: BinOp::Lt,
            left: Box::new(call_ptr),
            right: Box::new(HirExpr::Lit {
                value: HirLiteral::Int(0),
                span: sp,
            }),
            span: sp,
        };

        let env = Env::new_reachable();
        let eval_zero = |_: &HirExpr, _: &Env| -> Option<i128> { None };
        let mut out = Vec::new();
        check_ax4_vacuous_guard_with_ws(
            &cond_ptr_lt_zero,
            &env,
            &eval_zero,
            "c",
            &ptrs,
            &uns,
            &mut out,
        );
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].violation, ViolationKind::VacuousReturnCheck);

        // Casted call `(long)my_len_fn() < 0` MUST NOT fire!
        let call_uns = HirExpr::Call {
            callee: Box::new(HirExpr::Ident {
                name: String::from("my_len_fn"),
                span: sp,
            }),
            args: Vec::<HirArg>::new(),
            is_new: false,
            optional: false,
            span: sp,
        };
        let casted = HirExpr::Cast {
            ty: String::from("long"),
            expr: Box::new(call_uns.clone()),
            span: sp,
        };
        let cond_cast = HirExpr::Binary {
            op: BinOp::Lt,
            left: Box::new(casted),
            right: Box::new(HirExpr::Lit {
                value: HirLiteral::Int(0),
                span: sp,
            }),
            span: sp,
        };
        out.clear();
        check_ax4_vacuous_guard_with_ws(&cond_cast, &env, &eval_zero, "c", &ptrs, &uns, &mut out);
        assert!(out.is_empty());

        // Uncasted `my_len_fn() <= -1` MUST fire!
        let cond_uns_le = HirExpr::Binary {
            op: BinOp::Le,
            left: Box::new(call_uns),
            right: Box::new(HirExpr::Lit {
                value: HirLiteral::Int(-1),
                span: sp,
            }),
            span: sp,
        };
        check_ax4_vacuous_guard_with_ws(&cond_uns_le, &env, &eval_zero, "c", &ptrs, &uns, &mut out);
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].violation, ViolationKind::VacuousReturnCheck);

        // Dereferenced pointer write `(*fd_ptr = int_fn()) < 0` MUST NOT fire even when `fd_ptr` is a pointer in `env.vars`!
        let mut env_ptr = Env::new_reachable();
        let mut ptr_av = AbstractVal::unknown();
        ptr_av.is_pointer = true;
        env_ptr.vars.insert(String::from("fd_ptr"), ptr_av);
        let call_int = HirExpr::Call {
            callee: Box::new(HirExpr::Ident {
                name: String::from("my_int_fn"),
                span: sp,
            }),
            args: Vec::<HirArg>::new(),
            is_new: false,
            optional: false,
            span: sp,
        };
        let assign_deref = HirExpr::AssignExpr {
            target: ironoak_hir::HirTarget::Ident(String::from("fd_ptr")),
            op: ironoak_hir::AssignOp::Assign,
            value: Box::new(call_int),
            span: sp,
        };
        let cond_deref = HirExpr::Binary {
            op: BinOp::Lt,
            left: Box::new(assign_deref),
            right: Box::new(HirExpr::Lit {
                value: HirLiteral::Int(0),
                span: sp,
            }),
            span: sp,
        };
        out.clear();
        check_ax4_vacuous_guard_with_ws(
            &cond_deref,
            &env_ptr,
            &eval_zero,
            "c",
            &ptrs,
            &uns,
            &mut out,
        );
        assert!(out.is_empty());
    }
}
