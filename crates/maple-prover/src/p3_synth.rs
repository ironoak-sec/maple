//! Primitive 3 Synthesizer: Concrete Arithmetic & Bounds Witnesses -> Language-Spec-Bounds/Arith-Oracle.
//!
//! Strictly honors `LangSpec`:
//! - Never synthesizes `SignedIntOverflow` for arbitrary-precision languages (Python, Ruby).
//! - Validates `seq[-1]` via `LangSpec::allows_negative_indexing` (legal in Python, OOB in C).
//! - Synthesizes concrete witnesses for C buffer overflows, C signed `int32` overflows,
//!   and unguarded HTTP/C division-by-zero traps (`d = 0`).

use std::collections::{HashMap, HashSet};

use ironoak_hir::{BinOp, HirExpr, HirFn, HirLiteral, HirStmt, HirTarget, UnaryOp};
use maple_core::{EntryKind, LangSpec, PathStep, WitnessInput};
use maple_graph::{GraphFile, ResolvedEntry};
use maple_oracle::p3::{ValueCheck, verify_p3_value};

use crate::p1_synth::extract_http_source;
use crate::{ProveCtx, callee_leaf};

#[derive(Clone, Default)]
struct P3Env {
    /// Untrusted numeric variables (C integer params or HTTP-parsed `int(request.GET[...])`).
    untrusted_nums: HashMap<String, String>,
    /// Variables proven non-zero by a dominating guard (`if d == 0: return`, `if d != 0:`).
    nonzero_guarded: HashSet<String>,
    /// Variables proven bounded by a dominating comparison (`if i >= N: return`, `if n > MAX: return`).
    bounds_guarded: HashSet<String>,
    /// Known fixed buffer/sequence capacities (`char buf[N]`, `malloc(N)`, `seq = [1, 2, 3]`).
    capacities: HashMap<String, usize>,
    /// Trace steps along `pi`.
    steps: Vec<PathStep>,
    /// Inside a `try ... except ZeroDivisionError:` handler.
    in_zero_div_try: bool,
}

pub(crate) fn prove_p3_entry(
    gf: &GraphFile,
    resolved: &ResolvedEntry,
    hir_fn: &HirFn,
    spec: LangSpec,
    ctx: &mut ProveCtx,
) {
    let mut env = P3Env::default();
    env.steps.push(PathStep {
        file: gf.path.clone(),
        line: resolved.entry.line,
        description: format!(
            "Enter {} `{}`",
            resolved.entry.kind.as_str(),
            resolved.entry.function
        ),
        snippet: gf.line_text(resolved.entry.line).trim().to_string(),
    });

    if resolved.entry.kind == EntryKind::CEntryPoint {
        for p in &hir_fn.params {
            let ty_lo = p.ty.as_deref().unwrap_or("").to_ascii_lowercase();
            let is_int_param = ty_lo.contains("int")
                || ty_lo.contains("short")
                || ty_lo.contains("long")
                || ty_lo.contains("size_t")
                || ty_lo.is_empty();
            let is_ptr = ty_lo.contains('*');
            if is_int_param && !is_ptr {
                env.untrusted_nums
                    .insert(p.name.clone(), format!("param `{}`", p.name));
            }
        }
    }

    let req_param = resolved.http_param.as_deref();
    walk_stmts(gf, resolved, &hir_fn.body, req_param, spec, &mut env, ctx);
}

fn walk_stmts(
    gf: &GraphFile,
    resolved: &ResolvedEntry,
    stmts: &[HirStmt],
    req_param: Option<&str>,
    spec: LangSpec,
    env: &mut P3Env,
    ctx: &mut ProveCtx,
) {
    for stmt in stmts {
        match stmt {
            HirStmt::VarDecl {
                target: HirTarget::Ident(var),
                init,
                span,
                ..
            } => {
                let line = gf.line_of(span.start);
                // Detect fixed-size C stack array `char buf[N]` or `int arr[N]`.
                if let Some(cap) = parse_c_array_cap(gf.line_text(line), var) {
                    env.capacities.insert(var.clone(), cap);
                }
                if let Some(expr) = init {
                    check_expr(gf, resolved, expr, line, spec, env, ctx);
                    bind_var(gf, var, expr, line, req_param, env);
                }
            }
            HirStmt::Assign {
                target,
                value,
                span,
                ..
            } => {
                let line = gf.line_of(span.start);
                check_expr(gf, resolved, value, line, spec, env, ctx);
                match target {
                    HirTarget::Ident(var) => {
                        bind_var(gf, var, value, line, req_param, env);
                    }
                    HirTarget::Index { base, index } => {
                        check_index_access(
                            gf,
                            resolved,
                            IndexOp {
                                base,
                                index,
                                is_write: true,
                                line,
                            },
                            spec,
                            env,
                            ctx,
                        );
                    }
                    _ => {}
                }
            }
            HirStmt::Expr { expr, span } => {
                let line = gf.line_of(span.start);
                check_expr(gf, resolved, expr, line, spec, env, ctx);
            }
            HirStmt::Return {
                value: Some(expr),
                span,
            } => {
                let line = gf.line_of(span.start);
                check_expr(gf, resolved, expr, line, spec, env, ctx);
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => {
                let line = gf.line_of(span.start);
                check_expr(gf, resolved, cond, line, spec, env, ctx);

                let zero_guard = extract_zero_guard(cond);
                let bound_guard = extract_bounds_guard(cond);
                let then_exits = then_body
                    .iter()
                    .any(|s| matches!(s, HirStmt::Return { .. } | HirStmt::Throw { .. }));
                let else_exits = else_body
                    .iter()
                    .any(|s| matches!(s, HirStmt::Return { .. } | HirStmt::Throw { .. }));

                let mut then_env = env.clone();
                if let Some((ref v, true)) = zero_guard {
                    then_env.nonzero_guarded.insert(v.clone());
                }
                if let Some((ref v, true)) = bound_guard {
                    then_env.bounds_guarded.insert(v.clone());
                }
                walk_stmts(gf, resolved, then_body, req_param, spec, &mut then_env, ctx);

                let mut else_env = env.clone();
                if let Some((ref v, false)) = zero_guard {
                    else_env.nonzero_guarded.insert(v.clone());
                }
                if let Some((ref v, false)) = bound_guard {
                    else_env.bounds_guarded.insert(v.clone());
                }
                walk_stmts(gf, resolved, else_body, req_param, spec, &mut else_env, ctx);

                if let Some((v, false)) = zero_guard {
                    let repaired_in_then = then_exits
                        || !then_env.untrusted_nums.contains_key(&v)
                        || then_env.nonzero_guarded.contains(&v);
                    if repaired_in_then {
                        env.nonzero_guarded.insert(v);
                    }
                } else if let Some((v, true)) = zero_guard {
                    let repaired_in_else = else_exits
                        || !else_env.untrusted_nums.contains_key(&v)
                        || else_env.nonzero_guarded.contains(&v);
                    if repaired_in_else {
                        env.nonzero_guarded.insert(v);
                    }
                }
                if let Some((v, false)) = bound_guard {
                    let repaired_in_then = then_exits
                        || !then_env.untrusted_nums.contains_key(&v)
                        || then_env.bounds_guarded.contains(&v);
                    if repaired_in_then {
                        env.bounds_guarded.insert(v);
                    }
                } else if let Some((v, true)) = bound_guard {
                    let repaired_in_else = else_exits
                        || !else_env.untrusted_nums.contains_key(&v)
                        || else_env.bounds_guarded.contains(&v);
                    if repaired_in_else {
                        env.bounds_guarded.insert(v);
                    }
                }
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                let catches_zero_div = catches.iter().any(|c| {
                    c.ty.as_deref().is_none_or(|t| {
                        t.is_empty()
                            || t.contains("ZeroDivisionError")
                            || t.contains("ArithmeticError")
                            || t.contains("Exception")
                    })
                });
                let mut try_env = env.clone();
                if catches_zero_div {
                    try_env.in_zero_div_try = true;
                }
                walk_stmts(gf, resolved, body, req_param, spec, &mut try_env, ctx);
                for c in catches {
                    let mut c_env = env.clone();
                    walk_stmts(gf, resolved, &c.body, req_param, spec, &mut c_env, ctx);
                }
                walk_stmts(gf, resolved, finally, req_param, spec, env, ctx);
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
                let mut inner = env.clone();
                walk_stmts(gf, resolved, body, req_param, spec, &mut inner, ctx);
            }
            _ => {}
        }
    }
}

fn bind_var(
    gf: &GraphFile,
    var: &str,
    expr: &HirExpr,
    line: u32,
    req_param: Option<&str>,
    env: &mut P3Env,
) {
    // Fixed literal sequence `seq = [1, 2, 3]` -> record exact length.
    if let HirExpr::List { elements, .. } = expr {
        env.capacities.insert(var.to_string(), elements.len());
    }
    // `malloc(N)` -> record exact byte capacity.
    if let Some(cap) = extract_malloc_cap(expr) {
        env.capacities.insert(var.to_string(), cap);
    }
    // Untrusted HTTP numeric parse: `d = int(request.GET["d"])` or `float(request.GET.get("d"))`
    if let Some(src) = extract_untrusted_numeric(expr, req_param, env) {
        env.untrusted_nums.insert(var.to_string(), src.clone());
        env.nonzero_guarded.remove(var);
        env.bounds_guarded.remove(var);
        env.steps.push(PathStep {
            file: gf.path.clone(),
            line,
            description: format!("Parse untrusted numeric `{var}` from {src}"),
            snippet: gf.line_text(line).trim().to_string(),
        });
    } else {
        env.untrusted_nums.remove(var);
    }
}

fn check_expr(
    gf: &GraphFile,
    resolved: &ResolvedEntry,
    expr: &HirExpr,
    line: u32,
    spec: LangSpec,
    env: &P3Env,
    ctx: &mut ProveCtx,
) {
    match expr {
        HirExpr::Index { base, index, .. } => {
            check_index_access(
                gf,
                resolved,
                IndexOp {
                    base,
                    index,
                    is_write: false,
                    line,
                },
                spec,
                env,
                ctx,
            );
            check_expr(gf, resolved, index, line, spec, env, ctx);
        }
        HirExpr::AssignExpr {
            target: HirTarget::Index { base, index },
            value,
            ..
        } => {
            check_expr(gf, resolved, value, line, spec, env, ctx);
            check_index_access(
                gf,
                resolved,
                IndexOp {
                    base,
                    index,
                    is_write: true,
                    line,
                },
                spec,
                env,
                ctx,
            );
        }
        HirExpr::Binary {
            op, left, right, ..
        } => {
            check_expr(gf, resolved, left, line, spec, env, ctx);
            check_expr(gf, resolved, right, line, spec, env, ctx);

            // 1. Division / Modulo by zero
            if matches!(op, BinOp::Div | BinOp::Mod)
                && spec.has_div_by_zero_trap
                && !env.in_zero_div_try
            {
                check_division(gf, resolved, right, line, spec, env, ctx);
            }

            // 2. Fixed-width signed integer overflow (ONLY when spec.has_signed_int_overflow!)
            if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) && spec.has_signed_int_overflow {
                check_signed_overflow(
                    gf,
                    resolved,
                    ArithOp {
                        op: *op,
                        left,
                        right,
                        line,
                    },
                    spec,
                    env,
                    ctx,
                );
            }
        }
        HirExpr::Call { callee, args, .. } => {
            for a in args {
                check_expr(gf, resolved, &a.value, line, spec, env, ctx);
            }
            // C `strcpy(buf, src)` where `buf` has fixed capacity `N` -> concrete write at `N`.
            if spec.has_manual_memory
                && callee_leaf(callee) == "strcpy"
                && args.len() >= 2
                && let HirExpr::Ident { name: dst, .. } = &args[0].value
                && let Some(&cap) = env.capacities.get(dst)
                && let HirExpr::Ident { name: src, .. } = &args[1].value
                && !env.bounds_guarded.contains(src)
            {
                let snippet = gf.line_text(line).trim().to_string();
                let mut steps = env.steps.clone();
                steps.push(PathStep {
                    file: gf.path.clone(),
                    line,
                    description: format!("Unbounded strcpy into `{dst}[{cap}]` from `{src}`"),
                    snippet: snippet.clone(),
                });
                let input = WitnessInput::ConcreteValue {
                    param: src.clone(),
                    value: format!(
                        "\"{}\" ({} bytes > cap {})",
                        "A".repeat(cap.min(32)),
                        cap + 1,
                        cap
                    ),
                };
                let check = ValueCheck::IndexAccess {
                    var: dst.clone(),
                    capacity: cap,
                    index: cap as i64,
                    is_write: true,
                };
                let w = verify_p3_value(spec, resolved.entry.clone(), steps, input, &check);
                ctx.record_result(&gf.path, line, snippet, w);
            }
        }
        HirExpr::Unary { operand, .. } => {
            check_expr(gf, resolved, operand, line, spec, env, ctx);
        }
        _ => {}
    }
}

struct IndexOp<'a> {
    base: &'a HirExpr,
    index: &'a HirExpr,
    is_write: bool,
    line: u32,
}

fn check_index_access(
    gf: &GraphFile,
    resolved: &ResolvedEntry,
    op: IndexOp<'_>,
    spec: LangSpec,
    env: &P3Env,
    ctx: &mut ProveCtx,
) {
    let HirExpr::Ident { name: var, .. } = op.base else {
        return;
    };
    let Some(&cap) = env.capacities.get(var) else {
        return;
    };

    let (concrete_idx, param_name) = if let Some(k) = eval_const_int(op.index) {
        (k, format!("{var}[{k}]"))
    } else if let HirExpr::Ident { name: idx_var, .. } = op.index
        && env.untrusted_nums.contains_key(idx_var)
        && !env.bounds_guarded.contains(idx_var)
    {
        (cap as i64, idx_var.clone())
    } else {
        return;
    };

    let snippet = gf.line_text(op.line).trim().to_string();
    let mut steps = env.steps.clone();
    steps.push(PathStep {
        file: gf.path.clone(),
        line: op.line,
        description: format!("Index `{var}[{concrete_idx}]` (capacity={cap})"),
        snippet: snippet.clone(),
    });
    let input = WitnessInput::ConcreteValue {
        param: param_name,
        value: concrete_idx.to_string(),
    };
    let check = ValueCheck::IndexAccess {
        var: var.clone(),
        capacity: cap,
        index: concrete_idx,
        is_write: op.is_write,
    };
    let w = verify_p3_value(spec, resolved.entry.clone(), steps, input, &check);
    ctx.record_result(&gf.path, op.line, snippet, w);
}

fn check_division(
    gf: &GraphFile,
    resolved: &ResolvedEntry,
    divisor_expr: &HirExpr,
    line: u32,
    spec: LangSpec,
    env: &P3Env,
    ctx: &mut ProveCtx,
) {
    let param = if eval_const_int(divisor_expr) == Some(0) {
        "literal_divisor".to_string()
    } else if let HirExpr::Ident { name, .. } = divisor_expr
        && env.untrusted_nums.contains_key(name)
        && !env.nonzero_guarded.contains(name)
    {
        env.untrusted_nums[name].clone()
    } else {
        return;
    };

    let snippet = gf.line_text(line).trim().to_string();
    let mut steps = env.steps.clone();
    steps.push(PathStep {
        file: gf.path.clone(),
        line,
        description: format!("Divide by unguarded `{param}`"),
        snippet: snippet.clone(),
    });
    let input = WitnessInput::ConcreteValue {
        param,
        value: "0".to_string(),
    };
    let check = ValueCheck::Division {
        dividend: 1,
        divisor: 0,
    };
    let w = verify_p3_value(spec, resolved.entry.clone(), steps, input, &check);
    ctx.record_result(&gf.path, line, snippet, w);
}

struct ArithOp<'a> {
    op: BinOp,
    left: &'a HirExpr,
    right: &'a HirExpr,
    line: u32,
}

fn check_signed_overflow(
    gf: &GraphFile,
    resolved: &ResolvedEntry,
    arith: ArithOp<'_>,
    spec: LangSpec,
    env: &P3Env,
    ctx: &mut ProveCtx,
) {
    let op = arith.op;
    let op_str = match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        _ => return,
    };

    let (param_var, lhs_val, rhs_val) = match (arith.left, arith.right) {
        (HirExpr::Ident { name, .. }, other)
            if env.untrusted_nums.contains_key(name) && !env.bounds_guarded.contains(name) =>
        {
            let r = eval_const_int(other).map(i128::from).unwrap_or(match op {
                BinOp::Mul => 2,
                _ => 1,
            });
            if r == 0 || (op == BinOp::Mul && (r == 1 || r == -1)) {
                return;
            }
            let l = if op == BinOp::Sub {
                i32::MIN as i128
            } else {
                i32::MAX as i128
            };
            (name.clone(), l, r)
        }
        (other, HirExpr::Ident { name, .. })
            if env.untrusted_nums.contains_key(name) && !env.bounds_guarded.contains(name) =>
        {
            let l = eval_const_int(other).map(i128::from).unwrap_or(match op {
                BinOp::Mul => 2,
                _ => 1,
            });
            if l == 0 || (op == BinOp::Mul && (l == 1 || l == -1)) {
                return;
            }
            (name.clone(), l, i32::MAX as i128)
        }
        _ => return,
    };

    let snippet = gf.line_text(arith.line).trim().to_string();
    let mut steps = env.steps.clone();
    steps.push(PathStep {
        file: gf.path.clone(),
        line: arith.line,
        description: format!("Unchecked signed 32-bit `{op_str}` on `{param_var}`"),
        snippet: snippet.clone(),
    });
    let input = WitnessInput::ConcreteValue {
        param: param_var,
        value: format!("{lhs_val} {op_str} {rhs_val}"),
    };
    let check = ValueCheck::SignedArith {
        op: op_str,
        bits: 32,
        lhs: lhs_val,
        rhs: rhs_val,
    };
    let w = verify_p3_value(spec, resolved.entry.clone(), steps, input, &check);
    ctx.record_result(&gf.path, arith.line, snippet, w);
}

fn eval_const_int(expr: &HirExpr) -> Option<i64> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Int(v),
            ..
        } => Some(*v),
        HirExpr::Unary {
            op: UnaryOp::Neg,
            operand,
            ..
        } => eval_const_int(operand).and_then(|v| v.checked_neg()),
        _ => None,
    }
}

fn extract_malloc_cap(expr: &HirExpr) -> Option<usize> {
    match expr {
        HirExpr::Cast { expr: inner, .. } => extract_malloc_cap(inner),
        HirExpr::Call { callee, args, .. } if callee_leaf(callee) == "malloc" => args
            .first()
            .and_then(|a| eval_const_int(&a.value))
            .and_then(|n| usize::try_from(n).ok()),
        _ => None,
    }
}

fn parse_c_array_cap(line_text: &str, var: &str) -> Option<usize> {
    let needle = format!("{var}[");
    let pos = line_text.find(&needle)?;
    let rest = &line_text[pos + needle.len()..];
    let end = rest.find(']')?;
    rest[..end].trim().parse::<usize>().ok()
}

fn extract_untrusted_numeric(
    expr: &HirExpr,
    req_param: Option<&str>,
    env: &P3Env,
) -> Option<String> {
    match expr {
        HirExpr::Ident { name, .. } => env.untrusted_nums.get(name).cloned(),
        HirExpr::Call { callee, args, .. } => {
            let leaf = callee_leaf(callee);
            if matches!(
                leaf,
                "int" | "float" | "atoi" | "atol" | "parseInt" | "Number"
            ) && let Some(first) = args.first()
            {
                if let Some(src) = extract_http_source(&first.value, req_param) {
                    return Some(src);
                }
                if let HirExpr::Call {
                    callee: inner_c,
                    args: inner_a,
                    ..
                } = &first.value
                    && callee_leaf(inner_c) == "get"
                    && let HirExpr::Field { base, .. } = inner_c.as_ref()
                    && let Some(src) = extract_http_source(base, req_param)
                {
                    let key = inner_a
                        .first()
                        .and_then(|a| match &a.value {
                            HirExpr::Lit {
                                value: HirLiteral::Str(s),
                                ..
                            } => Some(s.clone()),
                            _ => None,
                        })
                        .unwrap_or_else(|| "*".to_string());
                    return Some(format!("{src}[{key}]"));
                }
                if let HirExpr::Ident { name, .. } = &first.value
                    && env.untrusted_nums.contains_key(name)
                {
                    return env.untrusted_nums.get(name).cloned();
                }
            }
            None
        }
        _ => None,
    }
}

/// Extracts `(var, true_means_nonzero)` from `if d == 0:`, `if not d:`, `if d != 0:`, `if d > 0:`.
fn extract_zero_guard(cond: &HirExpr) -> Option<(String, bool)> {
    match cond {
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => {
            if let HirExpr::Ident { name, .. } = operand.as_ref() {
                return Some((name.clone(), false));
            }
            None
        }
        HirExpr::Ident { name, .. } => Some((name.clone(), true)),
        HirExpr::Binary {
            op, left, right, ..
        } => match (op, left.as_ref(), right.as_ref()) {
            (BinOp::Eq, HirExpr::Ident { name, .. }, r) if eval_const_int(r) == Some(0) => {
                Some((name.clone(), false))
            }
            (BinOp::Eq, l, HirExpr::Ident { name, .. }) if eval_const_int(l) == Some(0) => {
                Some((name.clone(), false))
            }
            (BinOp::Ne | BinOp::Gt, HirExpr::Ident { name, .. }, r)
                if eval_const_int(r) == Some(0) =>
            {
                Some((name.clone(), true))
            }
            (BinOp::Le, HirExpr::Ident { name, .. }, r) if eval_const_int(r) == Some(0) => {
                Some((name.clone(), false))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Extracts `(var, true_means_in_bounds)` from `if i >= N:`, `if i < N:`, `if i < 0 || i >= N:`.
fn extract_bounds_guard(cond: &HirExpr) -> Option<(String, bool)> {
    match cond {
        HirExpr::Binary {
            op: BinOp::Or,
            left,
            right,
            ..
        } => {
            // `if (idx < 0 || idx >= N) return;` -> out-of-bounds guard (`false`).
            let l = extract_bounds_guard(left);
            let r = extract_bounds_guard(right);
            if matches!(l, Some((_, false))) {
                return l;
            }
            if matches!(r, Some((_, false))) {
                return r;
            }
            l.or(r)
        }
        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } => {
            // `if (idx >= 0 && idx < N) { ... }` -> in-bounds guard (`true`).
            let l = extract_bounds_guard(left);
            let r = extract_bounds_guard(right);
            if matches!(l, Some((_, true))) {
                return l;
            }
            if matches!(r, Some((_, true))) {
                return r;
            }
            l.or(r)
        }
        HirExpr::Binary {
            op, left, right, ..
        } => {
            if let HirExpr::Ident { name, .. } = left.as_ref() {
                let rhs_int = eval_const_int(right);
                match op {
                    BinOp::Lt if rhs_int.is_some_and(|v| v <= 0) => {
                        // `idx < 0` is an underflow (out-of-bounds) check!
                        return Some((name.clone(), false));
                    }
                    BinOp::Ge if rhs_int == Some(0) => {
                        // `idx >= 0` alone is a lower-bound check (in-bounds direction).
                        return Some((name.clone(), true));
                    }
                    BinOp::Ge | BinOp::Gt => return Some((name.clone(), false)),
                    BinOp::Lt | BinOp::Le => return Some((name.clone(), true)),
                    _ => {}
                }
            }
            if let HirExpr::Ident { name, .. } = right.as_ref() {
                let lhs_int = eval_const_int(left);
                match op {
                    BinOp::Gt if lhs_int.is_some_and(|v| v <= 0) => {
                        return Some((name.clone(), false));
                    }
                    BinOp::Le | BinOp::Lt => return Some((name.clone(), false)),
                    BinOp::Ge | BinOp::Gt => return Some((name.clone(), true)),
                    _ => {}
                }
            }
            None
        }
        _ => None,
    }
}
