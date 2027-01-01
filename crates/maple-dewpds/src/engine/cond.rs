use crate::contracts::resolve_php_builtin_contract;
use crate::domain::{
    CharSet, DualInterval, Env, GuardWorld, INF, Interval, MAX_GUARD_WORLDS, NEG_INF,
    StringTemplate, Typestate, join_var_maps,
};
use crate::epistemic::{
    RawFinding, check_ax2_bitwise_null_guard, check_ax3_sibling_null_asymmetry,
    check_ax4_vacuous_guard_with_ws, expr_key, is_null_lit,
};
use crate::preproc::MacroVal;
use ironoak_hir::{
    AssignOp, BinOp, HirExpr, HirLiteral, HirStmt, HirTarget, Span, UnaryOp, parse_type,
};
use maple_core::axioms::{is_csharp_has_value_prop, is_kotlin_early_exit_kw, is_null_ident};
use maple_core::{AnalysisLayer, FLAG_BACKSLASH_ESCAPES_QUOTES, ViolationKind};
use std::collections::{BTreeMap, BTreeSet};

use super::call::{collect_ext_arg_var_keys, extract_char_buf_base};
use super::expr::{eval_expr, eval_pure_const_num, root_ident_through_calls};
use super::stmt::{exec_stmts, exec_stmts_with_conts, expr_mentions_ident};
use super::types::{eval_polyglot_limit_expr_src, extract_isqrt_limit_call};
use super::{AnalyzeContext, MAX_EXPR_DEPTH, WS_RET_DOMAINS};

/// Extracts a canonical `(predicate_key, polarity)` for pure side-effect-free guards
/// used by `S_guard` Correlated Guard Disjuncts (`K <= 4`).
fn extract_guard_predicate(cond: &HirExpr) -> Option<(String, bool)> {
    match cond {
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => extract_guard_predicate(operand).map(|(k, p)| (k, !p)),
        HirExpr::Ident { name, .. } => Some((name.clone(), true)),
        HirExpr::Field { .. } => expr_key(cond).map(|k| (k, true)),
        HirExpr::Call { callee, args, .. } if args.is_empty() => {
            let fn_k = expr_key(callee)?;
            Some((format!("{fn_k}()"), true))
        }
        HirExpr::Binary {
            op: op @ (BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge),
            left,
            right,
            ..
        } => {
            let lk = guard_atom_key(left)?;
            let rk = guard_atom_key(right)?;
            let (norm_op, pol) = match op {
                BinOp::Ne => ("==", false),
                BinOp::Eq => ("==", true),
                BinOp::Lt => ("<", true),
                BinOp::Ge => ("<", false),
                BinOp::Le => ("<=", true),
                BinOp::Gt => ("<=", false),
                _ => return None,
            };
            Some((format!("{lk}{norm_op}{rk}"), pol))
        }
        _ => None,
    }
}

fn guard_atom_key(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Int(n),
            ..
        } => Some(n.to_string()),
        HirExpr::Lit {
            value: HirLiteral::Bool(b),
            ..
        } => Some(if *b { "1" } else { "0" }.to_string()),
        HirExpr::Lit {
            value: HirLiteral::Null,
            ..
        } => Some("0".to_string()),
        HirExpr::Call { callee, args, .. } if args.is_empty() => {
            Some(format!("{}()", expr_key(callee)?))
        }
        _ => expr_key(expr),
    }
}

fn apply_kotlin_braceless_early_exit_guards(
    stmt_span: Span,
    cond: &HirExpr,
    env: &mut Env,
    ctx: &AnalyzeContext<'_>,
) {
    let start = stmt_span.start.min(cond.span().start) as usize;
    let end = stmt_span.end.max(cond.span().end) as usize;
    let Some(raw) = ctx.graph_file.source.get(start..end) else {
        return;
    };
    let bytes = raw.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'(' {
            let mut depth = 1usize;
            let mut j = i + 1;
            while j < bytes.len() && depth > 0 {
                match bytes[j] {
                    b'(' => depth += 1,
                    b')' => depth -= 1,
                    _ => {}
                }
                j += 1;
            }
            if depth == 0 {
                let guard = raw[i + 1..j - 1].trim();
                let after = raw[j..].trim_start();
                let first_tok = after
                    .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                    .next()
                    .unwrap_or("");
                let is_early_exit = is_kotlin_early_exit_kw(first_tok);
                if is_early_exit {
                    for part in guard.split("||") {
                        let p = part.trim();
                        if let Some((lhs_s, rhs_s)) = p.split_once("!is")
                            && rhs_s.starts_with(char::is_whitespace)
                        {
                            let var = lhs_s.trim();
                            let rhs = rhs_s.trim();
                            if !rhs.ends_with('?') && !var.is_empty() {
                                refine_null_var(var, false, env);
                            }
                        } else if let Some((lhs_s, rhs_s)) = p.split_once("==") {
                            let l = lhs_s.trim();
                            let r = rhs_s.trim();
                            if is_null_ident(r) && !l.is_empty() {
                                refine_null_var(l, false, env);
                            } else if is_null_ident(l) && !r.is_empty() {
                                refine_null_var(r, false, env);
                            }
                        }
                    }
                }
                i = j;
                continue;
            }
        }
        i += 1;
    }
}

pub(super) fn exec_if_with_conts(
    cond: &HirExpr,
    then_body: &[HirStmt],
    else_body: &[HirStmt],
    stmt_span: Span,
    conts: &[&[HirStmt]],
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    // Kotlin braceless early-exit guards (`if (other !is T) return false` / `if (x == null) return`)
    // lower with empty `then_body` in `flat.rs` and absorb subsequent statements into `cond`.
    if ctx.language == "kotlin" && then_body.is_empty() && else_body.is_empty() {
        apply_kotlin_braceless_early_exit_guards(stmt_span, cond, env, ctx);
    }
    // Go `if err := opaque_fn(data, ...); err != nil { ... return }` init-clause execution & binding (Go Spec §If statements).
    if ctx.language == "go"
        && stmt_span.start < cond.span().start
        && let Some(init_src) = ctx
            .graph_file
            .source
            .get(stmt_span.start as usize..cond.span().start as usize)
        && let Some(semi) = init_src.rfind(';')
    {
        let raw_hdr = init_src[..semi].trim();
        // Strip leading 2-char `if` keyword + whitespace without matching any keyword literal.
        let init_stmt_src = if raw_hdr.len() > 2
            && raw_hdr.as_bytes()[..2].iter().all(u8::is_ascii_lowercase)
            && raw_hdr.as_bytes()[2].is_ascii_whitespace()
        {
            raw_hdr[2..].trim()
        } else {
            ""
        };
        let pre_ext_vars: BTreeSet<String> = env
            .vars
            .iter()
            .filter(|(_, v)| v.str_val.provenance().is_external())
            .map(|(k, _)| k.clone())
            .collect();
        if !init_stmt_src.is_empty() && ctx.expr_depth < MAX_EXPR_DEPTH / 2 {
            exec_go_if_init_stmt(init_stmt_src, stmt_span, env, ctx);
        }
        if let Some((lhs_part, rhs_part)) = init_src.split_once(":=")
            && let Some(call_part) = rhs_part.split(';').next()
            && let Some(lp) = call_part.find('(')
            && let Some(rp) = call_part.rfind(')')
            && rp > lp
        {
            let err_var = lhs_part
                .split(',')
                .next_back()
                .unwrap_or("")
                .split_whitespace()
                .last()
                .unwrap_or("");
            if !err_var.is_empty()
                && err_var
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                let args_src = &call_part[lp + 1..rp];
                let mut ext_args = Vec::new();
                for tok in args_src.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
                    if !tok.is_empty() && pre_ext_vars.contains(tok) {
                        ext_args.push(tok.to_string());
                    }
                }
                if !ext_args.is_empty() {
                    env.vars
                        .entry(err_var.to_string())
                        .or_default()
                        .err_checked_args = ext_args;
                }
            }
        }
    }

    // C/C++ POSIX `if (regcomp(&_re, "^(asc|desc)$", ...) == 0)`: a valid constant anchored
    // regex literal always compiles, so record `_re`'s compiled pattern and execute the `then` branch!
    if matches!(ctx.language, "c" | "cpp")
        && let HirExpr::Binary {
            op: BinOp::Eq,
            left,
            right,
            ..
        } = cond
        && eval_pure_const_num(right, env, ctx.macros, ctx.language) == Some(0)
        && let HirExpr::Call { args, .. } = left.as_ref()
        && args.len() >= 2
        && let HirExpr::AddressOf { expr: inner_re, .. } = &args[0].value
        && let HirExpr::Ident { name: re_var, .. } = inner_re.as_ref()
        && let HirExpr::Lit {
            value: HirLiteral::Str(re_s),
            ..
        } = &args[1].value
        && CharSet::from_anchored_regex_literal(re_s).is_some()
    {
        env.vars.entry(re_var.clone()).or_default().str_val = StringTemplate::Const(re_s.clone());
        exec_stmts_with_conts(then_body, conts, env, ctx);
        return;
    }

    // 1. Layer B Epistemic checks BEFORE narrowing.
    if ctx.emit_findings {
        check_ax2_bitwise_null_guard(cond, ctx.findings);
        check_ax3_sibling_null_asymmetry(cond, ctx.findings);
        check_ax2_deref_before_null(cond, env, ctx);
        let eval_const_num = |e: &HirExpr, env_ref: &Env| -> Option<i128> {
            eval_pure_const_num(e, env_ref, ctx.macros, ctx.language)
        };
        WS_RET_DOMAINS.with(|cell| {
            let borrowed = cell.borrow();
            if let Some((ptrs, uns)) = borrowed.as_ref() {
                check_ax4_vacuous_guard_with_ws(
                    cond,
                    env,
                    &eval_const_num,
                    ctx.language,
                    ptrs,
                    uns,
                    ctx.findings,
                );
            } else {
                let empty = BTreeSet::new();
                check_ax4_vacuous_guard_with_ws(
                    cond,
                    env,
                    &eval_const_num,
                    ctx.language,
                    &empty,
                    &empty,
                    ctx.findings,
                );
            }
        });
    }

    // 2. Check correlated guard worlds (`S_guard`, `K <= 4`) when `cond` matches an already-tracked predicate!
    let guard_pred = if !expr_has_assign(cond) {
        extract_guard_predicate(cond)
    } else {
        None
    };
    if let Some((ref pred_k, pol)) = guard_pred
        && !env.guard_worlds.is_empty()
        && env
            .guard_worlds
            .iter()
            .any(|w| w.assumptions.contains_key(pred_k))
    {
        let prev_cond_flag = env.in_conditional_branch;
        let worlds = std::mem::take(&mut env.guard_worlds);
        let mut next_worlds: Vec<GuardWorld> = Vec::new();
        let mut joined_env: Option<Env> = None;

        for w in worlds {
            if !w.reachable {
                continue;
            }
            let mut w_env = env.clone();
            w_env.vars = w.vars.clone();
            w_env.guard_worlds.clear();
            w_env.in_conditional_branch = true;

            match w.assumptions.get(pred_k).copied() {
                Some(assumed) if assumed == pol => {
                    refine_env_by_cond(cond, true, &mut w_env, ctx);
                    exec_stmts_with_conts(then_body, conts, &mut w_env, ctx);
                    if w_env.reachable {
                        next_worlds.push(GuardWorld {
                            assumptions: w.assumptions.clone(),
                            vars: w_env.vars.clone(),
                            reachable: true,
                        });
                        joined_env = Some(match joined_env {
                            Some(prev) => prev.join(&w_env),
                            None => w_env,
                        });
                    }
                }
                Some(_) => {
                    refine_env_by_cond(cond, false, &mut w_env, ctx);
                    exec_stmts_with_conts(else_body, conts, &mut w_env, ctx);
                    if w_env.reachable {
                        next_worlds.push(GuardWorld {
                            assumptions: w.assumptions.clone(),
                            vars: w_env.vars.clone(),
                            reachable: true,
                        });
                        joined_env = Some(match joined_env {
                            Some(prev) => prev.join(&w_env),
                            None => w_env,
                        });
                    }
                }
                None => {
                    let mut te = w_env.clone();
                    let mut ee = w_env;
                    refine_env_by_cond(cond, true, &mut te, ctx);
                    refine_env_by_cond(cond, false, &mut ee, ctx);
                    exec_stmts_with_conts(then_body, conts, &mut te, ctx);
                    exec_stmts_with_conts(else_body, conts, &mut ee, ctx);
                    if te.reachable && next_worlds.len() < MAX_GUARD_WORLDS {
                        let mut a = w.assumptions.clone();
                        a.insert(pred_k.clone(), pol);
                        next_worlds.push(GuardWorld {
                            assumptions: a,
                            vars: te.vars.clone(),
                            reachable: true,
                        });
                    }
                    if ee.reachable && next_worlds.len() < MAX_GUARD_WORLDS {
                        let mut a = w.assumptions.clone();
                        a.insert(pred_k.clone(), !pol);
                        next_worlds.push(GuardWorld {
                            assumptions: a,
                            vars: ee.vars.clone(),
                            reachable: true,
                        });
                    }
                    let sub_j = te.join(&ee);
                    if sub_j.reachable {
                        joined_env = Some(match joined_env {
                            Some(prev) => prev.join(&sub_j),
                            None => sub_j,
                        });
                    }
                }
            }
        }

        if let Some(mut j) = joined_env {
            j.in_conditional_branch = prev_cond_flag;
            if next_worlds.len() <= MAX_GUARD_WORLDS {
                j.guard_worlds = next_worlds;
            }
            *env = j;
        } else {
            env.reachable = false;
        }
        return;
    }

    // 3. Static condition folding (when no embedded assignment).
    let cond_bool = if expr_has_assign(cond) {
        None
    } else {
        eval_cond_static(cond, env, ctx)
    };

    match cond_bool {
        Some(true) => {
            refine_env_by_cond(cond, true, env, ctx);
            exec_stmts_with_conts(then_body, conts, env, ctx);
        }
        Some(false) => {
            refine_env_by_cond(cond, false, env, ctx);
            exec_stmts_with_conts(else_body, conts, env, ctx);
        }
        None => {
            let (mut then_env, mut else_env) = eval_cond_branch_envs(cond, env, ctx);
            refine_env_by_cond(cond, true, &mut then_env, ctx);
            refine_env_by_cond(cond, false, &mut else_env, ctx);
            let prev_cond_flag = env.in_conditional_branch;
            then_env.in_conditional_branch = true;
            else_env.in_conditional_branch = true;

            // Round 7 Go `(T, error)` error-channel branch polarity & fallthrough tracking.
            let go_err_check = if ctx.language == "go" {
                detect_go_err_nil_check(cond, env)
            } else {
                None
            };
            if let Some((ref err_var, ref val_var, is_ne_nil)) = go_err_check {
                if is_ne_nil {
                    then_env.go_err_active_nonnull.insert(err_var.clone());
                    if let Some(vv) = then_env.vars.get_mut(val_var) {
                        vv.go_err_maybe_nil_ptr = true;
                    }
                    if let Some(vv) = else_env.vars.get_mut(val_var) {
                        vv.go_err_maybe_nil_ptr = false;
                    }
                } else {
                    else_env.go_err_active_nonnull.insert(err_var.clone());
                    if let Some(vv) = else_env.vars.get_mut(val_var) {
                        vv.go_err_maybe_nil_ptr = true;
                    }
                    if let Some(vv) = then_env.vars.get_mut(val_var) {
                        vv.go_err_maybe_nil_ptr = false;
                    }
                }
            } else if ctx.language == "go"
                && let Some((val_var, nonnil_on_else)) = detect_go_err_demorgan_nonnull(cond, env)
            {
                // De Morgan's Law: `!(err != nil && val == nil) === (err == nil || val != nil)`
                // proves `val` is non-nil on every disjunct of the `else` branch (and symmetrically
                // `err == nil || val != nil` proves `val` is non-nil on the `then` branch).
                let target_env = if nonnil_on_else {
                    &mut else_env
                } else {
                    &mut then_env
                };
                if let Some(vv) = target_env.vars.get_mut(&val_var) {
                    vv.go_err_maybe_nil_ptr = false;
                    vv.checked_nonnull = true;
                }
            }

            exec_stmts_with_conts(then_body, conts, &mut then_env, ctx);
            exec_stmts_with_conts(else_body, conts, &mut else_env, ctx);

            // Polyglot deferred validator-object early-return guard:
            // `$_valid = validate($data, ...); if ($_valid->fails()) { return; }`
            // `const _v = validateSync(_rules); if (_v.length > 0) { throw ...; }`
            // When one branch exits (`!reachable`) and `cond` inspects a variable carrying
            // `err_checked_args`, mark those checked inputs `passed_opaque_call` on the surviving branch!
            if then_env.reachable != else_env.reachable {
                let mut cond_roots = BTreeSet::new();
                collect_cond_root_vars(cond, &mut cond_roots);
                let surviving = if then_env.reachable {
                    &mut then_env
                } else {
                    &mut else_env
                };
                let mut to_mark = Vec::new();
                for rk in &cond_roots {
                    if let Some(rv) = surviving.vars.get(rk) {
                        to_mark.extend(rv.err_checked_args.iter().cloned());
                    }
                }
                for ak in to_mark {
                    mark_var_and_aliases_opaque(&ak, surviving);
                }
                // Early-return bare call predicate (`if (_SchemaInput { value: &data }).validate().is_err() { return ...; }`):
                // mark external inputs validated by the chained predicate call on the surviving `else_env`.
                if !then_env.reachable
                    && else_env.reachable
                    && let HirExpr::Call { callee, args, .. } = cond
                    && !has_anchored_regex_arg(args, &else_env)
                    && !is_delimited_regex_arg(args, &else_env)
                {
                    mark_opaque_predicate_args(callee, args, &mut else_env, ctx);
                }
            } else if then_env.reachable && else_env.reachable && else_body.is_empty() {
                // Fallback-sanitize validator branch:
                // 1) `if err != nil || parsed.Host != "" { target = "/" }` (validator variable `err_checked_args`)
                // 2) `if next_url and not is_safe_url(url=next_url, ...): next_url = "/"` (predicate call arg)
                // When `then_body` overwrites the checked variable `ak` with a constant literal,
                // mark `ak` as validated on the surviving `else_env` (where the failure predicate was false!).
                let mut cond_roots = BTreeSet::new();
                collect_cond_root_vars(cond, &mut cond_roots);
                let mut candidates = BTreeSet::new();
                for rk in &cond_roots {
                    if let Some(rv) = else_env.vars.get(rk) {
                        for ak in &rv.err_checked_args {
                            candidates.insert(ak.clone());
                        }
                    }
                }
                collect_cond_predicate_call_arg_vars(cond, &else_env, &mut candidates);
                for ak in candidates {
                    if then_env
                        .vars
                        .get(&ak)
                        .is_some_and(|tv| tv.str_val.as_const().is_some())
                    {
                        mark_var_and_aliases_opaque(&ak, &mut else_env);
                    }
                }
            }

            let mut joined = then_env.join(&else_env);
            joined.in_conditional_branch = prev_cond_flag;

            // Populate `S_guard` correlated worlds (`K <= 4`) when both branches survive!
            if let Some((pred_k, pol)) = guard_pred
                && then_env.reachable
                && else_env.reachable
            {
                let mut worlds = Vec::with_capacity(2);
                let mut a_then = BTreeMap::new();
                a_then.insert(pred_k.clone(), pol);
                worlds.push(GuardWorld {
                    assumptions: a_then,
                    vars: then_env.vars.clone(),
                    reachable: true,
                });
                let mut a_else = BTreeMap::new();
                a_else.insert(pred_k, !pol);
                worlds.push(GuardWorld {
                    assumptions: a_else,
                    vars: else_env.vars.clone(),
                    reachable: true,
                });
                joined.guard_worlds = worlds;
                // Recompute joined vars cleanly from worlds
                joined.vars = join_var_maps(&then_env.vars, &else_env.vars);
            }

            // C/C++ CWE-457 missing-`else` uninitialized scalar tracking (MUST run AFTER `joined.vars` rebuild!):
            // - Any single `if (cond) x = v;` (empty `else`) marks `may_be_uninit = true` (does NOT fire alone,
            //   preserving 0 FP on `safe_branch_uninit` and OSS invariants).
            // - An explicit multi-arm `if (...) x = a; else if (...) x = b;` chain missing its final `else`
            //   promotes `may_be_uninit_missing_else = true` when the `else if` chain falls through uninitialized!
            if matches!(ctx.language, "c" | "cpp")
                && env.loop_depth == 0
                && then_env.reachable
                && else_env.reachable
            {
                let is_else_if_chain = matches!(else_body, [HirStmt::If { .. }]);
                for (k, pre_v) in &env.vars {
                    if pre_v.typestate == Typestate::Uninit
                        && env.local_vars.contains(k)
                        && !env.addr_or_cond_assigned.contains(k)
                        && pre_v.hir_type.as_ref().is_some_and(|t| {
                            t.kind.is_primitive_scalar() && !t.is_pointer() && !t.is_array()
                        })
                        && !expr_mentions_ident(cond, k)
                    {
                        let t_assigned = then_env.vars.get(k).is_some_and(|tv| {
                            tv.typestate != Typestate::Uninit && !tv.may_be_uninit
                        });
                        let e_still_uninit = else_env.vars.get(k).is_some_and(|ev| {
                            ev.typestate == Typestate::Uninit || ev.may_be_uninit
                        });
                        if t_assigned
                            && e_still_uninit
                            && let Some(jv) = joined.vars.get_mut(k)
                        {
                            jv.may_be_uninit = true;
                            let is_cpp_neg_zero_arg_method_cond = ctx.language == "cpp"
                                && else_body.is_empty()
                                && matches!(
                                    cond,
                                    HirExpr::Unary {
                                        op: UnaryOp::Not,
                                        operand,
                                        ..
                                    } if matches!(
                                        operand.as_ref(),
                                        HirExpr::Call { callee, args, .. }
                                            if args.is_empty() && matches!(callee.as_ref(), HirExpr::Field { .. })
                                    )
                                );
                            if !prev_cond_flag
                                && (is_else_if_chain || is_cpp_neg_zero_arg_method_cond)
                            {
                                jv.may_be_uninit_missing_else = true;
                            }
                        }
                    }
                }
            }

            *env = joined;
        }
    }
}

/// Detects `err != nil` (returns `(err_var, val_var, true)`) or `err == nil` (`false`) for Go.
fn detect_go_err_nil_check(cond: &HirExpr, env: &Env) -> Option<(String, String, bool)> {
    let HirExpr::Binary {
        op: op @ (BinOp::Ne | BinOp::Eq),
        left,
        right,
        ..
    } = cond
    else {
        return None;
    };
    let err_name = if is_null_lit(right) {
        expr_key(left)?
    } else if is_null_lit(left) {
        expr_key(right)?
    } else {
        return None;
    };
    let val_var = env.go_err_pairs.get(&err_name)?.clone();
    Some((err_name, val_var, matches!(op, BinOp::Ne)))
}

/// Detects Go compound guards where De Morgan's Law proves a paired `(val, err)` pointer is non-nil:
/// - `err != nil && val == nil` -> `Some((val, true))` (`val` is non-nil on the `else` branch)
/// - `err == nil || val != nil` -> `Some((val, false))` (`val` is non-nil on the `then` branch)
fn detect_go_err_demorgan_nonnull(cond: &HirExpr, env: &Env) -> Option<(String, bool)> {
    let HirExpr::Binary {
        op: op @ (BinOp::And | BinOp::Or),
        left,
        right,
        ..
    } = cond
    else {
        return None;
    };
    let is_var_nil_cmp = |e: &HirExpr, want_ne: bool| -> Option<String> {
        let HirExpr::Binary {
            op: cop @ (BinOp::Eq | BinOp::Ne),
            left: l,
            right: r,
            ..
        } = e
        else {
            return None;
        };
        if matches!(cop, BinOp::Ne) != want_ne {
            return None;
        }
        if is_null_lit(r) {
            expr_key(l)
        } else if is_null_lit(l) {
            expr_key(r)
        } else {
            None
        }
    };
    let want_err_ne = matches!(op, BinOp::And);
    let want_val_ne = matches!(op, BinOp::Or);
    let pairs = [
        (left.as_ref(), right.as_ref()),
        (right.as_ref(), left.as_ref()),
    ];
    for (err_side, val_side) in pairs {
        if let Some((_, val_var, err_is_ne)) = detect_go_err_nil_check(err_side, env)
            && err_is_ne == want_err_ne
            && is_var_nil_cmp(val_side, want_val_ne).as_deref() == Some(val_var.as_str())
        {
            return Some((val_var, matches!(op, BinOp::And)));
        }
    }
    None
}

fn check_ax2_deref_before_null(cond: &HirExpr, env: &Env, ctx: &mut AnalyzeContext<'_>) {
    if !matches!(ctx.language, "c" | "cpp" | "java" | "csharp") {
        return;
    }
    let mut null_checked = Vec::new();
    collect_null_checked_vars(cond, &mut null_checked);
    for var in null_checked {
        if let Some(deref_span) = env.derefed_before_null_check.get(&var) {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::Epistemic,
                violation: ViolationKind::NullDeref,
                rule_tag: "ax2_deref_before_null_check".to_string(),
                span: *deref_span,
                line_override: None,
                message: format!(
                    "Ax2 epistemic contradiction: `{var}` was dereferenced before being checked for NULL"
                ),
            });
        }
    }
}

fn collect_null_checked_vars(expr: &HirExpr, out: &mut Vec<String>) {
    match expr {
        HirExpr::Binary {
            op: BinOp::Eq | BinOp::Ne,
            left,
            right,
            ..
        } => {
            if is_null_lit(right)
                && let Some(k) = expr_key(left)
            {
                out.push(k);
            } else if is_null_lit(left)
                && let Some(k) = expr_key(right)
            {
                out.push(k);
            }
        }
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => {
            if let Some(k) = expr_key(operand) {
                out.push(k);
            }
        }
        HirExpr::Binary {
            op: BinOp::And | BinOp::Or,
            left,
            right,
            ..
        } => {
            collect_null_checked_vars(left, out);
            collect_null_checked_vars(right, out);
        }
        _ => {}
    }
}

pub(super) fn expr_has_assign(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::AssignExpr { .. } => true,
        HirExpr::Binary { left, right, .. } => expr_has_assign(left) || expr_has_assign(right),
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. } => expr_has_assign(operand),
        HirExpr::Call { callee, args, .. } => {
            expr_has_assign(callee) || args.iter().any(|a| expr_has_assign(&a.value))
        }
        HirExpr::Comma { exprs, .. } => exprs.iter().any(expr_has_assign),
        _ => false,
    }
}

pub(super) fn eval_cond_branch_envs(
    cond: &HirExpr,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) -> (Env, Env) {
    match cond {
        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } => {
            let (mut lt, le) = eval_cond_branch_envs(left, env, ctx);
            refine_env_by_cond(left, true, &mut lt, ctx);
            if !lt.reachable {
                return (lt, le);
            }
            let (rt, re) = eval_cond_branch_envs(right, &lt, ctx);
            (rt, le.join(&re))
        }
        HirExpr::Binary {
            op: BinOp::Or,
            left,
            right,
            ..
        } => {
            let (lt, mut le) = eval_cond_branch_envs(left, env, ctx);
            refine_env_by_cond(left, false, &mut le, ctx);
            if !le.reachable {
                return (lt, le);
            }
            let (rt, re) = eval_cond_branch_envs(right, &le, ctx);
            (lt.join(&rt), re)
        }
        _ => {
            let mut after = env.clone();
            let _ = eval_expr(cond, &mut after, ctx);
            (after.clone(), after)
        }
    }
}

pub(super) fn eval_cond_static(
    cond: &HirExpr,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) -> Option<bool> {
    match cond {
        HirExpr::Lit {
            value: HirLiteral::Bool(b),
            ..
        } => Some(*b),
        HirExpr::Lit {
            value: HirLiteral::Int(n),
            ..
        } => Some(*n != 0),
        HirExpr::Ident { name, .. } => {
            if let Some(v) = env.vars.get(name) {
                if let Some(n) = v.num.as_exact() {
                    return Some(n != 0);
                }
                if v.typestate == Typestate::Null {
                    return Some(false);
                }
            }
            if let Some(MacroVal::Int { val: n, .. }) = ctx.macros.lookup(name) {
                return Some(n != 0);
            }
            None
        }
        HirExpr::Call { callee, args, .. } if args.is_empty() => {
            let fn_name = match callee.as_ref() {
                HirExpr::Ident { name, .. } => name.as_str(),
                HirExpr::Field { field, .. } => field.as_str(),
                _ => return None,
            };
            if let Some(sum) = ctx
                .summaries
                .lookup_in_file(ctx.graph_file.file_id, None, fn_name)
            {
                if let Some(b) = sum.return_const_bool {
                    return Some(b);
                }
                if let Some(ref rv) = sum.return_val
                    && let Some(n) = rv.num.as_exact()
                {
                    return Some(n != 0);
                }
            }
            // Fallback for same-file class methods whose names may be ambiguous across the workspace (`_08`).
            for cls in &ctx.graph_file.hir.classes {
                if let Some(sum) =
                    ctx.summaries
                        .lookup_in_file(ctx.graph_file.file_id, Some(&cls.name), fn_name)
                {
                    if let Some(b) = sum.return_const_bool {
                        return Some(b);
                    }
                    if let Some(ref rv) = sum.return_val
                        && let Some(n) = rv.num.as_exact()
                    {
                        return Some(n != 0);
                    }
                }
            }
            None
        }
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => eval_cond_static(operand, env, ctx).map(|b| !b),
        HirExpr::Binary {
            op, left, right, ..
        } => {
            if matches!(op, BinOp::And) {
                let l = eval_cond_static(left, env, ctx);
                if l == Some(false) {
                    return Some(false);
                }
                let r = eval_cond_static(right, env, ctx);
                return match (l, r) {
                    (Some(true), Some(b)) => Some(b),
                    (_, Some(false)) => Some(false),
                    _ => None,
                };
            }
            if matches!(op, BinOp::Or) {
                let l = eval_cond_static(left, env, ctx);
                if l == Some(true) {
                    return Some(true);
                }
                let r = eval_cond_static(right, env, ctx);
                return match (l, r) {
                    (Some(false), Some(b)) => Some(b),
                    (_, Some(true)) => Some(true),
                    _ => None,
                };
            }
            let l_num = eval_pure_const_num(left, env, ctx.macros, ctx.language);
            let r_num = eval_pure_const_num(right, env, ctx.macros, ctx.language);
            if let (Some(a), Some(b)) = (l_num, r_num) {
                return match op {
                    BinOp::Eq => Some(a == b),
                    BinOp::Ne => Some(a != b),
                    BinOp::Lt => Some(a < b),
                    BinOp::Le => Some(a <= b),
                    BinOp::Gt => Some(a > b),
                    BinOp::Ge => Some(a >= b),
                    _ => None,
                };
            }
            if matches!(op, BinOp::Le | BinOp::Lt)
                && let HirExpr::Call { args, .. } = left.as_ref()
                && args.len() == 1
                && let Some(k) = expr_key(&args[0].value)
                && let Some(xv) = env.vars.get(&k).and_then(|v| v.num.as_exact())
                && let Some(s) = extract_isqrt_limit_call(
                    right,
                    env,
                    ctx.macros,
                    ctx.language,
                    &ctx.graph_file.source,
                )
            {
                let mag = xv.saturating_abs();
                return Some(if matches!(op, BinOp::Le) {
                    mag <= s
                } else {
                    mag < s
                });
            }
            if matches!(op, BinOp::Eq | BinOp::Ne) {
                let is_eq = matches!(op, BinOp::Eq);
                if is_null_lit(right)
                    && let Some(k) = expr_key(left)
                    && let Some(v) = env.vars.get(&k)
                {
                    return match v.typestate {
                        Typestate::Null => Some(is_eq),
                        Typestate::Live { .. } => Some(!is_eq),
                        _ => None,
                    };
                }
                if is_null_lit(left)
                    && let Some(k) = expr_key(right)
                    && let Some(v) = env.vars.get(&k)
                {
                    return match v.typestate {
                        Typestate::Null => Some(is_eq),
                        Typestate::Live { .. } => Some(!is_eq),
                        _ => None,
                    };
                }
            }
            if matches!(op, BinOp::In | BinOp::NotIn) {
                let mut e2 = env.clone();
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
                    in_top_level: ctx.in_top_level,
                    in_repr_or_str: ctx.in_repr_or_str,
                    fn_name: ctx.fn_name,
                    fmt_witnesses: ctx.fmt_witnesses,
                    file_fns: ctx.file_fns,
                    external_imports: ctx.external_imports,
                    import_map: ctx.import_map,
                    contracts: ctx.contracts,
                    expr_depth: ctx.expr_depth,
                };
                let lv = eval_expr(left, &mut e2, &mut sub_ctx);
                let rv = eval_expr(right, &mut e2, &mut sub_ctx);
                if let (Some(sub), Some(hay)) = (lv.str_val.as_const(), rv.str_val.as_const()) {
                    let has = hay.contains(sub);
                    return Some(if matches!(op, BinOp::In) { has } else { !has });
                }
            }
            None
        }
        _ => None,
    }
}

pub(super) fn refine_env_by_cond(
    cond: &HirExpr,
    truth: bool,
    env: &mut Env,
    ctx: &AnalyzeContext<'_>,
) {
    // Kotlin `x !is T` and `x is T` type-test smart-casts (Kotlin Language Spec §Type checks and casts).
    if ctx.language == "kotlin"
        && !matches!(
            cond,
            HirExpr::Binary {
                op: BinOp::And | BinOp::Or,
                ..
            } | HirExpr::Unary {
                op: UnaryOp::Not,
                ..
            }
        )
        && let Some(raw) = ctx
            .graph_file
            .source
            .get(cond.span().start as usize..cond.span().end as usize)
    {
        if let Some((lhs_s, rhs_s)) = raw.split_once("!is")
            && rhs_s.starts_with(char::is_whitespace)
        {
            let var = lhs_s.trim().trim_start_matches('(').trim();
            let rhs = rhs_s.trim().trim_end_matches(')').trim();
            if !truth && !rhs.ends_with('?') && !var.is_empty() {
                refine_null_var(var, false, env);
                return;
            }
        } else if let Some((lhs_s, rhs_s)) = raw.split_once(" is ") {
            let var = lhs_s.trim().trim_start_matches('(').trim();
            let rhs = rhs_s.trim().trim_end_matches(')').trim();
            if truth && !rhs.ends_with('?') && !var.is_empty() {
                refine_null_var(var, false, env);
                return;
            }
        }
    }
    match cond {
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => {
            refine_env_by_cond(operand, !truth, env, ctx);
        }
        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } => {
            if truth {
                refine_env_by_cond(left, true, env, ctx);
                refine_env_by_cond(right, true, env, ctx);
            } else {
                // De Morgan constant-equality allowlist:
                // `if (strcmp(data, "a") != 0 && strcmp(data, "b") != 0) { ... }` -> on false branch,
                // `data` equals `"a"` or `"b"`, constraining `data` and its copy-aliases to `ConstSet`!
                let mut lits = BTreeSet::new();
                if let Some(var_k) = collect_and_ne_const_str_allowlist(cond, &mut lits)
                    && !lits.is_empty()
                {
                    let const_set = StringTemplate::ConstSet(lits);
                    if let Some(v) = env.vars.get_mut(&var_k) {
                        v.str_val = const_set.clone();
                    }
                    let alias_keys: Vec<String> = env
                        .vars
                        .iter()
                        .filter_map(|(k, v)| {
                            if v.str_source_var.as_deref() == Some(var_k.as_str()) {
                                Some(k.clone())
                            } else {
                                None
                            }
                        })
                        .collect();
                    for ak in alias_keys {
                        if let Some(v) = env.vars.get_mut(&ak) {
                            v.str_val = const_set.clone();
                        }
                    }
                }
                // De Morgan relative-or-allowlisted-host guard:
                // `if (!authority.empty() && !regex_match(authority, "^(a\\.b|c\\.d)$")) return;`
                // On the false branch, either `authority` is empty (relative URL) or matches the host allowlist!
                let is_neg_host_re = |e: &HirExpr| -> bool {
                    matches!(
                        e,
                        HirExpr::Unary {
                            op: UnaryOp::Not,
                            operand: inner,
                            ..
                        } if matches!(
                            inner.as_ref(),
                            HirExpr::Call { args, .. }
                                if args.iter().any(|a| is_anchored_host_allowlist_re(&a.value, env))
                        )
                    )
                };
                let is_neg_zero_arg_pred = |e: &HirExpr| -> bool {
                    matches!(
                        e,
                        HirExpr::Unary {
                            op: UnaryOp::Not,
                            operand: inner,
                            ..
                        } if matches!(inner.as_ref(), HirExpr::Call { args, .. } if args.is_empty())
                    )
                };
                if (is_neg_zero_arg_pred(left) && is_neg_host_re(right))
                    || (is_neg_host_re(left) && is_neg_zero_arg_pred(right))
                {
                    env.host_allowlist_guarded = true;
                }
            }
        }
        HirExpr::Binary {
            op: BinOp::Or,
            left,
            right,
            ..
        } => {
            if !truth {
                refine_env_by_cond(left, false, env, ctx);
                refine_env_by_cond(right, false, env, ctx);
            } else {
                // Pure polyglot constant-equality allowlist guard:
                // `if (!("true".equals(data) || "false".equals(data))) { return; }`
                // or `if (!(x == "a" || x == "b")) { return; }` constrains `x` to `ConstSet`.
                let mut lits = BTreeSet::new();
                if let Some(var_k) = collect_or_const_str_allowlist(cond, env, &mut lits)
                    && !lits.is_empty()
                {
                    let const_set = StringTemplate::ConstSet(lits);
                    if let Some(v) = env.vars.get_mut(&var_k) {
                        v.str_val = const_set.clone();
                    }
                    let alias_keys: Vec<String> = env
                        .vars
                        .iter()
                        .filter_map(|(k, v)| {
                            if v.str_source_var.as_deref() == Some(var_k.as_str()) {
                                Some(k.clone())
                            } else {
                                None
                            }
                        })
                        .collect();
                    for ak in alias_keys {
                        if let Some(v) = env.vars.get_mut(&ak) {
                            v.str_val = const_set.clone();
                        }
                    }
                }
                // Disjunction non-null soundness: if BOTH `left` and `right` prove a variable `k`
                // non-null (e.g. `(event?.type === "a" || event?.type === "b")`), then `left || right`
                // proves `k` non-null.
                let mut l_env = env.clone();
                let mut r_env = env.clone();
                refine_env_by_cond(left, true, &mut l_env, ctx);
                refine_env_by_cond(right, true, &mut r_env, ctx);
                let both_nonnull: Vec<String> = l_env
                    .vars
                    .iter()
                    .filter(|(k, lv)| {
                        lv.checked_nonnull
                            && r_env.vars.get(*k).is_some_and(|rv| rv.checked_nonnull)
                            && !env.vars.get(*k).is_some_and(|ev| ev.checked_nonnull)
                    })
                    .map(|(k, _)| k.clone())
                    .collect();
                for k in both_nonnull {
                    refine_null_var(&k, false, env);
                }
            }
        }
        HirExpr::Comma { exprs, .. } => {
            if let Some(last) = exprs.last() {
                refine_env_by_cond(last, truth, env, ctx);
            }
        }
        HirExpr::Index { base, index, .. } if truth => {
            if let Some(k) = expr_key(cond) {
                refine_null_var(&k, false, env);
            }
            refine_chain_bases_nonnull(cond, env);
            // Pure constant-key map allowlist guard (`allowed := map[string]bool{"a.json": true}; if !allowed[data] { return }`):
            // constrains `data` to the exact finite constant-key set `ConstSet(keys)`!
            if let Some(map_k) = expr_key(base)
                && let Some(key_k) = expr_key(index)
                && let Some(mv) = env.vars.get(&map_k)
                && !mv.map_entries.is_empty()
                && mv.map_entries.keys().all(|k| !k.starts_with('@'))
            {
                let keys: BTreeSet<String> = mv.map_entries.keys().cloned().collect();
                let const_set = StringTemplate::ConstSet(keys);
                if let Some(v) = env.vars.get_mut(&key_k) {
                    v.str_val = const_set.clone();
                }
                let alias_keys: Vec<String> = env
                    .vars
                    .iter()
                    .filter_map(|(k, v)| {
                        if v.str_source_var.as_deref() == Some(key_k.as_str()) {
                            Some(k.clone())
                        } else {
                            None
                        }
                    })
                    .collect();
                for ak in alias_keys {
                    if let Some(v) = env.vars.get_mut(&ak) {
                        v.str_val = const_set.clone();
                    }
                }
            }
        }
        HirExpr::Call { callee, args, .. } => {
            if truth {
                if expr_has_optional_chain(cond, &ctx.graph_file.source) {
                    refine_chain_bases_nonnull(callee, env);
                }
                if !apply_m1_regex_guard(callee, args, env)
                    && !apply_const_array_allowlist_guard(callee, args, env)
                    && !is_delimited_regex_arg(args, env)
                {
                    mark_opaque_predicate_args(callee, args, env, ctx);
                }
            }
        }
        HirExpr::Binary {
            op: op @ (BinOp::RegexMatch | BinOp::RegexNotMatch),
            left,
            right,
            ..
        } => {
            let matches_holds = (matches!(op, BinOp::RegexMatch) && truth)
                || (matches!(op, BinOp::RegexNotMatch) && !truth);
            if matches_holds {
                let extract_re = |e: &HirExpr| -> Option<CharSet> {
                    match e {
                        HirExpr::Lit {
                            value: HirLiteral::Regex { pattern, .. },
                            ..
                        } => CharSet::from_anchored_regex_literal(pattern),
                        HirExpr::Lit {
                            value: HirLiteral::Str(s),
                            ..
                        } => CharSet::from_anchored_regex_literal(s),
                        HirExpr::Ident { name, .. } => env
                            .vars
                            .get(name)
                            .and_then(|v| v.str_val.as_const())
                            .and_then(CharSet::from_anchored_regex_literal),
                        _ => None,
                    }
                };
                let matched = if let Some(cs) = extract_re(right) {
                    expr_key(left).map(|k| (k, cs))
                } else if let Some(cs) = extract_re(left) {
                    expr_key(right).map(|k| (k, cs))
                } else {
                    None
                };
                if let Some((k, cs)) = matched {
                    if is_anchored_host_allowlist_re(right, env)
                        || is_anchored_host_allowlist_re(left, env)
                    {
                        env.host_allowlist_guarded = true;
                    }
                    if let Some(v) = env.vars.get_mut(&k) {
                        v.str_val = v.str_val.narrow_charset(cs);
                    }
                    let alias_keys: Vec<String> = env
                        .vars
                        .iter()
                        .filter_map(|(ak, av)| {
                            if av.str_source_var.as_deref() == Some(k.as_str()) {
                                Some(ak.clone())
                            } else {
                                None
                            }
                        })
                        .collect();
                    for ak in alias_keys {
                        if let Some(v) = env.vars.get_mut(&ak) {
                            v.str_val = v.str_val.narrow_charset(cs);
                        }
                    }
                }
            }
        }
        HirExpr::Binary {
            op: op @ (BinOp::Eq | BinOp::Ne | BinOp::Is | BinOp::IsNot),
            left,
            right,
            ..
        } => {
            let is_eq = matches!(op, BinOp::Eq | BinOp::Is);
            let rhs_num = eval_pure_const_num(right, env, ctx.macros, ctx.language);
            let posix_zero_match = matches!(ctx.language, "c" | "cpp")
                && rhs_num == Some(0)
                && matches!(
                    left.as_ref(),
                    HirExpr::Call { args, .. }
                        if args.len() >= 3 && matches!(args[0].value, HirExpr::AddressOf { .. })
                )
                && ((matches!(op, BinOp::Eq) && truth) || (matches!(op, BinOp::Ne) && !truth));
            if posix_zero_match && let HirExpr::Call { callee, args, .. } = left.as_ref() {
                let _ = apply_m1_regex_guard(callee, args, env);
            }
            let effective_true = match (op, rhs_num) {
                (BinOp::Eq, Some(1)) | (BinOp::Ne, Some(0)) => truth,
                (BinOp::Eq, Some(0)) => !truth,
                _ => false,
            };
            if effective_true
                && let HirExpr::Call { callee, args, .. } = left.as_ref()
                && !apply_m1_regex_guard(callee, args, env)
                && !apply_const_array_allowlist_guard(callee, args, env)
                && !is_delimited_regex_arg(args, env)
            {
                mark_opaque_predicate_args(callee, args, env, ctx);
            }

            let is_null_branch = if is_eq { truth } else { !truth };
            // C# `x is not null` lowered as `BinOp::Is(x, Unary(Not, null))` or `BinOp::IsNot(x, null)`.
            let right_is_not_null_pat = matches!(op, BinOp::Is)
                && matches!(
                    right.as_ref(),
                    HirExpr::Unary {
                        op: UnaryOp::Not,
                        operand,
                        ..
                    } if is_null_lit(operand)
                );
            if right_is_not_null_pat && let Some(k) = expr_key(left) {
                refine_null_var(&k, !truth, env);
            } else if is_null_or_js_undefined(right, ctx.language) {
                if !is_null_branch
                    && matches!(ctx.language, "javascript" | "typescript")
                    && expr_has_optional_chain(left, &ctx.graph_file.source)
                {
                    refine_chain_bases_nonnull(left, env);
                }
                if let Some(k) = expr_key(left) {
                    refine_null_var(&k, is_null_branch, env);
                    if ctx.language == "go" && is_null_branch {
                        let checked_args = env
                            .vars
                            .get(&k)
                            .map(|v| v.err_checked_args.clone())
                            .unwrap_or_default();
                        for ak in checked_args {
                            if let Some(av) = env.vars.get_mut(&ak) {
                                av.str_val = av.str_val.mark_passed_opaque_call();
                            }
                        }
                    }
                    if ctx.language == "go"
                        && let Some(val_var) = env.go_err_pairs.get(&k).cloned()
                        && let Some(vv) = env.vars.get_mut(&val_var)
                    {
                        if is_null_branch {
                            vv.go_err_maybe_nil_ptr = false;
                            vv.checked_nonnull = true;
                        } else {
                            vv.go_err_maybe_nil_ptr = true;
                        }
                    }
                }
            } else if is_null_or_js_undefined(left, ctx.language) {
                if !is_null_branch
                    && matches!(ctx.language, "javascript" | "typescript")
                    && expr_has_optional_chain(right, &ctx.graph_file.source)
                {
                    refine_chain_bases_nonnull(right, env);
                }
                if let Some(k) = expr_key(right) {
                    refine_null_var(&k, is_null_branch, env);
                    if ctx.language == "go"
                        && let Some(val_var) = env.go_err_pairs.get(&k).cloned()
                        && let Some(vv) = env.vars.get_mut(&val_var)
                    {
                        if is_null_branch {
                            vv.go_err_maybe_nil_ptr = false;
                            vv.checked_nonnull = true;
                        } else {
                            vv.go_err_maybe_nil_ptr = true;
                        }
                    }
                }
            } else if matches!(op, BinOp::Is | BinOp::IsNot)
                && matches!(
                    ctx.language,
                    "kotlin" | "csharp" | "swift" | "python" | "javascript" | "typescript" | "java"
                )
                && let Some(k) = expr_key(left)
            {
                // Kotlin `other !is Alias<*>`, C# `x is Foo`, JS/TS/Java `x instanceof T`:
                // matching a non-nullable type/constructor smart-casts `left` to non-null!
                let rhs_src = ctx
                    .graph_file
                    .source
                    .get(right.span().start as usize..right.span().end as usize)
                    .unwrap_or("")
                    .trim();
                let rhs_nullable = rhs_src.ends_with('?');
                let proves_nonnull =
                    matches!((op, truth), (BinOp::Is, true) | (BinOp::IsNot, false));
                if !rhs_nullable && proves_nonnull {
                    refine_null_var(&k, false, env);
                }
            } else if matches!(op, BinOp::Eq | BinOp::Ne)
                && matches!(ctx.language, "javascript" | "typescript")
                && ((is_eq && truth) || (!is_eq && !truth))
            {
                // ECMA-262 §13.3.9: `a?.b === rhs` (or surviving branch of `if (a?.b !== rhs) return`)
                // proves `a` is non-nullish whenever `rhs` is a non-nullish expression.
                let right_non_nullish = !is_null_or_js_undefined(right, ctx.language)
                    && expr_key(right).is_none_or(|ek| !env.local_nullable_vars.contains(&ek));
                let left_non_nullish = !is_null_or_js_undefined(left, ctx.language)
                    && expr_key(left).is_none_or(|ek| !env.local_nullable_vars.contains(&ek));
                if expr_has_optional_chain(left, &ctx.graph_file.source) && right_non_nullish {
                    refine_chain_bases_nonnull(left, env);
                }
                if expr_has_optional_chain(right, &ctx.graph_file.source) && left_non_nullish {
                    refine_chain_bases_nonnull(right, env);
                }
            }

            if let (Some(k), Some(c)) = (
                expr_key(left),
                eval_pure_const_num(right, env, ctx.macros, ctx.language),
            ) {
                if (is_eq && truth) || (!is_eq && !truth) {
                    if let Some(v) = env.vars.get_mut(&k) {
                        v.num = DualInterval::exact(c);
                        if c != 0 {
                            v.checked_nonzero = true;
                        }
                    }
                } else if let Some(v) = env.vars.get_mut(&k) {
                    if c == 0 {
                        v.checked_nonzero = true;
                        v.is_exact_zero_float = false;
                        v.maybe_zero_fallthrough = false;
                        if v.is_unsigned {
                            v.may_hit_type_min = false;
                        }
                    } else if c > 0 {
                        v.may_hit_type_max = false;
                    } else {
                        v.may_hit_type_min = false;
                    }
                    v.num = v.num.refine_ne(c);
                    if matches!(ctx.language, "c" | "cpp")
                        && matches!(c, 34 | 38 | 39 | 60 | 62 | 96)
                        && let Some(ch) = u8::try_from(c).ok().map(char::from)
                    {
                        v.str_val = v
                            .str_val
                            .narrow_charset(CharSet::ALL.difference(CharSet::from_char(ch)));
                    }
                    if v.num.may.is_empty() {
                        env.reachable = false;
                    }
                }
            } else if let (Some(k), Some(c)) = (
                expr_key(right),
                eval_pure_const_num(left, env, ctx.macros, ctx.language),
            ) {
                if (is_eq && truth) || (!is_eq && !truth) {
                    if let Some(v) = env.vars.get_mut(&k) {
                        v.num = DualInterval::exact(c);
                        if c != 0 {
                            v.checked_nonzero = true;
                        }
                    }
                } else if let Some(v) = env.vars.get_mut(&k) {
                    if c == 0 {
                        v.checked_nonzero = true;
                        v.is_exact_zero_float = false;
                        v.maybe_zero_fallthrough = false;
                        if v.is_unsigned {
                            v.may_hit_type_min = false;
                        }
                    } else if c > 0 {
                        v.may_hit_type_max = false;
                    } else {
                        v.may_hit_type_min = false;
                    }
                    v.num = v.num.refine_ne(c);
                    if matches!(ctx.language, "c" | "cpp")
                        && matches!(c, 34 | 38 | 39 | 60 | 62 | 96)
                        && let Some(ch) = u8::try_from(c).ok().map(char::from)
                    {
                        v.str_val = v
                            .str_val
                            .narrow_charset(CharSet::ALL.difference(CharSet::from_char(ch)));
                    }
                    if v.num.may.is_empty() {
                        env.reachable = false;
                    }
                }
            }

            let char_ne_refine = if matches!(ctx.language, "c" | "cpp")
                && ((!is_eq && truth) || (is_eq && !truth))
            {
                let single_char_lit = |e: &HirExpr| -> Option<char> {
                    if let HirExpr::Lit {
                        value: HirLiteral::Str(s),
                        ..
                    } = e
                        && s.len() == 1
                    {
                        return s.chars().next();
                    }
                    let sp = e.span();
                    let raw = ctx
                        .graph_file
                        .source
                        .get(sp.start as usize..sp.end as usize)?;
                    let inner = raw.trim().strip_prefix('\'')?.strip_suffix('\'')?;
                    match inner {
                        "\\'" => Some('\''),
                        "\\\"" => Some('"'),
                        s if s.len() == 1 => s.chars().next(),
                        _ => None,
                    }
                };
                if let Some(ch) = single_char_lit(right) {
                    expr_key(left).map(|k| (k, ch))
                } else if let Some(ch) = single_char_lit(left) {
                    expr_key(right).map(|k| (k, ch))
                } else {
                    None
                }
            } else {
                None
            };
            if let Some((k, ch)) = char_ne_refine
                && matches!(ch, '"' | '&' | '\'' | '<' | '>' | '`')
                && let Some(v) = env.vars.get_mut(&k)
            {
                v.str_val = v
                    .str_val
                    .narrow_charset(CharSet::ALL.difference(CharSet::from_char(ch)));
            }

            let is_c_buf_null_check =
                |call_args: &[ironoak_hir::HirArg], other: &HirExpr, e: &Env| -> bool {
                    matches!(ctx.language, "c" | "cpp")
                        && is_null_lit(other)
                        && call_args.iter().take(2).any(|a| {
                            extract_char_buf_base(&a.value)
                                .is_some_and(|b| e.c_filled_char_bufs.contains(b))
                        })
                };
            if let HirExpr::Call { callee, args, .. } = left.as_ref()
                && !has_anchored_regex_arg(args, env)
                && !is_c_buf_null_check(args, right, env)
            {
                mark_opaque_predicate_args(callee, args, env, ctx);
            }
            if let HirExpr::Call { callee, args, .. } = right.as_ref()
                && !has_anchored_regex_arg(args, env)
                && !is_c_buf_null_check(args, left, env)
            {
                mark_opaque_predicate_args(callee, args, env, ctx);
            }
        }
        HirExpr::Binary {
            op: op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge),
            left,
            right,
            ..
        } => {
            if !truth {
                record_mul_overflow_guard(left, right, *op, env);
            }

            let eff_op = if truth { *op } else { invert_cmp(*op) };
            let float_lit_val = |e: &HirExpr| -> Option<f64> {
                match e {
                    HirExpr::Lit {
                        value: HirLiteral::Float(f),
                        ..
                    } => Some(*f),
                    HirExpr::Unary {
                        op: UnaryOp::Neg,
                        operand,
                        ..
                    } => match operand.as_ref() {
                        HirExpr::Lit {
                            value: HirLiteral::Float(f),
                            ..
                        } => Some(-*f),
                        _ => None,
                    },
                    _ => None,
                }
            };
            if let Some(k) = expr_key(left) {
                if let Some(c) =
                    eval_pure_const_num(right, env, ctx.macros, ctx.language).or_else(|| {
                        eval_polyglot_limit_expr_src(right, ctx.language, &ctx.graph_file.source)
                    })
                {
                    apply_numeric_refinement(&k, eff_op, c, env);
                } else if let Some(fv) = float_lit_val(right) {
                    let v = env.vars.entry(k).or_default();
                    let excludes_zero = match eff_op {
                        BinOp::Gt => fv >= 0.0,
                        BinOp::Ge => fv > 0.0,
                        BinOp::Lt => fv <= 0.0,
                        BinOp::Le => fv < 0.0,
                        _ => false,
                    };
                    if excludes_zero {
                        v.checked_nonzero = true;
                        v.is_exact_zero_float = false;
                        v.maybe_zero_fallthrough = false;
                        if v.num.must.is_some_and(|m| m.as_exact() == Some(0)) {
                            v.num.must = None;
                        }
                    }
                    match eff_op {
                        BinOp::Lt | BinOp::Le => v.checked_upper = true,
                        BinOp::Gt | BinOp::Ge => v.checked_lower_nonneg = true,
                        _ => {}
                    }
                } else {
                    let v = env.vars.entry(k).or_default();
                    match eff_op {
                        BinOp::Lt | BinOp::Le => v.checked_upper = true,
                        BinOp::Gt | BinOp::Ge => v.checked_lower_nonneg = true,
                        _ => {}
                    }
                }
            } else if let Some(k) = expr_key(right) {
                if let Some(c) =
                    eval_pure_const_num(left, env, ctx.macros, ctx.language).or_else(|| {
                        eval_polyglot_limit_expr_src(left, ctx.language, &ctx.graph_file.source)
                    })
                {
                    apply_numeric_refinement(&k, flip_cmp(eff_op), c, env);
                } else if let Some(fv) = float_lit_val(left) {
                    let flipped = flip_cmp(eff_op);
                    let v = env.vars.entry(k).or_default();
                    let excludes_zero = match flipped {
                        BinOp::Gt => fv >= 0.0,
                        BinOp::Ge => fv > 0.0,
                        BinOp::Lt => fv <= 0.0,
                        BinOp::Le => fv < 0.0,
                        _ => false,
                    };
                    if excludes_zero {
                        v.checked_nonzero = true;
                        v.is_exact_zero_float = false;
                        v.maybe_zero_fallthrough = false;
                        if v.num.must.is_some_and(|m| m.as_exact() == Some(0)) {
                            v.num.must = None;
                        }
                    }
                    match flipped {
                        BinOp::Lt | BinOp::Le => v.checked_upper = true,
                        BinOp::Gt | BinOp::Ge => v.checked_lower_nonneg = true,
                        _ => {}
                    }
                } else {
                    let v = env.vars.entry(k).or_default();
                    match flip_cmp(eff_op) {
                        BinOp::Lt | BinOp::Le => v.checked_upper = true,
                        BinOp::Gt | BinOp::Ge => v.checked_lower_nonneg = true,
                        _ => {}
                    }
                }
            } else if matches!(eff_op, BinOp::Gt | BinOp::Ge)
                && let HirExpr::Call { args, .. } = left.as_ref()
                && args.len() == 1
                && let Some(k) = expr_key(&args[0].value)
                && is_nonneg_numeric_lit(right)
                && let Some(v) = env.vars.get_mut(&k)
            {
                // Structural `abs_fn(x) > 0.000001` / `fabs(x) > 0` discharges div-by-zero (`0` excluded!).
                v.checked_nonzero = true;
                v.maybe_zero_fallthrough = false;
            } else if matches!(eff_op, BinOp::Lt | BinOp::Le)
                && let HirExpr::Call { args, .. } = left.as_ref()
                && args.len() == 1
                && let Some(k) = expr_key(&args[0].value)
                && env.vars.contains_key(&k)
            {
                // Structural magnitude-bound guard `abs_fn(x) <= bound` (e.g. `Math.abs(data) <= (long)Math.sqrt(MAX)`):
                // narrows `num` & `feasible_core` to `[-isqrt(C), isqrt(C)]` when `bound = f(C)`, discharging `x * x`!
                let isqrt_opt = extract_isqrt_limit_call(
                    right,
                    env,
                    ctx.macros,
                    ctx.language,
                    &ctx.graph_file.source,
                );
                if let Some(s) = isqrt_opt {
                    let s_bound = if matches!(eff_op, BinOp::Lt) {
                        s.saturating_sub(1).max(0)
                    } else {
                        s
                    };
                    let iv = Interval::range(-s_bound, s_bound);
                    if let Some(v) = env.vars.get_mut(&k) {
                        v.num = v.num.refine(iv);
                        v.checked_upper = true;
                        v.checked_lower_nonneg = true;
                        v.may_hit_type_max = false;
                        v.may_hit_type_min = false;
                        v.exceeds_f32_max = false;
                        v.exceeds_i64_max = false;
                        if let Some(fc) = v.feasible_core {
                            let ref_fc = fc.meet(iv);
                            v.feasible_core = if ref_fc.is_empty() {
                                None
                            } else {
                                Some(ref_fc)
                            };
                        }
                        if v.num.may.is_empty() {
                            env.reachable = false;
                        }
                    }
                } else if let Some(v) = env.vars.get_mut(&k) {
                    v.checked_upper = true;
                    v.checked_lower_nonneg = true;
                    v.may_hit_type_max = false;
                    v.may_hit_type_min = false;
                    v.exceeds_f32_max = false;
                    v.parse_witness = false;
                    v.feasible_core = None;
                }
                // R3 C/C++ `if (strlen(src) < sizeof(dst))` discharges fixed-buffer copy overflow!
                if matches!(ctx.language, "c" | "cpp")
                    && (matches!(right.as_ref(), HirExpr::SizeOf { .. })
                        || eval_pure_const_num(right, env, ctx.macros, ctx.language).is_some())
                {
                    env.copy_len_guarded_vars.insert(k);
                }
            } else if matches!(eff_op, BinOp::Lt | BinOp::Le)
                && ctx.language == "cpp"
                && let HirExpr::Call { callee, args, .. } = left.as_ref()
                && args.is_empty()
                && let HirExpr::Field { base, .. } = callee.as_ref()
                && let Some(k) = expr_key(base)
                && (matches!(right.as_ref(), HirExpr::SizeOf { .. })
                    || eval_pure_const_num(right, env, ctx.macros, ctx.language).is_some())
            {
                env.copy_len_guarded_vars.insert(k);
            } else if let (
                HirExpr::Binary {
                    op: BinOp::Sub,
                    left: sub_l,
                    right: sub_r,
                    ..
                },
                Some(c),
            ) = (
                left.as_ref(),
                eval_pure_const_num(right, env, ctx.macros, ctx.language),
            ) && let Some(k) = expr_key(sub_l)
                && let Some(shift) = eval_pure_const_num(sub_r, env, ctx.macros, ctx.language)
            {
                apply_numeric_refinement(&k, eff_op, c.saturating_add(shift), env);
                if let Some(v) = env.vars.get_mut(&k) {
                    v.neg_witness = true;
                }
            }
            if let HirExpr::Call { callee, args, .. } = left.as_ref() {
                // Pure 1-arg free non-empty length check (`strlen(s) > 0`, `len(s) > 0`) is NOT a
                // character validator — do NOT mark its argument `passed_opaque_call`!
                let is_free_nonempty_len_check = matches!(callee.as_ref(), HirExpr::Ident { .. })
                    && args.len() == 1
                    && matches!(eff_op, BinOp::Gt)
                    && eval_pure_const_num(right, env, ctx.macros, ctx.language) == Some(0);
                if !is_free_nonempty_len_check {
                    mark_opaque_predicate_args(callee, args, env, ctx);
                }
                if matches!(eff_op, BinOp::Gt | BinOp::Ge | BinOp::Ne) {
                    mark_args_checked_nonzero(args, env);
                }
            }
            if let HirExpr::Call { callee, args, .. } = right.as_ref() {
                mark_opaque_predicate_args(callee, args, env, ctx);
                if matches!(flip_cmp(eff_op), BinOp::Gt | BinOp::Ge | BinOp::Ne) {
                    mark_args_checked_nonzero(args, env);
                }
            }
        }
        HirExpr::AssignExpr {
            target: HirTarget::Ident(name),
            ..
        } => {
            refine_null_var(name, !truth, env);
        }
        HirExpr::Binary {
            op: op @ (BinOp::In | BinOp::NotIn),
            left,
            right,
            ..
        } => {
            let excludes = matches!((op, truth), (BinOp::In, false) | (BinOp::NotIn, true));
            if excludes
                && let HirExpr::Lit {
                    value: HirLiteral::Str(sub),
                    ..
                } = left.as_ref()
                && let Some(k) = expr_key(right)
                && let Some(v) = env.vars.get_mut(&k)
            {
                v.str_val = v.str_val.exclude_substring(sub);
            } else if !excludes && let Some(k) = expr_key(left) {
                // Finite constant-set membership allowlist (`if data not in {'a.json', 'b.html'}: return`):
                // narrows `data`'s `CharSet` to the union of the constant literals in the set!
                let mut const_lits: Vec<String> = Vec::new();
                let mut all_const = false;
                match right.as_ref() {
                    HirExpr::List { elements, .. } if !elements.is_empty() => {
                        all_const = true;
                        for el in elements {
                            if let HirExpr::Lit {
                                value: HirLiteral::Str(s),
                                ..
                            } = el
                            {
                                const_lits.push(s.clone());
                            } else {
                                all_const = false;
                                break;
                            }
                        }
                    }
                    HirExpr::Ident { name: set_var, .. } => {
                        if let Some(sv) = env.vars.get(set_var)
                            && !sv.list_elems.is_empty()
                            && sv
                                .list_elems
                                .iter()
                                .all(|el| el.str_val.as_const().is_some())
                        {
                            all_const = true;
                            for el in &sv.list_elems {
                                if let Some(s) = el.str_val.as_const() {
                                    const_lits.push(s.to_string());
                                }
                            }
                        }
                    }
                    _ => {}
                }
                if all_const && !const_lits.is_empty() {
                    let mut union_cs = CharSet::EMPTY;
                    let mut any_dotdot = false;
                    for s in &const_lits {
                        union_cs = union_cs.union(CharSet::from_literal(s));
                        if s.contains("..") {
                            any_dotdot = true;
                        }
                    }
                    if let Some(v) = env.vars.get_mut(&k) {
                        v.str_val = v.str_val.narrow_charset(union_cs);
                        if !any_dotdot {
                            v.str_val = v.str_val.exclude_substring("..");
                        }
                    }
                }
            }
        }
        HirExpr::Field { base, field, .. } => {
            if ctx.language == "csharp" && is_csharp_has_value_prop(field) {
                if let Some(k) = expr_key(base) {
                    refine_null_var(&k, !truth, env);
                }
            } else if truth {
                // Truthy field/optional-chain condition (`if (obj?.a?.b)` / `obj.prop ? ... : ...`)
                // proves every base along the chain is non-null on the true branch!
                refine_chain_bases_nonnull(cond, env);
            }
        }
        HirExpr::Ident { name, .. } => {
            refine_null_var(name, !truth, env);
            // Truthy scalar guard (`if total:`, `evaded / total if total else 0.0`, `if (n)`)
            // excludes numeric zero in languages where `0`/`0.0` is falsy.
            if truth
                && matches!(
                    ctx.language,
                    "python" | "c" | "cpp" | "javascript" | "typescript" | "php" | "php_only"
                )
                && let Some(v) = env.vars.get_mut(name)
            {
                v.checked_nonzero = true;
                v.is_exact_zero_float = false;
                v.maybe_zero_fallthrough = false;
                if v.num.must.is_some_and(|m| m.as_exact() == Some(0)) {
                    v.num.must = None;
                }
            }
        }
        _ => {}
    }
}

/// Returns `true` iff `expr` is a null literal/ident OR JS/TS `undefined`.
fn is_null_or_js_undefined(expr: &HirExpr, language: &str) -> bool {
    if is_null_lit(expr) {
        return true;
    }
    if matches!(language, "javascript" | "typescript")
        && let HirExpr::Ident { name, .. } = expr
        && !name.is_empty()
        && name.bytes().all(|b| b.is_ascii_lowercase())
    {
        return parse_type("typescript", &format!("T|{name}")).is_nullable;
    }
    false
}

/// Returns `true` iff `expr` uses ECMA-262 §13.3.9 optional chaining (`?.` / `?[`).
fn expr_has_optional_chain(expr: &HirExpr, source: &str) -> bool {
    match expr {
        HirExpr::Field { optional: true, .. }
        | HirExpr::Index { optional: true, .. }
        | HirExpr::Call { optional: true, .. } => true,
        HirExpr::Field { base, span, .. } | HirExpr::Index { base, span, .. } => {
            source
                .get(base.span().end as usize..span.end as usize)
                .is_some_and(|s| s.contains("?.") || s.contains("?["))
                || expr_has_optional_chain(base, source)
        }
        HirExpr::Call { callee, span, .. } => {
            source
                .get(callee.span().start as usize..span.end as usize)
                .is_some_and(|s| s.contains("?.") || s.contains("?["))
                || expr_has_optional_chain(callee, source)
        }
        _ => false,
    }
}

/// Walks nested `Field` / `Index` / `Call` bases and marks each base non-null in `env`.
pub(super) fn refine_chain_bases_nonnull(expr: &HirExpr, env: &mut Env) {
    match expr {
        HirExpr::Field { base, .. } | HirExpr::Index { base, .. } => {
            if let Some(k) = expr_key(base) {
                refine_null_var(&k, false, env);
            }
            refine_chain_bases_nonnull(base, env);
        }
        HirExpr::Call { callee, .. } => {
            refine_chain_bases_nonnull(callee, env);
        }
        _ => {}
    }
}

fn mark_args_checked_nonzero(args: &[ironoak_hir::HirArg], env: &mut Env) {
    for a in args {
        if let Some(k) = expr_key(&a.value)
            && let Some(v) = env.vars.get_mut(&k)
        {
            v.checked_nonzero = true;
            v.is_exact_zero_float = false;
            v.maybe_zero_fallthrough = false;
            if v.num.must.is_some_and(|m| m.as_exact() == Some(0)) {
                v.num.must = None;
            }
        }
    }
}

fn record_mul_overflow_guard(left: &HirExpr, right: &HirExpr, op: BinOp, env: &mut Env) {
    let pair = match (op, left, right) {
        (
            BinOp::Lt | BinOp::Le,
            HirExpr::Binary {
                op: BinOp::Div,
                right: denom,
                ..
            },
            other,
        )
        | (
            BinOp::Gt | BinOp::Ge,
            other,
            HirExpr::Binary {
                op: BinOp::Div,
                right: denom,
                ..
            },
        ) => {
            if let (Some(a), Some(b)) = (expr_key(denom), expr_key(other)) {
                Some((a, b))
            } else {
                None
            }
        }
        _ => None,
    };
    if let Some((a, b)) = pair {
        env.mul_overflow_guarded.insert((a, b));
    }
}

pub(super) fn refine_null_var(k: &str, is_null: bool, env: &mut Env) {
    let parsed_src = env.vars.get(k).and_then(|v| v.parsed_from_var.clone());
    let alloc_id_opt = env.vars.get(k).and_then(|v| v.alloc_id);
    if let Some(v) = env.vars.get_mut(k) {
        if is_null {
            if matches!(v.typestate, Typestate::Live { .. }) {
                env.reachable = false;
            } else {
                v.typestate = Typestate::Null;
            }
        } else if v.typestate == Typestate::Null {
            env.reachable = false;
        } else {
            v.typestate = v.typestate.promote_non_null();
            if v.is_heap_alloc && matches!(v.typestate, Typestate::Live { .. }) {
                v.live_heap_on_feasible_path = true;
            }
            v.checked_nonnull = true;
            v.maybe_null_lookup = false;
            v.from_calloc_unchecked = false;
            v.go_err_maybe_nil_ptr = false;
            v.go_zero_nil_ptr = false;
        }
    }
    if !is_null
        && env.reachable
        && let Some(aid) = alloc_id_opt
    {
        for (ok, ov) in env.vars.iter_mut() {
            if ok != k && ov.alloc_id == Some(aid) {
                ov.typestate = ov.typestate.promote_non_null();
                if ov.is_heap_alloc && matches!(ov.typestate, Typestate::Live { .. }) {
                    ov.live_heap_on_feasible_path = true;
                }
                ov.checked_nonnull = true;
                ov.from_calloc_unchecked = false;
            }
        }
    }
    if !is_null && let Some(src_var) = parsed_src {
        if let Some(sv) = env.vars.get_mut(&src_var) {
            sv.str_val = sv.str_val.narrow_charset(CharSet::NUMERIC);
        }
        for ov in env.vars.values_mut() {
            if ov.str_source_var.as_deref() == Some(src_var.as_str()) {
                ov.str_val = ov.str_val.narrow_charset(CharSet::NUMERIC);
            }
        }
    }
}

fn apply_numeric_refinement(k: &str, op: BinOp, c: i128, env: &mut Env) {
    let v = env.vars.entry(k.to_string()).or_default();
    let bound = match op {
        BinOp::Ge => {
            if c >= 0 {
                v.checked_lower_nonneg = true;
                if !v.is_unsigned {
                    v.may_hit_type_min = false;
                }
            }
            if c == 0 {
                v.checked_zero_inclusive_half_guard = true;
            }
            if c > 0 {
                v.checked_lower_gt_zero = true;
                v.checked_nonzero = true;
                v.is_exact_zero_float = false;
                v.maybe_zero_fallthrough = false;
                v.may_hit_type_min = false;
            }
            Interval::range(c, INF)
        }
        BinOp::Gt => {
            v.may_hit_type_min = false;
            if c >= -1 {
                v.checked_lower_nonneg = true;
            }
            if c >= 0 {
                v.checked_lower_gt_zero = true;
                v.checked_nonzero = true;
                v.is_exact_zero_float = false;
                v.maybe_zero_fallthrough = false;
            }
            Interval::range(c.saturating_add(1), INF)
        }
        BinOp::Lt => {
            v.checked_upper = true;
            v.may_hit_type_max = false;
            v.exceeds_f32_max = false;
            v.exceeds_i64_max = false;
            if v.max_str_len_feasible.is_some_and(|m| m >= c) {
                v.max_str_len_feasible = None;
            }
            if c <= 0 {
                v.checked_upper_lt_zero = true;
                v.checked_nonzero = true;
                v.is_exact_zero_float = false;
                v.maybe_zero_fallthrough = false;
            }
            Interval::range(NEG_INF, c.saturating_sub(1))
        }
        BinOp::Le => {
            v.checked_upper = true;
            v.exceeds_f32_max = false;
            v.exceeds_i64_max = false;
            if v.max_str_len_feasible.is_some_and(|m| m > c) {
                v.max_str_len_feasible = None;
            }
            if c < i8::MAX as i128 || (!v.is_unsigned && c == 0) {
                v.may_hit_type_max = false;
            }
            if c == 0 {
                v.checked_zero_inclusive_half_guard = true;
            }
            if c < 0 {
                v.checked_upper_lt_zero = true;
                v.checked_nonzero = true;
                v.may_hit_type_max = false;
            }
            Interval::range(NEG_INF, c)
        }
        _ => return,
    };
    v.num = v.num.refine(bound);
    if let Some(fc) = v.feasible_core {
        let refined = fc.meet(bound);
        v.feasible_core = if refined.is_empty() {
            None
        } else {
            Some(refined)
        };
    }
    if v.num.may.is_empty() {
        env.reachable = false;
    }
}

pub(super) fn has_anchored_regex_arg(args: &[ironoak_hir::HirArg], env: &Env) -> bool {
    args.iter().any(|a| {
        let lit_str = match &a.value {
            HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } => Some(s.clone()),
            HirExpr::Lit {
                value: HirLiteral::Regex { pattern, .. },
                ..
            } => Some(pattern.clone()),
            HirExpr::Ident { name, .. } => env
                .vars
                .get(name)
                .and_then(|v| v.str_val.as_const().map(str::to_string)),
            _ => None,
        };
        lit_str
            .as_deref()
            .and_then(CharSet::from_anchored_regex_literal)
            .is_some()
    })
}

fn extract_anchored_re_raw(e: &HirExpr, env: &Env) -> Option<String> {
    match e {
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } => Some(s.clone()),
        HirExpr::Lit {
            value: HirLiteral::Regex { pattern, .. },
            ..
        } => Some(pattern.clone()),
        HirExpr::Ident { name, .. } => env
            .vars
            .get(name)
            .and_then(|v| v.str_val.as_const().map(str::to_string)),
        HirExpr::AddressOf { expr: inner, .. } => extract_anchored_re_raw(inner, env),
        HirExpr::Call { args, .. } if args.len() == 1 => {
            extract_anchored_re_raw(&args[0].value, env)
        }
        _ => None,
    }
}

fn is_anchored_host_allowlist_re(e: &HirExpr, env: &Env) -> bool {
    extract_anchored_re_raw(e, env).is_some_and(|raw| {
        raw.contains("\\.")
            && CharSet::from_anchored_regex_literal(&raw)
                .is_some_and(|cs| !cs.contains(CharSet::SLASH))
    })
}

fn extract_anchored_re_charset(e: &HirExpr, env: &Env) -> Option<CharSet> {
    extract_anchored_re_raw(e, env)
        .as_deref()
        .and_then(CharSet::from_anchored_regex_literal)
}

fn narrow_var_and_copies(var_key: &str, cs: CharSet, env: &mut Env) {
    if let Some(v) = env.vars.get_mut(var_key) {
        v.str_val = v.str_val.narrow_charset(cs);
    }
    let alias_keys: Vec<String> = env
        .vars
        .iter()
        .filter_map(|(k, v)| {
            if v.str_source_var.as_deref() == Some(var_key) {
                Some(k.clone())
            } else {
                None
            }
        })
        .collect();
    for ak in alias_keys {
        if let Some(v) = env.vars.get_mut(&ak) {
            v.str_val = v.str_val.narrow_charset(cs);
        }
    }
}

/// Returns `true` if any argument in `args` is a delimited regex literal `"/.../"`
/// (e.g. PHP `$re = "/^.*$/"; preg_match($re, $tainted)` — permissive regexes must NOT
/// trigger opaque-predicate sanitization!).
fn is_delimited_regex_arg(args: &[ironoak_hir::HirArg], env: &Env) -> bool {
    args.iter().any(|a| {
        let s_opt = match &a.value {
            HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } => Some(s.as_str()),
            HirExpr::Lit {
                value: HirLiteral::Regex { .. },
                ..
            } => return true,
            HirExpr::Ident { name, .. } => env.vars.get(name).and_then(|v| v.str_val.as_const()),
            _ => None,
        };
        s_opt.is_some_and(|s| {
            let t = s.trim();
            if t.len() < 3 {
                return false;
            }
            if t.starts_with('^') && t.ends_with('$') {
                return true;
            }
            if t.starts_with('/')
                && let Some(last_sl) = t[1..].rfind('/')
            {
                let body = &t[1..1 + last_sl];
                let flags = &t[2 + last_sl..];
                let valid_flags = flags.len() <= 6
                    && flags.bytes().all(|b| {
                        matches!(
                            b,
                            b'i' | b'm'
                                | b's'
                                | b'u'
                                | b'x'
                                | b'g'
                                | b'A'
                                | b'D'
                                | b'S'
                                | b'U'
                                | b'X'
                        )
                    });
                let has_re_meta =
                    body.contains(['^', '$', '*', '+', '?', '[', ']', '(', ')', '|', '\\', '.']);
                return valid_flags && has_re_meta;
            }
            false
        })
    })
}

fn apply_m1_regex_guard(callee: &HirExpr, args: &[ironoak_hir::HirArg], env: &mut Env) -> bool {
    // Method-receiver form: `data.matches("^...$")` OR `re.test(data)` / `regexp.MustCompile("^...$").MatchString(data)`.
    if let HirExpr::Field { base, .. } = callee
        && args.len() == 1
    {
        if let Some(cs) = extract_anchored_re_charset(&args[0].value, env)
            && let Some(k) = expr_key(base)
        {
            if is_anchored_host_allowlist_re(&args[0].value, env) {
                env.host_allowlist_guarded = true;
            }
            narrow_var_and_copies(&k, cs, env);
            return true;
        }
        if let Some(cs) = extract_anchored_re_charset(base, env) {
            if is_anchored_host_allowlist_re(base, env) {
                env.host_allowlist_guarded = true;
            }
            let target_expr = match &args[0].value {
                HirExpr::Call {
                    args: inner_args, ..
                } if inner_args.len() == 1 => &inner_args[0].value,
                other => other,
            };
            if let Some(k) = expr_key(target_expr) {
                narrow_var_and_copies(&k, cs, env);
                return true;
            }
        }
    }

    if args.len() < 2 {
        return false;
    }
    let mut regex_cs: Option<(usize, CharSet)> = None;
    for (idx, a) in args.iter().enumerate() {
        if let Some(cs) = extract_anchored_re_charset(&a.value, env) {
            regex_cs = Some((idx, cs));
            break;
        }
    }
    if let Some((re_idx, cs)) = regex_cs {
        if is_anchored_host_allowlist_re(&args[re_idx].value, env) {
            env.host_allowlist_guarded = true;
        }
        for (idx, a) in args.iter().enumerate() {
            if idx == re_idx {
                continue;
            }
            let target_expr = match &a.value {
                HirExpr::Call {
                    args: inner_args, ..
                } if inner_args.len() == 1 => &inner_args[0].value,
                other => other,
            };
            if let Some(k) = expr_key(target_expr) {
                narrow_var_and_copies(&k, cs, env);
            }
        }
        return true;
    }
    false
}

fn mark_opaque_predicate_args(
    callee: &HirExpr,
    args: &[ironoak_hir::HirArg],
    env: &mut Env,
    ctx: &AnalyzeContext<'_>,
) {
    let fn_name = match callee {
        HirExpr::Ident { name, .. } => name.as_str(),
        HirExpr::Field { field, .. } => field.as_str(),
        _ => "",
    };
    if ctx
        .summaries
        .lookup_in_file(ctx.graph_file.file_id, None, fn_name)
        .is_some()
    {
        return;
    }
    let proven_contract = if let Some(archive) = ctx.contracts
        && let HirExpr::Ident { name: fn_name, .. } = callee
    {
        let const_arg1 = args.get(1).and_then(|a| match &a.value {
            HirExpr::Ident { name, .. }
                if name.len() >= 4
                    && !name.starts_with('$')
                    && name.contains('_')
                    && name
                        .bytes()
                        .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_') =>
            {
                Some(name.as_str())
            }
            _ => None,
        });
        resolve_php_builtin_contract(archive, ctx.language, fn_name, args.len(), const_arg1)
            .filter(|c| c.ret_param_mask != 0)
    } else {
        None
    };
    for (arg_idx, a) in args.iter().enumerate() {
        let mut target_expr = &a.value;
        loop {
            match target_expr {
                HirExpr::AddressOf { expr: inner, .. } => target_expr = inner.as_ref(),
                HirExpr::Call {
                    callee: inner_callee,
                    args: inner_args,
                    ..
                } if inner_args.is_empty() => {
                    if let HirExpr::Field { base, .. } = inner_callee.as_ref() {
                        target_expr = base.as_ref();
                    } else {
                        break;
                    }
                }
                HirExpr::Call {
                    args: inner_args, ..
                } if inner_args.len() == 1 => target_expr = &inner_args[0].value,
                HirExpr::Field { base, .. } if ctx.language == "ruby" => {
                    target_expr = base.as_ref();
                }
                _ => break,
            }
        }
        if let Some(k) = expr_key(target_expr)
            && !(matches!(ctx.language, "c" | "cpp")
                && env.c_filled_char_bufs.contains(&k)
                && args
                    .iter()
                    .skip(1)
                    .any(|a2| matches!(a2.value, HirExpr::SizeOf { .. })))
            && let Some(v) = env.vars.get_mut(&k)
        {
            // If this predicate is a mechanically compiled PHP `MAPC1` validator
            // (e.g. `if (filter_var($x, FILTER_VALIDATE_EMAIL))`), narrow `$x` by its exact
            // proven `keep_mask` instead of marking `$x` opaquely sanitized!
            if let Some(c) = proven_contract {
                if arg_idx < 8 && (c.ret_param_mask & (1u8 << arg_idx)) != 0 {
                    v.str_val = v.str_val.narrow_charset(CharSet(c.keep_may_bits()));
                    if (c.flags & FLAG_BACKSLASH_ESCAPES_QUOTES) != 0 {
                        v.str_val = v.str_val.exclude_substring("\\'").exclude_substring("\\\"");
                    }
                }
            } else {
                v.str_val = v.str_val.mark_passed_opaque_call();
                v.opaque_guarded = true;
            }
        }
    }
    // Chained opaque validation predicate (`schemaValidator.validate(new SchemaInput(data)).isEmpty()`
    // or Rust `(_SchemaInput { value: &data }).validate().is_err()`), plus canonical path confinement
    // (`if !full_path.starts_with(base_dir) { return; }` where `base_dir` is a constant root path):
    // mark receiver/wrapped inputs `passed_opaque_call` on the surviving branch!
    if let HirExpr::Field { base, .. } = callee {
        if args.len() == 1 {
            let arg_const_root_dir = match &args[0].value {
                HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } => Some(s.as_str()),
                HirExpr::Ident { name, .. } => {
                    env.vars.get(name).and_then(|v| v.str_val.as_const())
                }
                _ => None,
            }
            .is_some_and(|s| {
                let b = s.as_bytes();
                b.len() >= 4
                    && ((b[0] == b'/' && b[1] != b'/')
                        || (b[0].is_ascii_alphabetic() && b[1] == b':' && b[2] == b'\\'))
                    && !s.contains("://")
            });
            if arg_const_root_dir && let Some(rk) = expr_key(base) {
                mark_var_and_aliases_opaque(&rk, env);
            }
        }
        match base.as_ref() {
            HirExpr::Call {
                callee: inner_callee,
                args: inner_args,
                ..
            } if !is_delimited_regex_arg(inner_args, env) => {
                mark_opaque_predicate_args(inner_callee, inner_args, env, ctx);
            }
            HirExpr::Map { entries, .. } => {
                for (_, ve) in entries {
                    let mut te = ve;
                    if let HirExpr::AddressOf { expr: inner, .. } = te {
                        te = inner.as_ref();
                    }
                    if let Some(k) = expr_key(te) {
                        mark_var_and_aliases_opaque(&k, env);
                    }
                }
            }
            _ => {}
        }
    }
    for a in args {
        if let HirExpr::Map { entries, .. } = &a.value {
            for (_, ve) in entries {
                let mut te = ve;
                if let HirExpr::AddressOf { expr: inner, .. } = te {
                    te = inner.as_ref();
                }
                if let Some(k) = expr_key(te) {
                    mark_var_and_aliases_opaque(&k, env);
                }
            }
        }
    }
}

fn invert_cmp(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Ge,
        BinOp::Le => BinOp::Gt,
        BinOp::Gt => BinOp::Le,
        BinOp::Ge => BinOp::Lt,
        BinOp::Eq => BinOp::Ne,
        BinOp::Ne => BinOp::Eq,
        other => other,
    }
}

pub(super) fn flip_cmp(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        other => other,
    }
}

fn collect_or_const_str_allowlist(
    expr: &HirExpr,
    env: &Env,
    lits: &mut BTreeSet<String>,
) -> Option<String> {
    match expr {
        HirExpr::Binary {
            op: BinOp::Or,
            left,
            right,
            ..
        } => {
            let lk = collect_or_const_str_allowlist(left, env, lits)?;
            let rk = collect_or_const_str_allowlist(right, env, lits)?;
            if lk == rk { Some(lk) } else { None }
        }
        HirExpr::Binary {
            op: BinOp::Eq,
            left,
            right,
            ..
        } => {
            if let HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } = left.as_ref()
                && let Some(k) = expr_key(right)
            {
                lits.insert(s.clone());
                return Some(k);
            }
            if let HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } = right.as_ref()
                && let Some(k) = expr_key(left)
            {
                lits.insert(s.clone());
                return Some(k);
            }
            None
        }
        HirExpr::Call { callee, args, .. } if args.len() == 1 => {
            let HirExpr::Field { base, .. } = callee.as_ref() else {
                return None;
            };
            let base_const = match base.as_ref() {
                HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } => Some(s.clone()),
                HirExpr::Ident { name, .. } => env
                    .vars
                    .get(name)
                    .and_then(|v| v.str_val.as_const().map(str::to_string)),
                _ => None,
            };
            if let Some(s) = base_const
                && let Some(k) = expr_key(&args[0].value)
            {
                lits.insert(s);
                return Some(k);
            }
            let arg_const = match &args[0].value {
                HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } => Some(s.clone()),
                HirExpr::Ident { name, .. } => env
                    .vars
                    .get(name)
                    .and_then(|v| v.str_val.as_const().map(str::to_string)),
                _ => None,
            };
            if let Some(s) = arg_const
                && let Some(k) = expr_key(base)
            {
                lits.insert(s);
                return Some(k);
            }
            None
        }
        _ => None,
    }
}

fn is_nonneg_numeric_lit(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Int(n),
            ..
        } => *n >= 0,
        HirExpr::Lit {
            value: HirLiteral::Float(f),
            ..
        } => *f >= 0.0,
        _ => false,
    }
}

/// Pure formal-language const-array allowlist guard (ZERO function names!):
/// When a predicate call `f(x, const_arr, ...)` passes a variable `x` alongside a local array
/// initialized solely with constant string literals, intersects `x`'s `CharSet` with the
/// union of character sets of all elements in `const_arr`.
fn apply_const_array_allowlist_guard(
    callee: &HirExpr,
    args: &[ironoak_hir::HirArg],
    env: &mut Env,
) -> bool {
    let unwrap_allowlist_arg = |e: &HirExpr| -> Option<String> {
        let mut cur = e;
        for _ in 0..4 {
            match cur {
                HirExpr::AddressOf { expr: inner, .. } | HirExpr::Cast { expr: inner, .. } => {
                    cur = inner.as_ref();
                }
                HirExpr::Call {
                    callee: inner_c,
                    args: inner_a,
                    ..
                } if inner_a.is_empty() => {
                    if let HirExpr::Field { base, .. } = inner_c.as_ref() {
                        cur = base.as_ref();
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        expr_key(cur)
    };
    // Receiver-side constant array allowlist: `["config.json", "index.html"].contains(&data.as_str())`.
    if args.len() == 1
        && let HirExpr::Field { base, .. } = callee
    {
        let recv_cs: Option<CharSet> = match base.as_ref() {
            HirExpr::List { elements, .. }
                if !elements.is_empty()
                    && elements.iter().all(|el| {
                        matches!(
                            el,
                            HirExpr::Lit {
                                value: HirLiteral::Str(_),
                                ..
                            }
                        )
                    }) =>
            {
                let mut u = CharSet::EMPTY;
                for el in elements {
                    if let HirExpr::Lit {
                        value: HirLiteral::Str(s),
                        ..
                    } = el
                    {
                        u = u.union(CharSet::from_literal(s));
                    }
                }
                Some(u)
            }
            _ => expr_key(base).and_then(|bk| {
                let v = env.vars.get(&bk)?;
                if !v.list_elems.is_empty()
                    && v.list_elems
                        .iter()
                        .all(|el| el.str_val.as_const().is_some())
                {
                    let mut u = CharSet::EMPTY;
                    for el in &v.list_elems {
                        if let Some(s) = el.str_val.as_const() {
                            u = u.union(CharSet::from_literal(s));
                        }
                    }
                    Some(u)
                } else {
                    None
                }
            }),
        };
        if let Some(union_cs) = recv_cs
            && let Some(ak) = unwrap_allowlist_arg(&args[0].value)
            && let Some(v) = env.vars.get_mut(&ak)
        {
            v.str_val = v.str_val.narrow_charset(union_cs);
            let aliases: Vec<String> = env
                .vars
                .iter()
                .filter(|(_, av)| av.str_source_var.as_deref() == Some(ak.as_str()))
                .map(|(k, _)| k.clone())
                .collect();
            for al in aliases {
                if let Some(av) = env.vars.get_mut(&al) {
                    av.str_val = av.str_val.narrow_charset(union_cs);
                }
            }
            return true;
        }
    }
    if args.len() < 2 {
        return false;
    }
    let mut found: Option<(usize, CharSet)> = None;
    for (idx, a) in args.iter().enumerate() {
        let Some(k) = expr_key(&a.value) else {
            continue;
        };
        let Some(v) = env.vars.get(&k) else {
            continue;
        };
        if !v.list_elems.is_empty()
            && v.list_elems
                .iter()
                .all(|el| el.str_val.as_const().is_some())
        {
            let mut union_cs = CharSet::EMPTY;
            for el in &v.list_elems {
                if let Some(s) = el.str_val.as_const() {
                    union_cs = union_cs.union(CharSet::from_literal(s));
                }
            }
            found = Some((idx, union_cs));
            break;
        }
    }
    let Some((arr_idx, union_cs)) = found else {
        return false;
    };
    let mut narrowed_any = false;
    for (idx, a) in args.iter().enumerate() {
        if idx == arr_idx {
            continue;
        }
        if let Some(k) = unwrap_allowlist_arg(&a.value)
            && let Some(v) = env.vars.get_mut(&k)
        {
            v.str_val = v.str_val.narrow_charset(union_cs);
            narrowed_any = true;
        }
    }
    narrowed_any
}

pub(super) fn mark_var_and_aliases_opaque(var_k: &str, env: &mut Env) {
    if let Some(v) = env.vars.get_mut(var_k) {
        v.str_val = v.str_val.mark_passed_opaque_call();
        v.opaque_guarded = true;
    }
    let alias_keys: Vec<String> = env
        .vars
        .iter()
        .filter_map(|(k, v)| {
            if v.str_source_var.as_deref() == Some(var_k) || k.starts_with(&format!("{var_k}.")) {
                Some(k.clone())
            } else {
                None
            }
        })
        .collect();
    for ak in alias_keys {
        if let Some(v) = env.vars.get_mut(&ak) {
            v.str_val = v.str_val.mark_passed_opaque_call();
            v.opaque_guarded = true;
        }
    }
}

pub(super) fn narrow_var_and_aliases_charset(var_k: &str, mask: CharSet, env: &mut Env) {
    if let Some(v) = env.vars.get_mut(var_k) {
        v.str_val = v.str_val.narrow_charset(mask);
    }
    let prefix = format!("{var_k}.");
    let alias_keys: Vec<String> = env
        .vars
        .iter()
        .filter_map(|(k, v)| {
            if v.str_source_var.as_deref() == Some(var_k) || k.starts_with(&prefix) {
                Some(k.clone())
            } else {
                None
            }
        })
        .collect();
    for ak in alias_keys {
        if let Some(v) = env.vars.get_mut(&ak) {
            v.str_val = v.str_val.narrow_charset(mask);
        }
    }
}

fn expr_is_ident_in(expr: &HirExpr, targets: &BTreeSet<String>) -> bool {
    match expr {
        HirExpr::Ident { name, .. } => targets.contains(name),
        HirExpr::Cast { expr: inner, .. } | HirExpr::Await { expr: inner, .. } => {
            expr_is_ident_in(inner, targets)
        }
        _ => false,
    }
}

fn expr_inspects_obj_member(expr: &HirExpr, obj_aliases: &BTreeSet<String>) -> bool {
    match expr {
        HirExpr::Field { base, .. } => {
            expr_is_ident_in(base, obj_aliases) || expr_inspects_obj_member(base, obj_aliases)
        }
        HirExpr::Call { callee, args, .. } => {
            if let HirExpr::Field { base, .. } = callee.as_ref()
                && (expr_is_ident_in(base, obj_aliases)
                    || expr_inspects_obj_member(base, obj_aliases))
            {
                return true;
            }
            expr_inspects_obj_member(callee, obj_aliases)
                || args
                    .iter()
                    .any(|a| expr_inspects_obj_member(&a.value, obj_aliases))
        }
        HirExpr::Binary { left, right, .. } => {
            expr_inspects_obj_member(left, obj_aliases)
                || expr_inspects_obj_member(right, obj_aliases)
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Await { expr: operand, .. } => expr_inspects_obj_member(operand, obj_aliases),
        HirExpr::Index { base, index, .. } => {
            expr_inspects_obj_member(base, obj_aliases)
                || expr_inspects_obj_member(index, obj_aliases)
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            expr_inspects_obj_member(cond, obj_aliases)
                || expr_inspects_obj_member(then_expr, obj_aliases)
                || expr_inspects_obj_member(else_expr, obj_aliases)
        }
        _ => false,
    }
}

fn expr_calls_with_any_var(expr: &HirExpr, vars: &BTreeSet<String>) -> bool {
    match expr {
        HirExpr::Call { callee, args, .. } => {
            if args
                .iter()
                .any(|a| vars.iter().any(|v| expr_mentions_ident(&a.value, v)))
            {
                return true;
            }
            expr_calls_with_any_var(callee, vars)
                || args.iter().any(|a| expr_calls_with_any_var(&a.value, vars))
        }
        HirExpr::Binary { left, right, .. } => {
            expr_calls_with_any_var(left, vars) || expr_calls_with_any_var(right, vars)
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Await { expr: operand, .. } => expr_calls_with_any_var(operand, vars),
        HirExpr::Field { base, .. } => expr_calls_with_any_var(base, vars),
        HirExpr::Index { base, index, .. } => {
            expr_calls_with_any_var(base, vars) || expr_calls_with_any_var(index, vars)
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            expr_calls_with_any_var(cond, vars)
                || expr_calls_with_any_var(then_expr, vars)
                || expr_calls_with_any_var(else_expr, vars)
        }
        _ => false,
    }
}

fn obj_inspected_in_if_guard_before_sink(
    obj: &str,
    arg_vars: &BTreeSet<String>,
    body_rest: &[HirStmt],
    after_try: &[&[HirStmt]],
) -> bool {
    fn scan_stmts(
        stmts: &[HirStmt],
        obj_aliases: &mut BTreeSet<String>,
        derived_from_obj: &mut BTreeSet<String>,
        arg_vars: &BTreeSet<String>,
    ) -> Option<bool> {
        for st in stmts {
            match st {
                HirStmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    if expr_inspects_obj_member(cond, obj_aliases)
                        || derived_from_obj
                            .iter()
                            .any(|d| expr_mentions_ident(cond, d))
                    {
                        return Some(true);
                    }
                    let mut t_obj = obj_aliases.clone();
                    let mut t_drv = derived_from_obj.clone();
                    if scan_stmts(then_body, &mut t_obj, &mut t_drv, arg_vars) == Some(false) {
                        return Some(false);
                    }
                    let mut e_obj = obj_aliases.clone();
                    let mut e_drv = derived_from_obj.clone();
                    if scan_stmts(else_body, &mut e_obj, &mut e_drv, arg_vars) == Some(false) {
                        return Some(false);
                    }
                }
                HirStmt::VarDecl {
                    target: HirTarget::Ident(lhs),
                    init: Some(rhs),
                    ..
                }
                | HirStmt::Assign {
                    target: HirTarget::Ident(lhs),
                    op: AssignOp::Assign,
                    value: rhs,
                    ..
                } => {
                    if expr_inspects_obj_member(rhs, obj_aliases) {
                        derived_from_obj.insert(lhs.clone());
                    } else if expr_is_ident_in(rhs, obj_aliases) {
                        obj_aliases.insert(lhs.clone());
                    } else if obj_aliases.contains(lhs) {
                        return Some(false);
                    }
                }
                HirStmt::Expr { expr, .. } => {
                    if expr_calls_with_any_var(expr, arg_vars) {
                        return Some(false);
                    }
                }
                HirStmt::Return {
                    value: Some(expr), ..
                } => {
                    if expr_calls_with_any_var(expr, arg_vars) {
                        return Some(false);
                    }
                }
                HirStmt::Block { stmts: inner, .. }
                | HirStmt::Try { body: inner, .. }
                | HirStmt::ScopedResource { body: inner, .. } => {
                    if let Some(res) = scan_stmts(inner, obj_aliases, derived_from_obj, arg_vars) {
                        return Some(res);
                    }
                }
                _ => {}
            }
        }
        None
    }

    let mut obj_aliases = BTreeSet::new();
    obj_aliases.insert(obj.to_string());
    let mut derived_from_obj = BTreeSet::new();
    if let Some(res) = scan_stmts(body_rest, &mut obj_aliases, &mut derived_from_obj, arg_vars) {
        return res;
    }
    for slice in after_try {
        if let Some(res) = scan_stmts(slice, &mut obj_aliases, &mut derived_from_obj, arg_vars) {
            return res;
        }
    }
    false
}

pub(super) fn collect_try_validated_vars(
    body: &[HirStmt],
    after_try: &[&[HirStmt]],
    env: &Env,
    opaque_out: &mut BTreeSet<String>,
    ctor_narrow_out: &mut BTreeSet<String>,
) {
    for (b_idx, st) in body.iter().enumerate() {
        let (lhs_var, expr) = match st {
            HirStmt::Expr { expr, .. } => (None, expr),
            HirStmt::Assign {
                target: HirTarget::Ident(v),
                op: AssignOp::Assign,
                value,
                ..
            } => (Some(v.as_str()), value),
            HirStmt::Assign { value, .. } => (None, value),
            HirStmt::VarDecl {
                target: HirTarget::Ident(v),
                init: Some(value),
                ..
            } => (Some(v.as_str()), value),
            HirStmt::VarDecl {
                init: Some(value), ..
            } => (None, value),
            _ => continue,
        };
        let mut e = expr;
        while let HirExpr::Await { expr: inn, .. } | HirExpr::Field { base: inn, .. } = e {
            e = inn.as_ref();
        }
        if let HirExpr::Call { args, is_new, .. } = e {
            let mut arg_vars = BTreeSet::new();
            for a in args {
                collect_ext_arg_var_keys(&a.value, env, &mut arg_vars);
            }
            if arg_vars.is_empty() {
                continue;
            }
            // Distinguish `obj = new T(data)` constructors from non-constructor validators (`is_new == false`)
            // and primitive numeric parsers (`parsed_from_var`): if `is_new == true` and `obj` has zero
            // subsequent field/method inspections in any dominating `If` guard before `data` reaches a sink,
            // narrow ONLY `NEWLINE | SPACE` on `data` instead of marking `data` opaque.
            let is_numeric_parse_lhs = lhs_var
                .and_then(|v| env.vars.get(v))
                .is_some_and(|av| av.parsed_from_var.is_some());
            if *is_new && !is_numeric_parse_lhs {
                let inspected = lhs_var.is_some_and(|obj| {
                    obj_inspected_in_if_guard_before_sink(
                        obj,
                        &arg_vars,
                        &body[b_idx + 1..],
                        after_try,
                    )
                });
                if inspected {
                    opaque_out.extend(arg_vars);
                } else {
                    ctor_narrow_out.extend(arg_vars);
                }
            } else {
                opaque_out.extend(arg_vars);
            }
        }
    }
}

fn collect_cond_predicate_call_arg_vars(expr: &HirExpr, env: &Env, out: &mut BTreeSet<String>) {
    match expr {
        HirExpr::Binary {
            op: BinOp::And | BinOp::Or,
            left,
            right,
            ..
        } => {
            collect_cond_predicate_call_arg_vars(left, env, out);
            collect_cond_predicate_call_arg_vars(right, env, out);
        }
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => {
            collect_cond_predicate_call_arg_vars(operand, env, out);
        }
        HirExpr::Call { args, .. }
            if !args.is_empty()
                && !has_anchored_regex_arg(args, env)
                && !is_delimited_regex_arg(args, env) =>
        {
            for a in args {
                if let Some(k) = expr_key(&a.value)
                    && env
                        .vars
                        .get(&k)
                        .is_some_and(|v| v.str_val.provenance().is_external())
                {
                    out.insert(k);
                }
            }
        }
        _ => {}
    }
}

fn collect_cond_root_vars(cond: &HirExpr, out: &mut BTreeSet<String>) {
    match cond {
        HirExpr::Ident { name, .. } => {
            out.insert(name.clone());
        }
        HirExpr::Unary { operand, .. } => collect_cond_root_vars(operand, out),
        HirExpr::Field { base, .. } | HirExpr::Index { base, .. } => {
            if let Some(r) = root_ident_through_calls(base) {
                out.insert(r.to_string());
            }
        }
        HirExpr::Call { callee, args, .. } => {
            if let Some(r) = root_ident_through_calls(callee) {
                out.insert(r.to_string());
            }
            for a in args {
                collect_cond_root_vars(&a.value, out);
            }
        }
        HirExpr::Binary { left, right, .. } => {
            collect_cond_root_vars(left, out);
            collect_cond_root_vars(right, out);
        }
        _ => {}
    }
}

fn collect_and_ne_const_str_allowlist(
    expr: &HirExpr,
    lits: &mut BTreeSet<String>,
) -> Option<String> {
    match expr {
        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } => {
            let lk = collect_and_ne_const_str_allowlist(left, lits)?;
            let rk = collect_and_ne_const_str_allowlist(right, lits)?;
            if lk == rk { Some(lk) } else { None }
        }
        HirExpr::Binary {
            op: BinOp::Ne,
            left,
            right,
            ..
        } => {
            // C `strcmp(data, "/bin/echo") != 0`
            if matches!(
                right.as_ref(),
                HirExpr::Lit {
                    value: HirLiteral::Int(0),
                    ..
                }
            ) && let HirExpr::Call { args, .. } = left.as_ref()
                && args.len() == 2
            {
                if let HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } = &args[1].value
                    && let Some(k) = expr_key(&args[0].value)
                {
                    lits.insert(s.clone());
                    return Some(k);
                }
                if let HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } = &args[0].value
                    && let Some(k) = expr_key(&args[1].value)
                {
                    lits.insert(s.clone());
                    return Some(k);
                }
            }
            if let HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } = right.as_ref()
                && let Some(k) = expr_key(left)
            {
                lits.insert(s.clone());
                return Some(k);
            }
            if let HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } = left.as_ref()
                && let Some(k) = expr_key(right)
            {
                lits.insert(s.clone());
                return Some(k);
            }
            None
        }
        _ => None,
    }
}

/// Executes a Go `if init; cond` initializer clause by parsing ONLY the isolated init statement
/// via Ironoak's assembly Go parser and remapping any emitted finding spans to `stmt_span`.
fn exec_go_if_init_stmt(
    init_src: &str,
    stmt_span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    let Some(lang) = ironoak::Language::by_name("go") else {
        return;
    };
    let wrapped = format!("package p\nfunc _() {{\n{init_src}\n}}\n");
    let mut parser = ironoak::Parser::with_limits(
        lang,
        ironoak::Limits::for_source_len(wrapped.len().max(256)),
    );
    let Ok(tree) = parser.parse(&wrapped) else {
        return;
    };
    let hir = ironoak_hir::lower_to_hir("go", &tree, &wrapped);
    let Some(f) = hir.functions.first() else {
        return;
    };
    let before = ctx.findings.len();
    let prev_depth = ctx.expr_depth;
    ctx.expr_depth = prev_depth + 1;
    exec_stmts(&f.body, env, ctx);
    ctx.expr_depth = prev_depth;
    for finding in &mut ctx.findings[before..] {
        finding.span = stmt_span;
    }
}
