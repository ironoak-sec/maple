use crate::csmi::check_sql_template_breakout;
use crate::domain::{
    AbstractVal, CharSet, DualInterval, Env, INF, Interval, StringTemplate, Typestate,
};
use crate::epistemic::{RawFinding, expr_key, is_null_lit};
use crate::preproc::MacroTable;
use crate::tier1_oracles::{
    check_http_header_key_value, check_http_header_template, check_ldap_filter_breakout,
    check_rfc6265_brace_options_src, check_rfc6265_cookie_map, check_rfc6265_cookie_template,
};
use ironoak_hir::{
    AssignOp, BinOp, HirExpr, HirLiteral, HirStmt, HirTarget, HirTemplatePart, HirTypeKind, Span,
    UnaryOp, parse_type,
};
use maple_core::axioms::{
    is_assert_kw, is_c_alloc, is_c_const_or_static_kw, is_c_noreturn, is_c_static_or_extern_kw,
    is_c_union_kw, is_c_volatile_kw, is_py_range_builtin, is_py_repr_or_str, is_receiver_ident,
    is_rfc6265_set_cookie_key, is_std_program_entry, is_string_type_name,
};
use maple_core::{AnalysisLayer, ViolationKind};
use std::collections::{BTreeMap, BTreeSet};

use super::call::{CallParts, collect_ext_arg_var_keys, eval_call, unwrap_casts};
use super::cond::{
    collect_try_validated_vars, eval_cond_branch_envs, eval_cond_static, exec_if_with_conts,
    expr_has_assign, flip_cmp, mark_var_and_aliases_opaque, narrow_var_and_aliases_charset,
    refine_env_by_cond,
};
use super::cpp_decl::{
    apply_cpp_direct_or_brace_init, check_cpp_unresolved_decl_call_templates,
    check_cpp_unresolved_decl_wide_cast, is_cpp_ptr_valued_map_type, parse_bracket_len_from_src,
    parse_bracket_single_sizeof_type, parse_c_fn_ptr_init, try_exec_cpp_brace_decl_stmt,
    try_exec_cpp_placement_new_decl, try_exec_cpp_ref_alias_stmt,
    try_exec_cpp_unresolved_ptr_copy_stmt, try_exec_cpp_unresolved_scalar_init,
};
use super::expr::{
    eval_expr, eval_expr_with_type_hint, eval_pure_const_num, eval_str_const_num,
    parse_simple_ptr_arith, root_ident_of_expr, split_top_level_commas,
};
use super::memory::{
    ArithOverflowOp, OverflowCtx, check_c_early_return_leaks,
    check_c_small_loop_aliased_double_free, check_c_struct_cast_small_buf, check_div_zero,
    check_index_access, check_maybe_null_lookup_deref, check_pointer_deref, check_signed_overflow,
    check_uncontrolled_loop_bound, clear_points_to_uninit_for, mark_alloc_escaped,
    mark_alloc_stored_to_escape,
};
use super::types::{
    apply_decl_type, clean_type_name, is_all_caps_c_macro, make_uninit_decl_val,
    maybe_apply_w1_try_parse, maybe_apply_w2a_strict, normalize_hir_type, primitive_type_bounds,
};
use super::{AnalyzeContext, MAX_EXPR_DEPTH};

/// Parses the source gap between two adjacent Python `HirStmt::Expr` statements when a
/// parenthesized or multiline augmented assignment (`target += (\n expr \n)`) splits into
/// `(lhs, rhs)`. Accepts only an augmented-assignment operator followed by whitespace,
/// opening parens, line continuations, or `# ...` comments.
fn parse_python_aug_assign_gap(gap: &str) -> Option<AssignOp> {
    let trimmed = gap.trim_start_matches([' ', '\t']);
    let (op, rest) = if let Some(r) = trimmed.strip_prefix("+=") {
        (AssignOp::AddAssign, r)
    } else if let Some(r) = trimmed.strip_prefix("-=") {
        (AssignOp::SubAssign, r)
    } else if let Some(r) = trimmed.strip_prefix("*=") {
        (AssignOp::MulAssign, r)
    } else if let Some(r) = trimmed.strip_prefix("//=") {
        (AssignOp::DivAssign, r)
    } else if let Some(r) = trimmed.strip_prefix("/=") {
        (AssignOp::DivAssign, r)
    } else {
        let r = trimmed.strip_prefix("%=")?;
        (AssignOp::ModAssign, r)
    };
    let bytes = rest.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b' ' | b'\t' | b'\r' | b'\n' | b'(' | b'\\' => i += 1,
            b'#' => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            _ => return None,
        }
    }
    Some(op)
}

/// Converts a pure-syntax lvalue expression into its corresponding `HirTarget`.
fn expr_to_hir_target(expr: &HirExpr) -> Option<HirTarget> {
    match expr {
        HirExpr::Ident { name, .. } => Some(HirTarget::Ident(name.clone())),
        HirExpr::Field { base, field, .. } => Some(HirTarget::Field {
            base: base.clone(),
            field: field.clone(),
        }),
        HirExpr::Index { base, index, .. } => Some(HirTarget::Index {
            base: base.clone(),
            index: index.clone(),
        }),
        _ => None,
    }
}

/// Returns `true` iff `gap` between a type identifier and variable identifier in C/C++
/// consists exclusively of pointer/reference declarators (`*`, `**`, `* &`) and C/C++
/// cv-qualifiers (`const`/`volatile`), with at least one `*` and no statement delimiters.
fn is_c_ptr_decl_gap(gap: &str) -> bool {
    if gap.contains('\n') || gap.contains('\r') || !gap.contains('*') {
        return false;
    }
    let mut saw_star = false;
    let mut saw_any = false;
    for tok in gap.split_whitespace() {
        saw_any = true;
        if tok.bytes().all(|b| b == b'*' || b == b'&') {
            if tok.contains('*') {
                saw_star = true;
            }
        } else if !is_c_const_or_static_kw(tok) && !is_c_volatile_kw(tok) {
            return false;
        }
    }
    saw_any && saw_star
}

/// Verifies that nothing on the same statement before `start` looks like an expression operator,
/// permitting only whitespace, leading C/C++ type/storage keywords, and `::` scope prefixes.
fn is_c_decl_line_prefix_clean(source: &str, start: usize) -> bool {
    let bytes = source.as_bytes();
    let end = start.min(bytes.len());
    let mut p = end;
    while p > 0 {
        let b = bytes[p - 1];
        if matches!(b, b'\n' | b';' | b'{') {
            break;
        }
        p -= 1;
    }
    let prefix = &bytes[p..end];
    let mut i = 0usize;
    while i < prefix.len() {
        let b = prefix[i];
        if b.is_ascii_alphanumeric() || matches!(b, b'_' | b' ' | b'\t' | b'\r') {
            i += 1;
        } else if b == b':' && i + 1 < prefix.len() && prefix[i + 1] == b':' {
            i += 2;
        } else {
            return false;
        }
    }
    true
}

pub fn exec_stmts(stmts: &[HirStmt], env: &mut Env, ctx: &mut AnalyzeContext<'_>) {
    exec_stmts_with_conts(stmts, &[], env, ctx);
}

pub(super) fn exec_stmts_with_conts(
    stmts: &[HirStmt],
    outer_conts: &[&[HirStmt]],
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    let has_goto = stmts.iter().any(|s| matches!(s, HirStmt::Goto { .. }));
    let label_pos: BTreeMap<&str, usize> = if has_goto {
        stmts
            .iter()
            .enumerate()
            .filter_map(|(i, s)| match s {
                HirStmt::Label { name, .. } => Some((name.as_str(), i)),
                _ => None,
            })
            .collect()
    } else {
        BTreeMap::new()
    };
    let mut visited_labels: BTreeSet<&str> = BTreeSet::new();
    let mut jumps = 0usize;
    let mut arrived_via_goto = false;

    let mut idx = 0usize;
    while idx < stmts.len() {
        let st = &stmts[idx];
        if let HirStmt::Goto { label, .. } = st
            && env.reachable
            && jumps < 32
            && let Some(&target) = label_pos.get(label.as_str())
            && visited_labels.insert(label.as_str())
        {
            idx = target;
            jumps += 1;
            arrived_via_goto = true;
            continue;
        }
        if matches!(st, HirStmt::Label { .. }) {
            let from_goto = arrived_via_goto;
            arrived_via_goto = false;
            env.reachable = true;
            if !from_goto {
                for v in env.vars.values_mut() {
                    if matches!(
                        v.typestate,
                        Typestate::Null | Typestate::Uninit | Typestate::Freed
                    ) {
                        v.typestate = Typestate::Unknown;
                    }
                    v.may_be_uninit = false;
                }
                env.derefed_before_null_check.clear();
                env.guard_worlds.clear();
            }
        } else {
            arrived_via_goto = false;
        }
        if !env.reachable {
            break;
        }

        // Enforce C/C++ `#ifdef/#else/#elif` mutual exclusivity across sibling statements!
        if matches!(ctx.language, "c" | "cpp")
            && let Some(pp_end) = try_exec_ifdef_group(stmts, idx, env, ctx)
        {
            idx = pp_end;
            continue;
        }

        // PHP flat-lowered `foreach (EXPR as $var)` pair: bind `$var` to the split/container element.
        if matches!(ctx.language, "php" | "php_only")
            && let HirStmt::Expr {
                expr: src_expr,
                span: s1,
            } = st
            && let Some(HirStmt::Expr {
                expr: HirExpr::Ident { name: iv, .. },
                span: s2,
            }) = stmts.get(idx + 1)
            && s1.end <= s2.start
            && ctx
                .graph_file
                .source
                .get(s1.end as usize..s2.start as usize)
                .is_some_and(|gap| gap.contains(" as "))
        {
            let ev = eval_expr(src_expr, env, ctx);
            let elem_opt = if let Some(first) = ev.list_elems.first()
                && first.str_val.is_sql_ldap_xpath_raw()
                && !first.str_val.passed_opaque_call()
            {
                Some(first.clone())
            } else if ev.str_val.is_sql_ldap_xpath_raw() && !ev.str_val.passed_opaque_call() {
                Some(ev)
            } else {
                None
            };
            if let Some(elem_val) = elem_opt {
                let bare = iv.trim_start_matches('$');
                env.vars.insert(bare.to_string(), elem_val.clone());
                env.vars.insert(format!("${bare}"), elem_val);
            }
            idx += 2;
            continue;
        }

        // Python parenthesized augmented assignment (`target += (\n expr \n)`, `obj.f += (...)`,
        // `d[k] += (...)`, including nested parens/comments) lowers as two consecutive `HirStmt::Expr`s.
        if ctx.language == "python"
            && let HirStmt::Expr {
                expr: lhs_expr,
                span: s1,
            } = st
            && let Some(HirStmt::Expr {
                expr: rhs_expr,
                span: s2,
            }) = stmts.get(idx + 1)
            && s1.end <= s2.start
            && let Some(gap) = ctx
                .graph_file
                .source
                .get(s1.end as usize..s2.start as usize)
            && let Some(aug_op) = parse_python_aug_assign_gap(gap)
            && let Some(target) = expr_to_hir_target(lhs_expr)
        {
            exec_assign(
                &target,
                aug_op,
                rhs_expr,
                Span {
                    start: s1.start,
                    end: s2.end,
                },
                env,
                ctx,
            );
            idx += 2;
            continue;
        }

        // Pure syntactic C macro-header loop detection & C/C++ pointer-declaration recovery.
        if matches!(ctx.language, "c" | "cpp") {
            // ISO C/C++ pointer declaration lowered as 3 consecutive `HirStmt::Expr` statements
            // (`FILE *pFile = NULL;`, `int64_t * &dataRef = data;`, `MyType *p = alloc(...);`).
            // In ISO C/C++, `A * B = C` is never a valid multiplication expression (prvalue LHS).
            if let HirStmt::Expr {
                expr: lhs_ty_expr,
                span: s1,
            } = st
                && matches!(lhs_ty_expr, HirExpr::Ident { .. } | HirExpr::Field { .. })
                && let Some(HirStmt::Expr {
                    expr: HirExpr::Ident { name: var_name, .. },
                    span: s2,
                }) = stmts.get(idx + 1)
                && let Some(HirStmt::Expr {
                    expr: init_expr,
                    span: s3,
                }) = stmts.get(idx + 2)
                && s1.end <= s2.start
                && s2.end <= s3.start
                && let Some(ty_src) = ctx
                    .graph_file
                    .source
                    .get(s1.start as usize..s1.end as usize)
                && let Some(gap1) = ctx
                    .graph_file
                    .source
                    .get(s1.end as usize..s2.start as usize)
                && let Some(gap2) = ctx
                    .graph_file
                    .source
                    .get(s2.end as usize..s3.start as usize)
                && is_c_ptr_decl_gap(gap1)
                && gap2.trim() == "="
                && is_c_decl_line_prefix_clean(&ctx.graph_file.source, s1.start as usize)
            {
                let ty_str = format!("{} {}", ty_src.trim(), gap1.trim());
                let synth = HirStmt::VarDecl {
                    target: HirTarget::Ident(var_name.clone()),
                    ty: Some(ty_str),
                    init: Some(init_expr.clone()),
                    is_const: false,
                    span: Span {
                        start: s1.start,
                        end: s3.end,
                    },
                };
                exec_stmt(&synth, env, ctx);
                idx += 3;
                continue;
            }
            if let HirStmt::Expr {
                expr: HirExpr::Call { args, .. },
                ..
            } = st
                && matches!(stmts.get(idx + 1), Some(HirStmt::Block { .. }))
            {
                for a in args {
                    if let HirExpr::Ident { name, .. } = &a.value
                        && let Some(v) = env.vars.get_mut(name)
                    {
                        if matches!(v.typestate, Typestate::Null | Typestate::Uninit) {
                            v.typestate = Typestate::Unknown;
                        }
                        v.num = DualInterval::TOP;
                    }
                }
                idx += 1;
                continue;
            }
            if let HirStmt::Expr {
                expr: HirExpr::Ident { name, .. },
                ..
            } = st
                && name.contains(',')
            {
                for part in name.split(',') {
                    let tok = part.trim();
                    if let Some(v) = env.vars.get_mut(tok) {
                        if matches!(v.typestate, Typestate::Null | Typestate::Uninit) {
                            v.typestate = Typestate::Unknown;
                        }
                        v.num = DualInterval::TOP;
                    }
                }
                idx += 1;
                continue;
            }
        }
        // ISO C99 §7.20.3.4: `p = realloc(p, new_size)` self-overwrite leak when `p` is Live heap,
        // unaliased, and the immediately following statement does not terminate on `p == NULL`.
        if ctx.emit_findings
            && matches!(ctx.language, "c" | "cpp")
            && let HirStmt::Assign {
                target: HirTarget::Ident(lhs_name),
                op: AssignOp::Assign,
                value,
                span,
            } = st
            && let HirExpr::Call {
                callee,
                args,
                is_new: false,
                ..
            } = unwrap_casts(value)
            && let HirExpr::Ident { name: cname, .. } = callee.as_ref()
            && is_c_alloc(cname)
            && cname.as_bytes().first() == Some(&b'r')
            && args.len() == 2
            && let HirExpr::Ident { name: a0_name, .. } = unwrap_casts(&args[0].value)
            && a0_name == lhs_name
            && let Some(prev) = env.vars.get(lhs_name)
            && prev.is_heap_alloc
            && matches!(
                prev.typestate,
                Typestate::Live {
                    is_stack: false,
                    ..
                }
            )
            && let Some(aid) = prev.alloc_id
            && !env
                .vars
                .iter()
                .any(|(k, ov)| k != lhs_name && ov.alloc_id == Some(aid))
            && !next_stmt_terminates_on_null(stmts.get(idx + 1), lhs_name)
        {
            ctx.findings.push(RawFinding {
                layer: AnalysisLayer::CoreDualWpds,
                violation: ViolationKind::MemoryLeak,
                rule_tag: "c_realloc_self_overwrite".to_string(),
                span: *span,
                line_override: None,
                message: format!(
                    "Layer A ISO C99 §7.20.3.4 CWE-401: `{lhs_name} = realloc({lhs_name}, ...)` overwrites live heap pointer without saving original handle"
                ),
            });
            mark_alloc_escaped(aid, env);
            mark_alloc_stored_to_escape(aid, env);
        }
        // Pure canonicalize-then-prefix-check guard (`$r = f('/prefix/' . $x); if (... $r ... '/prefix/' ...) return;`):
        // suppress PathTraversal ONLY on the canonicalization call `$r = f(...)` itself!
        let rest = &stmts[idx + 1..];
        let canon_guarded = stmt_is_prefix_confined_canonicalizer(st, rest, env);
        if canon_guarded {
            env.suppress_path_traversal_once = true;
        }
        if matches!(
            st,
            HirStmt::Try { .. }
                | HirStmt::If { .. }
                | HirStmt::Block { .. }
                | HirStmt::Label { .. }
        ) {
            let mut next_conts: Vec<&[HirStmt]> = Vec::with_capacity(outer_conts.len() + 1);
            next_conts.push(rest);
            next_conts.extend_from_slice(outer_conts);
            exec_stmt_with_conts(st, &next_conts, env, ctx);
        } else {
            exec_stmt(st, env, ctx);
        }
        env.suppress_path_traversal_once = false;
        idx += 1;
    }
}

fn stmt_is_prefix_confined_canonicalizer(st: &HirStmt, rest: &[HirStmt], env: &Env) -> bool {
    let (res_var, mut init_expr) = match st {
        HirStmt::VarDecl {
            target: HirTarget::Ident(name),
            init: Some(expr),
            ..
        }
        | HirStmt::Assign {
            target: HirTarget::Ident(name),
            op: AssignOp::Assign,
            value: expr,
            ..
        } => (name.as_str(), expr),
        _ => return false,
    };
    // Unwrap `.await` and 0-arg adapter chains (e.g. `canonicalize(...).await.unwrap_or_default()`).
    for _ in 0..4 {
        match init_expr {
            HirExpr::Await { expr, .. } => init_expr = expr.as_ref(),
            HirExpr::Call { callee, args, .. } if args.is_empty() => {
                if let HirExpr::Field { base, .. } = callee.as_ref() {
                    init_expr = base.as_ref();
                } else {
                    break;
                }
            }
            _ => break,
        }
    }
    let HirExpr::Call {
        args: call_args, ..
    } = init_expr
    else {
        return false;
    };
    if call_args.is_empty() || call_args.len() > 2 {
        return false;
    }
    let mut prefixes: Vec<String> = Vec::new();
    let mut prefix_vars: Vec<String> = Vec::new();
    for a in call_args {
        collect_root_dir_prefixes(&a.value, env, &mut prefixes, &mut prefix_vars);
    }
    if prefixes.is_empty() && prefix_vars.is_empty() {
        return false;
    }
    for next in rest.iter().take(2) {
        if let HirStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } = next
        {
            let branch_exits = |body: &[HirStmt]| {
                body.iter()
                    .any(|s| matches!(s, HirStmt::Return { .. } | HirStmt::Throw { .. }))
            };
            if (branch_exits(then_body) || branch_exits(else_body))
                && expr_mentions_ident(cond, res_var)
                && (prefixes.iter().any(|p| expr_contains_str_lit(cond, p))
                    || prefix_vars.iter().any(|pv| expr_mentions_ident(cond, pv)))
            {
                return true;
            }
        }
    }
    false
}

fn collect_root_dir_prefixes(
    e: &HirExpr,
    env: &Env,
    out: &mut Vec<String>,
    out_vars: &mut Vec<String>,
) {
    match e {
        HirExpr::Ident { name, .. } => {
            if let Some(s) = env.vars.get(name).and_then(|v| v.str_val.as_const()) {
                let pb = s.as_bytes();
                if pb.len() >= 4
                    && ((pb[0] == b'/' && pb[1] != b'/')
                        || (pb[0].is_ascii_alphabetic() && pb[1] == b':' && pb[2] == b'\\'))
                    && !s.contains("://")
                {
                    out.push(s.to_string());
                    out_vars.push(name.clone());
                }
            }
        }
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } => {
            let pb = s.as_bytes();
            if pb.len() >= 4
                && ((pb[0] == b'/' && pb[1] != b'/' && pb[pb.len() - 1] == b'/')
                    || (pb[0].is_ascii_alphabetic()
                        && pb[1] == b':'
                        && pb[2] == b'\\'
                        && pb[pb.len() - 1] == b'\\'))
                && !s.contains("://")
            {
                out.push(s.clone());
            }
        }
        HirExpr::Binary { left, right, .. } => {
            collect_root_dir_prefixes(left, env, out, out_vars);
            collect_root_dir_prefixes(right, env, out, out_vars);
        }
        HirExpr::Template { parts, .. } => {
            for p in parts {
                if let HirTemplatePart::Literal(t) = p {
                    let pb = t.as_bytes();
                    if pb.len() >= 4 && pb[0] == b'/' && pb[1] != b'/' && pb[pb.len() - 1] == b'/' {
                        out.push(t.clone());
                    }
                }
            }
        }
        HirExpr::Call { args, .. } => {
            for a in args {
                collect_root_dir_prefixes(&a.value, env, out, out_vars);
            }
        }
        _ => {}
    }
}

pub(super) fn expr_mentions_ident(e: &HirExpr, target: &str) -> bool {
    let bare = target.trim_start_matches('$');
    match e {
        HirExpr::Ident { name, .. } => name == target || name.trim_start_matches('$') == bare,
        HirExpr::Binary { left, right, .. } => {
            expr_mentions_ident(left, target) || expr_mentions_ident(right, target)
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. }
        | HirExpr::AddressOf { expr: operand, .. }
        | HirExpr::Await { expr: operand, .. } => expr_mentions_ident(operand, target),
        HirExpr::Field { base, .. } => expr_mentions_ident(base, target),
        HirExpr::Index { base, index, .. } => {
            expr_mentions_ident(base, target) || expr_mentions_ident(index, target)
        }
        HirExpr::Call { callee, args, .. } => {
            expr_mentions_ident(callee, target)
                || args.iter().any(|a| expr_mentions_ident(&a.value, target))
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            expr_mentions_ident(cond, target)
                || expr_mentions_ident(then_expr, target)
                || expr_mentions_ident(else_expr, target)
        }
        _ => false,
    }
}

fn expr_contains_str_lit(e: &HirExpr, needle: &str) -> bool {
    let trimmed_needle = needle.trim_end_matches(['/', '\\']);
    match e {
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } => s == needle || (!trimmed_needle.is_empty() && s == trimmed_needle),
        HirExpr::Binary { left, right, .. } => {
            expr_contains_str_lit(left, needle) || expr_contains_str_lit(right, needle)
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Await { expr: operand, .. } => expr_contains_str_lit(operand, needle),
        HirExpr::Field { base, .. } => expr_contains_str_lit(base, needle),
        HirExpr::Call { callee, args, .. } => {
            expr_contains_str_lit(callee, needle)
                || args.iter().any(|a| expr_contains_str_lit(&a.value, needle))
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            expr_contains_str_lit(cond, needle)
                || expr_contains_str_lit(then_expr, needle)
                || expr_contains_str_lit(else_expr, needle)
        }
        _ => false,
    }
}

/// Detects a contiguous group of statements inside mutually exclusive `#ifdef`/`#else`/`#elif`
/// arms of the same preprocessor block `bid`, executes each arm on its own cloned `Env`, and joins!
fn try_exec_ifdef_group(
    stmts: &[HirStmt],
    start: usize,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> Option<usize> {
    let line0 = ctx.graph_file.line_of(stmts[start].span().start);
    let pp0 = ctx.graph_file.pp_constraints(line0);
    let &(bid, arm0) = pp0.last()?;
    if env.pp_committed.contains_key(&bid) {
        return None;
    }
    let mut end = start + 1;
    let mut saw_other_arm = false;
    while end < stmts.len() {
        let ln = ctx.graph_file.line_of(stmts[end].span().start);
        let pp = ctx.graph_file.pp_constraints(ln);
        if let Some(&(_, arm_i)) = pp.iter().find(|&&(b, _)| b == bid) {
            if arm_i != arm0 {
                saw_other_arm = true;
            }
            end += 1;
        } else {
            break;
        }
    }
    if !saw_other_arm {
        return None;
    }

    // Group statements by `arm_id` and execute each arm independently from `pre_env`.
    let mut by_arm: BTreeMap<u32, Vec<&HirStmt>> = BTreeMap::new();
    for st in &stmts[start..end] {
        let ln = ctx.graph_file.line_of(st.span().start);
        let pp = ctx.graph_file.pp_constraints(ln);
        if let Some(&(_, arm_i)) = pp.iter().find(|&&(b, _)| b == bid) {
            by_arm.entry(arm_i).or_default().push(st);
        }
    }
    let pre_env = env.clone();
    let mut joined: Option<Env> = None;
    for (arm_i, arm_stmts) in by_arm {
        let mut arm_env = pre_env.clone();
        arm_env.pp_committed.insert(bid, arm_i);
        for st in arm_stmts {
            if !arm_env.reachable {
                break;
            }
            exec_stmt(st, &mut arm_env, ctx);
        }
        arm_env.pp_committed.remove(&bid);
        joined = Some(match joined {
            Some(prev) => prev.join(&arm_env),
            None => arm_env,
        });
    }
    if let Some(j) = joined {
        *env = j;
    }
    Some(end)
}

pub(super) fn exec_stmt(stmt: &HirStmt, env: &mut Env, ctx: &mut AnalyzeContext<'_>) {
    exec_stmt_with_conts(stmt, &[], env, ctx);
}

fn exec_stmt_with_conts(
    stmt: &HirStmt,
    conts: &[&[HirStmt]],
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    match stmt {
        HirStmt::VarDecl {
            target,
            ty,
            init,
            span,
            ..
        } => {
            // C++11 aggregate uniform brace-initialization (`Payload _pd{user_input};` / `Payload _pd = {user_input};`).
            if ctx.language == "cpp"
                && let Some(raw) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && try_exec_cpp_brace_decl_stmt(raw, env, ctx)
            {
                return;
            }
            // Handle C/C++ call-vs-declaration typedef ambiguity: `fn(*var);`.
            if matches!(ctx.language, "c" | "cpp")
                && init.is_none()
                && let HirTarget::Ident(var_name) = target
                && let Some(existing) = env.vars.get(var_name).cloned()
            {
                let raw = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                    .unwrap_or("");
                if raw.contains('(') && raw.contains(')') {
                    // C/C++ typedef-vs-call ambiguity on 1-arg function-pointer or in-file call `funcPtr(data);`!
                    if let Some(ty_s) = ty.as_deref().map(str::trim)
                        && !raw.contains('[')
                    {
                        let target_fn = if ctx.file_fns.contains_key(ty_s) {
                            Some(ty_s.to_string())
                        } else {
                            env.vars
                                .get(ty_s)
                                .and_then(|v| v.class_name.clone())
                                .filter(|cn| ctx.file_fns.contains_key(cn))
                        };
                        if let Some(fn_n) = target_fn {
                            let synth_callee = HirExpr::Ident {
                                name: fn_n,
                                span: *span,
                            };
                            let synth_args = vec![ironoak_hir::HirArg {
                                name: None,
                                value: HirExpr::Ident {
                                    name: var_name.clone(),
                                    span: *span,
                                },
                                is_spread: false,
                            }];
                            let _ = eval_call(
                                CallParts {
                                    callee: &synth_callee,
                                    args: &synth_args,
                                    is_new: false,
                                    optional: false,
                                    is_void_stmt: true,
                                    span: *span,
                                },
                                None,
                                env,
                                ctx,
                            );
                            return;
                        }
                    }
                    let parsed_ty = ty.as_deref().map(|t| {
                        let mut pt = normalize_hir_type(ctx.language, parse_type(ctx.language, t));
                        // Java C-style array declarator (`String names[] = data.split("-");`):
                        // brackets follow the variable identifier rather than the base type token.
                        if !pt.is_array()
                            && let Some(init_e) = init
                            && let Some(decl_lhs) = ctx
                                .graph_file
                                .source
                                .get(span.start as usize..init_e.span().start as usize)
                            && decl_lhs.contains('[')
                        {
                            pt.array_dims.push(None);
                        }
                        pt
                    });
                    let is_unknown_named = parsed_ty.as_ref().is_some_and(|t| {
                        t.kind == HirTypeKind::Named
                            && !ctx
                                .summaries
                                .structs
                                .fields
                                .contains_key(&clean_type_name(&t.raw))
                    });
                    if is_unknown_named {
                        if let Some(ev) = env.vars.get_mut(var_name) {
                            ev.used_by_local_sink = true;
                        }
                        if ctx.emit_findings {
                            let synth = HirExpr::Ident {
                                name: var_name.clone(),
                                span: *span,
                            };
                            if let Some(lb) = raw.find('[')
                                && let Some(rb_rel) = raw[lb + 1..].find(']')
                            {
                                let is_prim_elem = existing
                                    .hir_type
                                    .as_ref()
                                    .is_some_and(|t| t.kind.is_primitive_scalar());
                                if existing.elements_uninit
                                    && is_prim_elem
                                    && !env.addr_or_cond_assigned.contains(var_name)
                                    && !env.written_in_any_branch.contains(var_name)
                                {
                                    ctx.findings.push(RawFinding {
                                        layer: AnalysisLayer::CoreDualWpds,
                                        violation: ViolationKind::UninitRead,
                                        rule_tag: "uninit_array_elem_read".to_string(),
                                        span: *span,
                                        line_override: None,
                                        message: format!(
                                            "Layer A CWE-457: reading uninitialized element of buffer `{var_name}`"
                                        ),
                                    });
                                }
                                let idx_txt = raw[lb + 1..lb + 1 + rb_rel].trim();
                                let idx_val = env.vars.get(idx_txt).cloned().or_else(|| {
                                    eval_str_const_num(idx_txt, env, ctx.macros)
                                        .map(AbstractVal::exact_int)
                                });
                                if let Some(iv) = idx_val {
                                    if let Some(init_k) = existing.init_prefix_len
                                        && is_prim_elem
                                        && iv.num.may.hi >= init_k
                                        && !env.addr_or_cond_assigned.contains(var_name)
                                    {
                                        ctx.findings.push(RawFinding {
                                            layer: AnalysisLayer::CoreDualWpds,
                                            violation: ViolationKind::UninitRead,
                                            rule_tag: "uninit_array_partial_init_read".to_string(),
                                            span: *span,
                                            line_override: None,
                                            message: format!(
                                                "Layer A CWE-457: reading element beyond initialized prefix {init_k} of buffer `{var_name}`"
                                            ),
                                        });
                                    }
                                    let synth_idx = HirExpr::Ident {
                                        name: idx_txt.to_string(),
                                        span: *span,
                                    };
                                    check_index_access(
                                        &existing, &synth, &synth_idx, &iv, *span, env, ctx,
                                    );
                                } else {
                                    check_pointer_deref(&existing, &synth, *span, env, ctx);
                                }
                            } else if raw.contains('*') {
                                check_pointer_deref(&existing, &synth, *span, env, ctx);
                            } else if !env.suppress_uninit
                                && !env.in_conditional_branch
                                && !env.addr_or_cond_assigned.contains(var_name)
                                && !env.written_in_any_branch.contains(var_name)
                                && existing.typestate == Typestate::Uninit
                                && !existing.hir_type.as_ref().is_some_and(|t| t.is_array())
                                && !raw.contains('&')
                                && !ty.as_deref().is_some_and(is_all_caps_c_macro)
                            {
                                ctx.findings.push(RawFinding {
                                    layer: AnalysisLayer::CoreDualWpds,
                                    violation: ViolationKind::UninitRead,
                                    rule_tag: "uninit_read".to_string(),
                                    span: *span,
                                    line_override: None,
                                    message: format!(
                                        "Layer A must-bug: reading uninitialized variable `{var_name}`"
                                    ),
                                });
                            }
                        }
                        return;
                    }
                }
            }
            if ctx.language == "cpp"
                && init.is_none()
                && let Some(raw) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && raw.contains('=')
            {
                if try_exec_cpp_ref_alias_stmt(raw, env) {
                    return;
                }
                if try_exec_cpp_unresolved_ptr_copy_stmt(raw, env) {
                    return;
                }
                if try_exec_cpp_placement_new_decl(raw, env) {
                    return;
                }
                if try_exec_cpp_unresolved_scalar_init(raw, env, ctx) {
                    return;
                }
                if ctx.emit_findings && raw.contains('(') && raw.contains(')') {
                    check_cpp_unresolved_decl_wide_cast(raw, *span, env, ctx);
                    check_cpp_unresolved_decl_call_templates(raw, *span, env, ctx);
                }
            }
            if matches!(ctx.language, "c" | "cpp")
                && let Some(raw) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && let Some((fp_name, target_fn)) = parse_c_fn_ptr_init(raw, ctx.file_fns)
            {
                let mut av = AbstractVal::unknown();
                av.class_name = Some(target_fn);
                env.local_vars.insert(fp_name.clone());
                env.set_var_with_worlds(fp_name, av);
                return;
            }
            // Go `(T, error)` multi-value declaration: `v, err := f(...)` or `v, _ := f(...)`.
            if ctx.language == "go"
                && let Some(init_expr) = init
            {
                if let HirTarget::Destructure(items) = target
                    && items.len() == 2
                {
                    exec_go_tuple_bind(items, init_expr, *span, env, ctx);
                    return;
                }
                if let HirTarget::Ident(_) = target
                    && matches!(init_expr, HirExpr::Call { .. })
                    && ctx
                        .graph_file
                        .source
                        .get(span.start as usize..init_expr.span().start as usize)
                        .is_some_and(|lhs| lhs.contains(','))
                {
                    let items = [target.clone(), HirTarget::Wildcard];
                    exec_go_tuple_bind(&items, init_expr, *span, env, ctx);
                    return;
                }
            }
            let parsed_ty = ty.as_deref().map(|t| {
                let mut pt = normalize_hir_type(ctx.language, parse_type(ctx.language, t));
                // Java/C/C++ C-style array declarator (`String names[] = ...`, `static char dataBuffer[100];`,
                // `char _buf[16] = "fixedcontent12";`): recover bracket length whenever `fixed_array_len()` is missing.
                if pt.fixed_array_len().is_none() {
                    let full_decl = ctx
                        .graph_file
                        .source
                        .get(span.start as usize..span.end as usize)
                        .unwrap_or("");
                    let decl_lhs = full_decl.split('=').next().unwrap_or(full_decl);
                    if decl_lhs.contains('[') && !decl_lhs.contains('(') {
                        let parsed_len = parse_bracket_len_from_src(decl_lhs, env, ctx.macros)
                            .and_then(|n| usize::try_from(n).ok());
                        if pt.array_dims.is_empty() {
                            pt.array_dims.push(parsed_len);
                        } else if parsed_len.is_some() {
                            pt.array_dims[0] = parsed_len;
                        }
                    }
                }
                pt
            });
            let is_cpp_ref_alias = matches!(ctx.language, "c" | "cpp")
                && (parsed_ty.as_ref().is_some_and(|t| t.is_reference)
                    || ty.as_deref().is_some_and(|s| s.contains('&'))
                    || init.as_ref().is_some_and(|init_e| {
                        ctx.graph_file
                            .source
                            .get(span.start as usize..init_e.span().start as usize)
                            .is_some_and(|lhs| lhs.contains('&'))
                    }));
            if is_cpp_ref_alias
                && let Some(HirExpr::Ident { name: src_name, .. }) = init
                && let Some(sv) = env.vars.get_mut(src_name)
                && sv.typestate == Typestate::Uninit
            {
                sv.typestate = Typestate::Unknown;
            }
            let val = if let Some(init_expr) = init {
                let mut v = eval_expr_with_type_hint(init_expr, parsed_ty.as_ref(), env, ctx);
                let init_is_nonnull = !v.maybe_null_lookup
                    && !matches!(v.typestate, Typestate::Null | Typestate::MaybeNull { .. })
                    && !v.hir_type.as_ref().is_some_and(|t| t.is_nullable);
                let init_concrete_cls = if is_cpp_ref_alias {
                    v.class_name.clone()
                } else {
                    None
                };
                apply_decl_type(
                    ctx,
                    parsed_ty.as_ref(),
                    ty.as_deref(),
                    Some(init_expr),
                    &mut v,
                );
                if let Some(cc) = init_concrete_cls {
                    v.class_name = Some(cc);
                }
                if init_is_nonnull && parsed_ty.as_ref().is_some_and(|t| t.is_nullable) {
                    v.checked_nonnull = true;
                }
                // C++ `_33` reference alias (`T &ref = data;`): bind `ref` directly to `data`.
                if is_cpp_ref_alias && let HirExpr::Ident { name: src_name, .. } = init_expr {
                    v.ref_alias_of = Some(src_name.clone());
                } else if let HirExpr::Ident { name: src_name, .. } = init_expr {
                    v.str_source_var = Some(src_name.clone());
                }
                // W2a-strict on declaration init (`int data = atoi(buf);`).
                if matches!(ctx.language, "c" | "cpp")
                    && let Some(ref pty) = parsed_ty
                {
                    maybe_apply_w2a_strict(init_expr, pty, ctx.language, env, &mut v);
                }
                // Rust typed external string-to-integer parse (`let x: u32 = data.parse().unwrap_or(0);`):
                // chained 0-arg method on `FreshExt` string + 1-arg constant numeric fallback into fixed-width int.
                if ctx.language == "rust"
                    && v.num.as_exact().is_none()
                    && let Some(ref pty) = parsed_ty
                    && let Some((t_min, t_max, bits)) = primitive_type_bounds(pty, "rust")
                    && rust_expr_is_ext_str_parse_fallback(init_expr, env)
                {
                    v.parse_witness = true;
                    v.feasible_core = Some(Interval::range(t_min, t_max));
                    v.neg_witness = t_min < 0;
                    v.maybe_zero_fallthrough = t_min <= 0 && t_max >= 0;
                    v.checked_lower_nonneg = t_min >= 0;
                    v.checked_upper = false;
                    v.checked_nonzero = false;
                    if pty.is_signed_int() == Some(true) {
                        v.signed_bits = Some(bits);
                    }
                    v.is_64bit = bits >= 64;
                }
                // C/C++ aggregate brace initialization (`struct c_ctx _clx = { user_input };`, `Payload _pd{user_input};`).
                if matches!(ctx.language, "c" | "cpp") {
                    let cls_n_opt = v
                        .class_name
                        .clone()
                        .or_else(|| ty.as_deref().map(clean_type_name));
                    if !v.list_elems.is_empty()
                        && let Some(ref cls_n) = cls_n_opt
                        && let Some(order) = ctx.summaries.structs.field_order.get(cls_n)
                    {
                        let pairs: Vec<(String, AbstractVal)> = order
                            .iter()
                            .zip(v.list_elems.iter())
                            .map(|(f, el)| (f.clone(), el.clone()))
                            .collect();
                        for (fld, el) in pairs {
                            v.map_entries.insert(format!("@f:{fld}"), Box::new(el));
                        }
                    } else if !v.map_entries.keys().any(|k| k.starts_with("@f:"))
                        && let Some(raw) = ctx
                            .graph_file
                            .source
                            .get(span.start as usize..span.end as usize)
                        && raw.contains('{')
                        && !raw.contains('(')
                    {
                        apply_cpp_direct_or_brace_init(raw, ty.as_deref(), &mut v, env, ctx);
                    }
                }
                // Java finite constant-key map factory (`Map<K, V> m = Map.of("k1", v1, "k2", v2)`):
                // structurally certified by generic `<K, V>` type + even-arity call with all-string-literal keys.
                if ctx.language == "java"
                    && ty
                        .as_deref()
                        .is_some_and(|t| t.contains('<') && t.contains(',') && t.contains('>'))
                    && let HirExpr::Call { args: margs, .. } = init_expr
                    && margs.len() >= 2
                    && margs.len().is_multiple_of(2)
                    && margs.iter().step_by(2).all(|a| {
                        matches!(
                            a.value,
                            HirExpr::Lit {
                                value: HirLiteral::Str(_),
                                ..
                            }
                        )
                    })
                {
                    v.is_finite_const_map = true;
                }
                v
            } else {
                let mut v = make_uninit_decl_val(ctx, parsed_ty.as_ref(), ty.as_deref());
                // ISO C++11 `[unord.map.elem]`: finite pointer-valued map `Map<K, V*> m{{"k1", &a}, ...}`
                // whose `operator[]` with an unconstrained external key default-inserts `nullptr`.
                if ctx.language == "cpp"
                    && let Some(raw_ty) = ty.as_deref()
                    && is_cpp_ptr_valued_map_type(raw_ty)
                    && ctx
                        .graph_file
                        .source
                        .get(span.start as usize..)
                        .and_then(|s| s.split(';').next())
                        .is_some_and(|decl_s| decl_s.contains('{') && decl_s.contains('"'))
                {
                    v.is_finite_const_map = true;
                }
                // Extract symbolic single-element `sizeof(T)` from `char buf[sizeof(T)];` for C++ placement-new checks.
                if matches!(ctx.language, "c" | "cpp")
                    && v.sym_sizeof_type.is_none()
                    && parsed_ty.as_ref().is_some_and(|t| t.is_array())
                    && let Some(raw) = ctx
                        .graph_file
                        .source
                        .get(span.start as usize..span.end as usize)
                    && let Some(sz_ty) = parse_bracket_single_sizeof_type(raw)
                {
                    v.sym_sizeof_type = Some(sz_ty);
                }
                // C++11 uniform brace-initialization (`Payload _pd{user_input};`) or direct
                // constructor initialization (`Payload _pd(x);`, `std::regex _re("^...$");`)
                // initializes the object even when lowered with `init: None`.
                if matches!(ctx.language, "c" | "cpp")
                    && let Some(raw) = ctx
                        .graph_file
                        .source
                        .get(span.start as usize..span.end as usize)
                {
                    let ext_end = if ctx.language == "cpp" {
                        ctx.graph_file
                            .source
                            .get(span.start as usize..)
                            .and_then(|s| s.find(';'))
                            .map(|off| span.start as usize + off)
                            .unwrap_or(span.end as usize)
                            .max(span.end as usize)
                    } else {
                        span.end as usize
                    };
                    let full_raw = ctx
                        .graph_file
                        .source
                        .get(span.start as usize..ext_end)
                        .unwrap_or(raw);
                    let line_start = ctx.graph_file.source[..span.start as usize]
                        .rfind('\n')
                        .map(|p| p + 1)
                        .unwrap_or(0);
                    let decl_with_prefix = ctx
                        .graph_file
                        .source
                        .get(line_start..ext_end)
                        .unwrap_or(full_raw);
                    let decl_is_static_or_extern = decl_with_prefix
                        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                        .filter(|s| !s.is_empty())
                        .take(4)
                        .any(is_c_static_or_extern_kw);
                    if decl_is_static_or_extern || full_raw.contains('=') {
                        v.elements_uninit = false;
                        v.may_be_uninit = false;
                        if v.typestate == Typestate::Uninit {
                            v.typestate = Typestate::Unknown;
                        }
                    }
                    if full_raw.contains('{') || full_raw.contains('(') {
                        v.elements_uninit = false;
                        v.may_be_uninit = false;
                        if v.typestate == Typestate::Uninit {
                            v.typestate = Typestate::Unknown;
                        }
                        if ctx.language == "cpp" {
                            apply_cpp_direct_or_brace_init(
                                full_raw,
                                ty.as_deref(),
                                &mut v,
                                env,
                                ctx,
                            );
                        }
                    } else if ctx.language == "cpp"
                        && parsed_ty.as_ref().is_some_and(|t| {
                            !t.is_pointer()
                                && !t.is_array()
                                && is_string_type_name(t.raw.rsplit("::").next().unwrap_or(&t.raw))
                        })
                    {
                        // ISO C++ `[string.cons]`: default-constructed `std::string` is empty `""`.
                        v.str_val = StringTemplate::Const(String::new());
                    }
                }
                v
            };
            if !ctx.in_top_level
                && let HirTarget::Ident(vname) = target
            {
                let is_static_or_extern = ty
                    .as_deref()
                    .is_some_and(|rt| rt.split_whitespace().any(is_c_static_or_extern_kw));
                if !is_static_or_extern {
                    env.local_vars.insert(vname.clone());
                }
                if !is_receiver_ident(vname) && parsed_ty.as_ref().is_some_and(|t| t.is_nullable) {
                    env.local_nullable_vars.insert(vname.clone());
                }
            }
            bind_target(target, val, *span, env, ctx);
        }
        HirStmt::Assign {
            target,
            op,
            value,
            span,
        } => {
            if ctx.language == "cpp"
                && let Some(raw) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && try_exec_cpp_ref_alias_stmt(raw, env)
            {
                return;
            }
            if ctx.language == "go" && matches!(op, AssignOp::Assign) {
                if let HirTarget::Destructure(items) = target
                    && items.len() == 2
                {
                    exec_go_tuple_bind(items, value, *span, env, ctx);
                    return;
                }
                if let HirTarget::Ident(_) = target
                    && matches!(value, HirExpr::Call { .. })
                    && ctx
                        .graph_file
                        .source
                        .get(span.start as usize..value.span().start as usize)
                        .is_some_and(|lhs| lhs.contains(','))
                {
                    let items = [target.clone(), HirTarget::Wildcard];
                    exec_go_tuple_bind(&items, value, *span, env, ctx);
                    return;
                }
            }
            if ctx.language == "ruby"
                && matches!(op, AssignOp::Assign)
                && let HirTarget::Ident(rhs_t) = target
            {
                let src = ctx.graph_file.source.as_str();
                let st = (span.start as usize).min(src.len());
                let line_start = src[..st].rfind('\n').map(|p| p + 1).unwrap_or(0);
                let line_end = src[st..].find('\n').map(|p| st + p).unwrap_or(src.len());
                if let Some(line) = src.get(line_start..line_end)
                    && let Some((lhs_part, _rhs_part)) = line.split_once('=')
                    && let Some((first_raw, rest_raw)) = lhs_part.split_once(',')
                {
                    let first_id = first_raw.trim();
                    let second_id = rest_raw.trim();
                    if second_id == rhs_t
                        && !first_id.is_empty()
                        && first_id
                            .bytes()
                            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                    {
                        let v0 = eval_expr(value, env, ctx);
                        env.local_vars.insert(first_id.to_string());
                        env.set_var_with_worlds(first_id.to_string(), v0);
                        env.local_vars.insert(rhs_t.clone());
                        env.set_var_with_worlds(rhs_t.clone(), AbstractVal::unknown());
                        return;
                    }
                }
            }
            let before_assign = ctx.findings.len();
            exec_assign(target, *op, value, *span, env, ctx);
            if ctx.language == "ruby"
                && ctx.emit_findings
                && ctx.findings.len() == before_assign
                && let Some(raw_st) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && raw_st.contains('{')
            {
                check_rfc6265_brace_options_src(raw_st, *span, ctx.findings);
            }
        }
        HirStmt::Expr { expr, span } => {
            // JLS §14.10 Java `assert false;` / `assert (const_false);` lowered via `simple_stmt`:
            if ctx.language == "java"
                && ctx.emit_findings
                && !env.in_conditional_branch
                && let Some(raw_stmt) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
            {
                let trimmed = raw_stmt.trim();
                let split_idx = trimmed.find(|c: char| c.is_ascii_whitespace() || c == '(');
                if let Some(idx) = split_idx
                    && is_assert_kw(&trimmed[..idx])
                {
                    let cond_src = trimmed[idx..]
                        .trim_end_matches(';')
                        .split(':')
                        .next()
                        .unwrap_or("")
                        .trim();
                    let cond_clean = cond_src.trim_matches(|c| c == '(' || c == ')').trim();
                    let is_const_false = eval_cond_static(expr, env, ctx) == Some(false)
                        || cond_clean.parse::<bool>() == Ok(false)
                        || env
                            .vars
                            .get(cond_clean)
                            .is_some_and(|v| v.num.as_exact() == Some(0));
                    if is_const_false {
                        ctx.findings.push(RawFinding {
                            layer: AnalysisLayer::CoreDualWpds,
                            violation: ViolationKind::ReachableAssert,
                            rule_tag: "reachable_assert_zero".to_string(),
                            span: *span,
                            line_override: None,
                            message: "Layer A CWE-617: unconditionally reachable assert false"
                                .to_string(),
                        });
                        return;
                    }
                }
            }
            if ctx.language == "cpp"
                && let Some(raw) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && (try_exec_cpp_ref_alias_stmt(raw, env)
                    || try_exec_cpp_brace_decl_stmt(raw, env, ctx))
            {
                return;
            }
            if matches!(ctx.language, "c" | "cpp")
                && let Some(raw) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && let Some((fp_name, target_fn)) = parse_c_fn_ptr_init(raw, ctx.file_fns)
            {
                let mut av = AbstractVal::unknown();
                av.class_name = Some(target_fn);
                env.local_vars.insert(fp_name.clone());
                env.set_var_with_worlds(fp_name, av);
                return;
            }
            // Python augmented assignment `x += rhs` lowers the RHS `starred_expressions` as `HirStmt::Expr`:
            // recover the LHS target immediately preceding `+=` (including `x += (\n rhs \n)`).
            if ctx.language == "python"
                && !matches!(expr, HirExpr::AssignExpr { .. })
                && let Some(src_prefix) = ctx.graph_file.source.get(..span.start as usize)
                && let Some(lhs_raw) = src_prefix
                    .trim_end()
                    .trim_end_matches('(')
                    .trim_end()
                    .strip_suffix("+=")
            {
                let lhs_var = lhs_raw.rsplit('\n').next().unwrap_or(lhs_raw).trim();
                if !lhs_var.is_empty()
                    && lhs_var
                        .bytes()
                        .next()
                        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
                    && lhs_var
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    let target = HirTarget::Ident(lhs_var.to_string());
                    exec_assign(&target, AssignOp::AddAssign, expr, *span, env, ctx);
                    return;
                }
            }
            if let HirExpr::Call {
                callee,
                args,
                is_new,
                optional,
                span,
            } = expr
            {
                let _ = eval_call(
                    CallParts {
                        callee,
                        args,
                        is_new: *is_new,
                        optional: *optional,
                        is_void_stmt: true,
                        span: *span,
                    },
                    None,
                    env,
                    ctx,
                );
            } else {
                if ctx.language == "ruby"
                    && let HirExpr::Ident { name, .. } = expr
                    && name.contains('\n')
                    && ctx.expr_depth < MAX_EXPR_DEPTH / 2
                    && try_exec_ruby_compound_ident(name, *span, env, ctx)
                {
                    return;
                }
                if matches!(ctx.language, "php" | "php_only")
                    && let Some((php_iv, elem_val)) =
                        eval_php_foreach_source(expr.span(), None, env, ctx)
                {
                    let bare = php_iv.trim_start_matches('$');
                    env.vars.insert(bare.to_string(), elem_val.clone());
                    env.vars.insert(format!("${bare}"), elem_val);
                }
                let before_expr = ctx.findings.len();
                let _ = eval_expr(expr, env, ctx);
                if ctx.language == "ruby"
                    && ctx.emit_findings
                    && ctx.findings.len() == before_expr
                    && let Some(raw_st) = ctx
                        .graph_file
                        .source
                        .get(span.start as usize..span.end as usize)
                    && raw_st.contains('=')
                    && raw_st.contains('{')
                {
                    check_rfc6265_brace_options_src(raw_st, *span, ctx.findings);
                }
            }
        }
        HirStmt::If {
            cond,
            then_body,
            else_body,
            span,
        } => {
            exec_if_with_conts(cond, then_body, else_body, *span, conts, env, ctx);
        }
        HirStmt::Switch {
            scrutinee,
            arms,
            default,
            ..
        } => {
            exec_switch(scrutinee, arms, default, env, ctx);
        }
        HirStmt::Loop {
            init,
            cond,
            update,
            iter_var,
            iter_expr,
            body,
            is_do_while,
            span,
            ..
        } => {
            exec_loop(
                LoopParts {
                    init: init.as_deref(),
                    cond: cond.as_ref(),
                    update: update.as_deref(),
                    iter_var: iter_var.as_ref(),
                    iter_expr: iter_expr.as_ref(),
                    body,
                    is_do_while: *is_do_while,
                    stmt_span: *span,
                },
                env,
                ctx,
            );
        }
        HirStmt::Try {
            resources,
            body,
            catches,
            finally,
            ..
        } => {
            exec_stmts(resources, env, ctx);
            let pre_body = env.clone();
            env.in_try_depth += 1;
            exec_stmts(body, env, ctx);
            env.in_try_depth = env.in_try_depth.saturating_sub(1);
            let mut all_catches_exit = !catches.is_empty();
            for c in catches {
                let mut c_env = pre_body.clone();
                if let Some(ref vname) = c.var_name {
                    c_env.vars.insert(vname.clone(), AbstractVal::unknown());
                }
                exec_stmts(&c.body, &mut c_env, ctx);
                if c_env.reachable {
                    all_catches_exit = false;
                }
                *env = env.join(&c_env);
            }
            // Pure-spec exception-raising validation guard:
            // `try { parse/validate(data); } catch (...) { return/throw; }` — if every `catch` exits
            // and the compact `try` block invoked an opaque validator/parser on an external variable
            // without throwing, reaching code AFTER `try/catch` proves validation succeeded!
            // Constructor calls `obj = new T(data)` with zero subsequent field/method inspections
            // in any dominating `If` guard narrow ONLY `NEWLINE | SPACE`, keeping `SLASH` for CWE-601.
            if all_catches_exit && env.reachable && body.len() <= 3 {
                let mut opaque_validated = BTreeSet::new();
                let mut ctor_narrowed = BTreeSet::new();
                collect_try_validated_vars(
                    body,
                    conts,
                    env,
                    &mut opaque_validated,
                    &mut ctor_narrowed,
                );
                for vk in opaque_validated {
                    mark_var_and_aliases_opaque(&vk, env);
                }
                let ctor_mask = CharSet::ALL.difference(CharSet::NEWLINE.union(CharSet::SPACE));
                for vk in ctor_narrowed {
                    narrow_var_and_aliases_charset(&vk, ctor_mask, env);
                }
            }
            if !finally.is_empty() {
                exec_stmts(finally, env, ctx);
            }
        }
        HirStmt::ScopedResource {
            resources, body, ..
        } => {
            exec_stmts(resources, env, ctx);
            exec_stmts(body, env, ctx);
        }
        HirStmt::Defer { body, .. } => {
            exec_stmts(body, env, ctx);
        }
        HirStmt::Block { stmts: body, span } => {
            if ctx.language == "cpp"
                && ctx.in_top_level
                && let Some(pre) = ctx
                    .graph_file
                    .source
                    .get((span.start as usize).saturating_sub(256)..span.start as usize)
                && let Some(rp_trim) = pre.trim_end().strip_suffix(')')
                && let Some(lp) = rp_trim.rfind('(')
                && rp_trim[lp + 1..].contains("::")
            {
                let mut fn_env = env.clone();
                let mut bound_any = false;
                for (idx, part) in split_top_level_commas(&rp_trim[lp + 1..])
                    .into_iter()
                    .enumerate()
                {
                    let before_eq = part.split('=').next().unwrap_or(part).trim();
                    if before_eq.is_empty() || before_eq == "..." {
                        continue;
                    }
                    let pname = before_eq
                        .rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                        .find(|t| !t.is_empty())
                        .unwrap_or("");
                    if pname.is_empty()
                        || !pname
                            .bytes()
                            .next()
                            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
                    {
                        continue;
                    }
                    let ty_str = before_eq.strip_suffix(pname).unwrap_or(before_eq).trim();
                    if ty_str.is_empty() {
                        continue;
                    }
                    let parsed = normalize_hir_type(ctx.language, parse_type(ctx.language, ty_str));
                    let mut av = AbstractVal::entry_param(Some(parsed));
                    av.param_tag = Some(idx);
                    fn_env.vars.insert(pname.to_string(), av);
                    bound_any = true;
                }
                if bound_any {
                    let prev_top = ctx.in_top_level;
                    ctx.in_top_level = false;
                    exec_stmts_with_conts(body, conts, &mut fn_env, ctx);
                    ctx.in_top_level = prev_top;
                    return;
                }
            }
            exec_stmts_with_conts(body, conts, env, ctx);
        }
        HirStmt::Spawn { expr, .. } => {
            let _ = eval_expr(expr, env, ctx);
        }
        HirStmt::Label { stmt: inner, .. } => {
            if let Some(s) = inner {
                exec_stmt_with_conts(s, conts, env, ctx);
            }
        }
        HirStmt::Break { .. } => {
            env.break_exit_vars = Some(match env.break_exit_vars.take() {
                Some(prev) => crate::domain::join_var_maps(&prev, &env.vars),
                None => env.vars.clone(),
            });
            env.reachable = false;
        }
        HirStmt::Goto { .. } | HirStmt::Continue { .. } => {
            env.reachable = false;
        }
        HirStmt::Return { value, span } => {
            if let Some(expr) = value {
                if let HirExpr::Ident { name, .. } = expr
                    && let Some(v) = env.vars.get_mut(name)
                {
                    v.heap_escaped = true;
                    v.stored_to_escape = true;
                }
                let v = eval_expr(expr, env, ctx);
                if let Some(aid) = v.alloc_id {
                    mark_alloc_escaped(aid, env);
                    mark_alloc_stored_to_escape(aid, env);
                }
                if ctx.emit_findings {
                    check_http_header_template(&v.str_val, *span, ctx.findings);
                }
                if let Some(rvs) = ctx.return_vals.as_deref_mut() {
                    rvs.push(v);
                }
            }
            if ctx.emit_findings
                && matches!(ctx.language, "c" | "cpp")
                && !env.suppress_uninit
                && !is_std_program_entry(ctx.fn_name)
            {
                check_c_early_return_leaks(env, value.as_ref(), *span, ctx.findings);
            }
            env.reachable = false;
        }
        HirStmt::Throw { value, .. } => {
            if let Some(expr) = value {
                // Constructing an exception to throw (`raise ValueError(msg)` / `throw Error(msg)`)
                // formats a diagnostic message, never executes a shell/SQL/HTML/LDAP/XPath sink.
                // Evaluate callee and argument expressions directly so inner defects/nested sinks
                // are still checked without firing CSMI template breakouts on the exception ctor.
                match expr {
                    HirExpr::Call { callee, args, .. } => {
                        let _ = eval_expr(callee, env, ctx);
                        for a in args {
                            let _ = eval_expr(&a.value, env, ctx);
                        }
                    }
                    _ => {
                        let _ = eval_expr(expr, env, ctx);
                    }
                }
            }
            env.reachable = false;
        }
        HirStmt::LocalFn(local_fn) => {
            if ctx.expr_depth < MAX_EXPR_DEPTH / 2 {
                let mut inner_env = env.clone();
                // Captured outer variables initialized to `null` (e.g. `let sub = null; onEvent(() => sub.retry)`)
                // may be assigned before the callback executes asynchronously.
                for v in inner_env.vars.values_mut() {
                    if v.typestate == Typestate::Null {
                        v.typestate = Typestate::Unknown;
                    }
                }
                inner_env.reachable = true;
                inner_env.guard_worlds.clear();
                inner_env.local_vars.clear();
                inner_env.ref_params.clear();
                inner_env.local_nullable_vars.clear();
                inner_env.derefed_before_null_check.clear();
                inner_env.go_err_pairs.clear();
                inner_env.go_err_active_nonnull.clear();
                for p in &local_fn.params {
                    let ty = p.parsed_type(ctx.language);
                    if !is_receiver_ident(&p.name) && ty.as_ref().is_some_and(|t| t.is_nullable) {
                        inner_env.local_nullable_vars.insert(p.name.clone());
                    }
                    inner_env
                        .vars
                        .insert(p.name.clone(), AbstractVal::entry_param(ty));
                }
                let mut ret_vals = Vec::new();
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
                        in_repr_or_str: is_py_repr_or_str(&local_fn.name),
                        fn_name: &local_fn.name,
                        fmt_witnesses: ctx.fmt_witnesses,
                        file_fns: ctx.file_fns,
                        external_imports: ctx.external_imports,
                        import_map: ctx.import_map,
                        contracts: ctx.contracts,
                        expr_depth: ctx.expr_depth + 1,
                    };
                    exec_stmts(&local_fn.body, &mut inner_env, &mut sub_ctx);
                    if sub_ctx
                        .return_vals
                        .as_deref()
                        .is_some_and(|rvs| rvs.is_empty())
                        && local_fn.params.len() <= 1
                        && matches!(ctx.language, "ruby" | "rust")
                        && let Some(HirStmt::Expr { expr: tail, .. }) = local_fn.body.last()
                    {
                        sub_ctx.emit_findings = false;
                        let tv = eval_expr(tail, &mut inner_env, &mut sub_ctx);
                        if let Some(rvs) = sub_ctx.return_vals.as_deref_mut() {
                            rvs.push(tv);
                        }
                    }
                }
                if local_fn.params.len() <= 1 && !ret_vals.is_empty() && !local_fn.name.is_empty() {
                    let mut joined = ret_vals[0].clone();
                    for rv in &ret_vals[1..] {
                        joined = joined.join(rv);
                    }
                    let mut fn_val = AbstractVal::unknown();
                    let key = if local_fn.params.is_empty() {
                        "@c"
                    } else {
                        "@c1"
                    };
                    fn_val.map_entries.insert(key.to_string(), Box::new(joined));
                    env.vars.insert(local_fn.name.clone(), fn_val);
                }
            }
        }
    }
}

/// Round 7 Go `(T, error)` multi-value bind (`v, err := f()` / `v, _ := f()`).
fn exec_go_tuple_bind(
    items: &[HirTarget],
    rhs: &HirExpr,
    span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    let rhs_val = eval_expr(rhs, env, ctx);
    let HirExpr::Call { callee, .. } = rhs else {
        // Comma-ok map/type assertion (`v, ok := m[k]`) — NEVER treat as `(T, error)`!
        for item in items {
            bind_target(item, AbstractVal::unknown(), span, env, ctx);
        }
        return;
    };
    let callee_name = match callee.as_ref() {
        HirExpr::Ident { name, .. } => Some(name.as_str()),
        HirExpr::Field { field, .. } => Some(field.as_str()),
        _ => None,
    };
    let val_var = match &items[0] {
        HirTarget::Ident(n) if n != "_" => Some(n.clone()),
        _ => None,
    };
    let err_is_blank = matches!(&items[1], HirTarget::Wildcard)
        || matches!(&items[1], HirTarget::Ident(n) if n == "_");
    let err_var = match &items[1] {
        HirTarget::Ident(n) if n != "_" => Some(n.clone()),
        _ => None,
    };

    // Go multi-value calls lower `return a, err` as a Comma whose last value is `err` (often `nil`).
    // Never seed the 1st return slot `v0` from the `err` slot's `Typestate::Null`!
    let mut v0 = AbstractVal::unknown();
    let sum_opt = callee_name.and_then(|cname| {
        ctx.summaries
            .lookup_in_file(ctx.graph_file.file_id, None, cname)
    });
    if sum_opt.is_none() && rhs_val.str_val.is_sql_ldap_xpath_raw() {
        v0.str_val = rhs_val.str_val;
        v0.is_local_fresh_ext = rhs_val.is_local_fresh_ext;
    }
    // Go `(int/int64, error)` external radix/string integer parse (`strconv.ParseInt(s, 10, 32)`, `strconv.Atoi(s)`):
    // 3-arg `(non_const_ext_str, radix, bitSize)` or 1-arg `(fresh_ext_str)` external tuple call.
    if sum_opt.is_none()
        && let HirExpr::Call {
            callee: _, args, ..
        } = rhs
    {
        if args.len() == 3 {
            let a0 = eval_expr(&args[0].value, env, ctx);
            let radix_ok = eval_pure_const_num(&args[1].value, env, ctx.macros, "go")
                .is_some_and(|r| r == 0 || (2..=36).contains(&r));
            let bits_opt = eval_pure_const_num(&args[2].value, env, ctx.macros, "go")
                .and_then(|b| matches!(b, 8 | 16 | 32 | 64).then_some(b as u8));
            if radix_ok
                && let Some(bits) = bits_opt
                && a0.str_val.as_const().is_none()
                && a0.str_val.provenance().is_external()
            {
                let (t_min, t_max) = match bits {
                    8 => (i8::MIN as i128, i8::MAX as i128),
                    16 => (i16::MIN as i128, i16::MAX as i128),
                    64 => (i64::MIN as i128, i64::MAX as i128),
                    _ => (i32::MIN as i128, i32::MAX as i128),
                };
                v0.parse_witness = true;
                v0.feasible_core = Some(Interval::range(t_min, t_max));
                v0.signed_bits = Some(64);
                v0.is_64bit = true;
                v0.neg_witness = true;
                v0.maybe_zero_fallthrough = true;
                v0.checked_lower_nonneg = false;
                v0.checked_upper = false;
                v0.checked_nonzero = false;
            }
        } else if args.len() == 1 {
            let a0 = eval_expr(&args[0].value, env, ctx);
            if a0.str_val.as_const().is_none()
                && a0.str_val.is_sql_ldap_xpath_raw()
                && !a0.str_val.passed_opaque_call()
            {
                v0.parse_witness = true;
                v0.feasible_core = Some(Interval::range(i32::MIN as i128, i32::MAX as i128));
                v0.neg_witness = true;
                v0.maybe_zero_fallthrough = true;
                v0.checked_lower_nonneg = false;
                v0.checked_upper = false;
                v0.checked_nonzero = false;
            }
        }
    }
    let is_non_error_tuple = sum_opt.is_some_and(|s| s.go_second_return_is_error == Some(false));
    let is_non_ptr_first = sum_opt.is_some_and(|s| s.go_first_return_is_ptr == Some(false));

    if err_is_blank
        && !is_non_error_tuple
        && !is_non_ptr_first
        && sum_opt.is_some_and(|s| s.go_can_return_nil_with_err)
    {
        v0.go_err_maybe_nil_ptr = true;
    }

    v0.err_checked_args = rhs_val.err_checked_args.clone();
    let mut v1 = AbstractVal::unknown();
    v1.err_checked_args = rhs_val.err_checked_args;
    bind_target(&items[0], v0, span, env, ctx);
    bind_target(&items[1], v1, span, env, ctx);

    if !is_non_error_tuple
        && !is_non_ptr_first
        && let (Some(vv), Some(ev)) = (val_var, err_var)
    {
        env.go_err_pairs.insert(ev, vv);
    }
}

fn bind_target(
    target: &HirTarget,
    val: AbstractVal,
    span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    match target {
        HirTarget::Ident(raw_name) => {
            let clean_rust_name;
            let name: &str = if ctx.language == "rust" && raw_name.contains(char::is_whitespace) {
                clean_rust_name = raw_name
                    .split_whitespace()
                    .last()
                    .unwrap_or(raw_name)
                    .to_string();
                &clean_rust_name
            } else {
                raw_name.as_str()
            };
            if ctx.language == "python" && name.contains(',') {
                let first_id = name
                    .split(',')
                    .next()
                    .unwrap_or("")
                    .trim()
                    .trim_start_matches(['(', '['])
                    .trim();
                if !first_id.is_empty()
                    && first_id
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    env.local_vars.insert(first_id.to_string());
                    env.set_var_with_worlds(first_id.to_string(), val.clone());
                }
            }
            env.clear_derefs_for(name);
            let mut val = val;
            if val.num.may.lo >= 0 {
                val.neg_witness = false;
            }
            // C++ `_33` reference alias (`T &ref = data;`): preserve alias binding and propagate writes!
            let alias_target = env
                .vars
                .get(name)
                .and_then(|prev| prev.ref_alias_of.clone());
            if let Some(ref target_var) = alias_target {
                val.ref_alias_of = Some(target_var.clone());
                let mut target_val = val.clone();
                target_val.ref_alias_of = None;
                env.set_var_with_worlds(target_var.clone(), target_val);
            }
            if matches!(ctx.language, "c" | "cpp") {
                clear_points_to_uninit_for(name, env);
            }
            if val.alloc_id.is_none()
                && matches!(
                    val.typestate,
                    Typestate::Live {
                        cap_elems: Some(_),
                        ..
                    }
                )
            {
                val.alloc_id = Some(env.fresh_alloc_id());
            }
            // Assigning a heap allocation to a C++ reference parameter (`int * &data`)
            // or a non-local/file-scope global variable escapes ownership from the function!
            if matches!(ctx.language, "c" | "cpp")
                && !ctx.in_top_level
                && (env.ref_params.contains(name) || !env.local_vars.contains(name))
            {
                if let Some(aid) = val.alloc_id {
                    mark_alloc_escaped(aid, env);
                    mark_alloc_stored_to_escape(aid, env);
                }
                val.heap_escaped = true;
                val.stored_to_escape = true;
            }
            if ctx.emit_findings
                && matches!(ctx.language, "c" | "cpp")
                && !env.in_conditional_branch
                && env.local_vars.contains(name)
                && !env.ref_params.contains(name)
                && let Some(prev) = env.vars.get(name)
                && prev.is_heap_alloc
                && (!prev.heap_escaped
                    || (!prev.stored_to_escape && env.fn_freed_vars.contains(name)))
                && matches!(
                    prev.typestate,
                    Typestate::Live { .. }
                        | Typestate::MaybeNull {
                            from_malloc: true,
                            ..
                        }
                )
                && prev.alloc_id != val.alloc_id
            {
                let aliased = prev.alloc_id.is_some_and(|aid| {
                    env.vars
                        .iter()
                        .any(|(k, v)| k != name && v.alloc_id == Some(aid))
                });
                if !aliased {
                    ctx.findings.push(RawFinding {
                        layer: AnalysisLayer::CoreDualWpds,
                        violation: ViolationKind::MemoryLeak,
                        rule_tag: "mem_leak_overwrite".to_string(),
                        span,
                        line_override: None,
                        message: format!(
                            "Layer A CWE-401: overwriting unfreed local heap allocation `{name}` leaks memory"
                        ),
                    });
                }
            }
            env.set_var_with_worlds(name.to_string(), val);
        }
        HirTarget::Field { base, field } => {
            if matches!(ctx.language, "c" | "cpp")
                && let Some(root_name) = root_ident_of_expr(base)
                && let Some(av) = env.vars.get_mut(root_name)
                && (!av.is_pointer || matches!(base.as_ref(), HirExpr::Index { .. }))
            {
                av.elements_uninit = false;
                av.uninit_struct_fields.remove(field);
            }
            let base_val = eval_expr(base, env, ctx);
            if ctx.emit_findings {
                check_pointer_deref(&base_val, base, span, env, ctx);
                if matches!(ctx.language, "c" | "cpp") {
                    check_c_struct_cast_small_buf(&base_val, field, span, ctx);
                }
                if !matches!(ctx.language, "c" | "cpp" | "php" | "php_only") {
                    check_sql_template_breakout(&val.str_val, span, ctx.findings);
                    check_ldap_filter_breakout(&val.str_val, span, ctx.findings);
                }
            }
            if let Some(aid) = val.alloc_id {
                mark_alloc_escaped(aid, env);
                mark_alloc_stored_to_escape(aid, env);
            }
            if let Some(k) = expr_key(base) {
                let fk = format!("{k}.{field}");
                env.clear_derefs_for(&fk);
                env.set_var_with_worlds(fk, val.clone());
                if matches!(ctx.language, "c" | "cpp")
                    && let Some(bv) = env.vars.get_mut(&k)
                {
                    let is_union = bv.hir_type.as_ref().is_some_and(|t| {
                        has_union_word(&t.raw)
                            || ctx
                                .summaries
                                .structs
                                .union_types
                                .contains(&clean_type_name(&t.raw))
                    }) || bv.class_name.as_deref().is_some_and(|cn| {
                        has_union_word(cn) || ctx.summaries.structs.union_types.contains(cn)
                    });
                    if is_union {
                        bv.union_last = Some(Box::new(val));
                    }
                }
            }
        }
        HirTarget::Index { base, index } => {
            let mut idx_val = eval_expr(index, env, ctx);
            if matches!(ctx.language, "c" | "cpp")
                && let Some(root_name) = root_ident_of_expr(base)
                && let Some(bv) = env.vars.get_mut(root_name)
            {
                bv.elements_uninit = false;
            }
            let is_nul_val = val.num.as_exact() == Some(0)
                || val.str_val.as_const() == Some("\0")
                || val.str_val.as_const() == Some("\\0");
            if matches!(ctx.language, "c" | "cpp")
                && is_nul_val
                && let HirExpr::Ident { name, .. } = base.as_ref()
                && env.vars.get(name).is_some_and(|v| {
                    v.hir_type
                        .as_ref()
                        .is_some_and(|t| t.is_array() && t.kind == HirTypeKind::Char)
                })
            {
                if env.c_filled_char_bufs.contains(name)
                    || matches!(index.as_ref(), HirExpr::Call { .. })
                {
                    // C NUL-termination at read/span-length index (`buf[recvResult] = '\0'`, `buf[strcspn(...)] = '\0'`):
                    // upper-bounded by the buffer capacity and non-negative for length/span calls.
                    idx_val.checked_upper = true;
                    if matches!(index.as_ref(), HirExpr::Call { .. }) {
                        idx_val.checked_lower_nonneg = true;
                    }
                }
                if let Some(k) = idx_val.num.as_exact()
                    && k >= 0
                    && let Some(v) = env.vars.get_mut(name)
                {
                    v.missing_nul_term = false;
                    if v.known_str_len.is_some_and(|prev| k <= prev) {
                        v.known_str_len = Some(k);
                    }
                    if v.max_str_len_feasible.is_some_and(|prev| k <= prev) {
                        v.max_str_len_feasible = Some(k);
                    }
                } else if let Some(v) = env.vars.get_mut(name) {
                    v.missing_nul_term = false;
                }
                env.c_filled_char_bufs.insert(name.clone());
            }
            if matches!(ctx.language, "php" | "php_only")
                && matches!(index.as_ref(), HirExpr::Raw { text, .. } if text.trim().is_empty())
                && let Some(base_k) = expr_key(base)
            {
                let entry = env.vars.entry(base_k).or_default();
                let next_idx = entry.list_elems.len();
                entry
                    .map_entries
                    .insert(next_idx.to_string(), Box::new(val.clone()));
                entry.list_elems.push(val);
                return;
            }
            if !matches!(ctx.language, "c" | "cpp")
                && let Some(key_str) = idx_val.str_val.as_const()
            {
                if ctx.emit_findings {
                    if !env.host_allowlist_guarded && val.str_val.is_direct_raw() {
                        check_http_header_key_value(key_str, &val, span, ctx.findings);
                    }
                    if is_rfc6265_set_cookie_key(key_str) {
                        check_rfc6265_cookie_template(&val.str_val, false, span, ctx.findings);
                    }
                    if !val.map_entries.is_empty() {
                        check_rfc6265_cookie_map(&val, span, ctx.findings);
                    } else if matches!(ctx.language, "ruby" | "javascript" | "typescript" | "go")
                        && let Some(raw_st) = ctx
                            .graph_file
                            .source
                            .get(span.start as usize..span.end as usize)
                        && raw_st.contains('{')
                    {
                        check_rfc6265_brace_options_src(raw_st, span, ctx.findings);
                    }
                }
                if let Some(base_k) = expr_key(base) {
                    let entry = env.vars.entry(base_k).or_default();
                    entry.map_entries.insert(key_str.to_string(), Box::new(val));
                    return;
                }
            } else if !matches!(ctx.language, "c" | "cpp")
                && ctx.emit_findings
                && !val.map_entries.is_empty()
            {
                check_rfc6265_cookie_map(&val, span, ctx.findings);
            } else if matches!(ctx.language, "ruby" | "javascript" | "typescript" | "go")
                && ctx.emit_findings
                && val.map_entries.is_empty()
                && let Some(raw_st) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && raw_st.contains('{')
            {
                check_rfc6265_brace_options_src(raw_st, span, ctx.findings);
            } else if matches!(ctx.language, "php" | "php_only")
                && let Some(idx_n) = idx_val.num.as_exact()
                && (0..=64).contains(&idx_n)
                && let Some(base_k) = expr_key(base)
            {
                let entry = env.vars.entry(base_k).or_default();
                entry.map_entries.insert(idx_n.to_string(), Box::new(val));
                return;
            }
            // C/C++ constant-index pointer-array element tracking (`_parts[0] = malloc(...); _parts[1] = _parts[0];`)
            // for small constant-bound loop aliased-array double-free detection (`CWE-415`).
            if matches!(ctx.language, "c" | "cpp")
                && let HirExpr::Ident { name: arr_name, .. } = base.as_ref()
                && let Some(idx_n) = idx_val.num.as_exact()
                && (0..=7).contains(&idx_n)
                && let Some(arr_v) = env.vars.get_mut(arr_name)
            {
                let mut stored_el = val.clone();
                stored_el.from_calloc_unchecked = false;
                arr_v
                    .map_entries
                    .insert(idx_n.to_string(), Box::new(stored_el));
            }
            let base_val = eval_expr(base, env, ctx);
            if let Some(aid) = val.alloc_id {
                mark_alloc_escaped(aid, env);
                mark_alloc_stored_to_escape(aid, env);
            }
            if ctx.emit_findings {
                check_index_access(&base_val, base, index, &idx_val, span, env, ctx);
            }
        }
        HirTarget::Destructure(items) => {
            if matches!(ctx.language, "javascript" | "typescript")
                && ctx.emit_findings
                && !items.is_empty()
            {
                check_maybe_null_lookup_deref(
                    &val,
                    Span::new(span.end, span.end),
                    span,
                    false,
                    ctx,
                );
            }
            for (i, item) in items.iter().enumerate() {
                let item_val = if let Some(el) = val.list_elems.get(i) {
                    el.clone()
                } else if i == 0 && val.str_val.provenance().is_external() {
                    val.clone()
                } else {
                    AbstractVal::unknown()
                };
                bind_target(item, item_val, span, env, ctx);
            }
        }
        HirTarget::Wildcard => {
            if ctx.language == "python"
                && val.str_val.provenance().is_external()
                && let Some(raw) = ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                && let Some((lhs, _)) = raw.split_once('=')
                && lhs.contains(',')
            {
                let first_id = lhs
                    .split(',')
                    .next()
                    .unwrap_or("")
                    .trim()
                    .trim_start_matches(['(', '['])
                    .trim();
                if !first_id.is_empty()
                    && first_id
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    env.local_vars.insert(first_id.to_string());
                    env.set_var_with_worlds(first_id.to_string(), val);
                }
            }
        }
    }
}

fn has_union_word(raw: &str) -> bool {
    let lower = raw.to_ascii_lowercase();
    lower
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(is_c_union_kw)
}

pub(super) fn exec_assign(
    target: &HirTarget,
    op: AssignOp,
    value: &HirExpr,
    span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    if matches!(ctx.language, "php" | "php_only")
        && matches!(op, AssignOp::Assign)
        && let Some(raw) = ctx
            .graph_file
            .source
            .get(span.start as usize..span.end as usize)
        && let Some((lhs_part, _)) = raw.split_once('=')
        && let Some(arr_name) = lhs_part.trim().strip_suffix("[]")
    {
        let arr_key = arr_name.trim().trim_start_matches('$').to_string();
        let rhs = eval_expr(value, env, ctx);
        let entry = env.vars.entry(arr_key).or_default();
        let next_idx = entry.list_elems.len();
        entry
            .map_entries
            .insert(next_idx.to_string(), Box::new(rhs.clone()));
        entry.list_elems.push(rhs);
        return;
    }
    if matches!(target, HirTarget::Wildcard) && matches!(ctx.language, "c" | "cpp") {
        let rhs = eval_expr(value, env, ctx);
        if let Some(aid) = rhs.alloc_id {
            mark_alloc_escaped(aid, env);
        }
        if let Some(raw) = ctx
            .graph_file
            .source
            .get(span.start as usize..span.end as usize)
            && let Some(eq_pos) = raw.find('=')
        {
            let lhs = raw[..eq_pos].trim();
            if let Some(inner_deref) = lhs.strip_prefix('*') {
                let inner_deref = inner_deref.trim();
                let inner_clean = inner_deref
                    .strip_prefix('(')
                    .and_then(|s| s.strip_suffix(')'))
                    .unwrap_or(inner_deref)
                    .trim();
                if let Some((ptr_name, off_iv)) =
                    parse_simple_ptr_arith(inner_clean, env, ctx.macros)
                    && let Some(mut pv) = env.vars.get(&ptr_name).cloned()
                {
                    if let Typestate::Live {
                        cap_bytes,
                        cap_elems,
                        elem_size,
                        is_stack,
                        pointee_var,
                        offset_elems,
                    } = pv.typestate
                    {
                        pv.typestate = Typestate::Live {
                            cap_bytes,
                            cap_elems,
                            elem_size,
                            is_stack,
                            pointee_var: pointee_var.clone(),
                            offset_elems: offset_elems.add_iv(off_iv),
                        };
                        if off_iv.as_exact() == Some(0)
                            && let Some(ref tv) = pointee_var
                        {
                            clear_points_to_uninit_for(tv, env);
                            env.set_var_with_worlds(tv.clone(), rhs);
                        }
                    }
                    if let Some(ref ut) = pv.points_to_uninit.clone() {
                        clear_points_to_uninit_for(ut, env);
                    }
                    pv.points_to_uninit = None;
                    let synth = HirExpr::Ident {
                        name: ptr_name,
                        span,
                    };
                    if ctx.emit_findings {
                        check_pointer_deref(&pv, &synth, span, env, ctx);
                    }
                }
            }
        }
        return;
    }
    if let HirTarget::Ident(raw_name) = target {
        let deref_inner = raw_name.strip_prefix('*').map(str::trim).or_else(|| {
            if matches!(ctx.language, "c" | "cpp")
                && ctx
                    .graph_file
                    .source
                    .get(span.start as usize..span.end as usize)
                    .is_some_and(|s| s.trim_start().starts_with('*'))
            {
                Some(raw_name.as_str())
            } else {
                None
            }
        });
        if let Some(inner) = deref_inner {
            let rhs = eval_expr(value, env, ctx);
            if let Some(aid) = rhs.alloc_id {
                mark_alloc_escaped(aid, env);
            }
            if let Some(mut pv) = env.vars.get(inner).cloned() {
                if let Some(ref ut) = pv.points_to_uninit.clone() {
                    clear_points_to_uninit_for(ut, env);
                }
                pv.points_to_uninit = None;
                let synthetic = HirExpr::Ident {
                    name: inner.to_string(),
                    span,
                };
                if ctx.emit_findings {
                    check_pointer_deref(&pv, &synthetic, span, env, ctx);
                }
                if let Typestate::Live {
                    pointee_var: Some(ref target_var),
                    ..
                } = pv.typestate
                {
                    env.set_var_with_worlds(target_var.clone(), rhs);
                }
            }
            return;
        }
    }

    let existing_ty = match target {
        HirTarget::Ident(name) => env.vars.get(name).and_then(|v| v.hir_type.clone()),
        HirTarget::Field { base, field } => expr_key(base).and_then(|k| {
            env.vars
                .get(&format!("{k}.{field}"))
                .and_then(|v| v.hir_type.clone())
        }),
        _ => None,
    };

    let mut rhs = eval_expr_with_type_hint(value, existing_ty.as_ref(), env, ctx);

    if matches!(op, AssignOp::Assign)
        && let HirExpr::Binary {
            op: BinOp::Mul,
            left,
            right,
            ..
        } = value
        && let (Some(a), Some(b)) = (expr_key(left), expr_key(right))
    {
        rhs.from_mul_pair = Some((a, b));
    }

    let rhs_is_nonnull_assign = !rhs.maybe_null_lookup
        && !matches!(rhs.typestate, Typestate::Null | Typestate::MaybeNull { .. })
        && !rhs.hir_type.as_ref().is_some_and(|t| t.is_nullable);
    if let Some(ref ty) = existing_ty {
        apply_decl_type(ctx, Some(ty), Some(&ty.raw), Some(value), &mut rhs);
        if rhs_is_nonnull_assign && ty.is_nullable {
            rhs.checked_nonnull = true;
        }
        // Round 9 W1 (`String -> try/catch -> Primitive`) & W2a-strict (`char buf[N] -> ext1 -> ext2`):
        if matches!(op, AssignOp::Assign) {
            maybe_apply_w1_try_parse(value, ty, env, ctx, &mut rhs);
            if matches!(ctx.language, "c" | "cpp") {
                maybe_apply_w2a_strict(value, ty, ctx.language, env, &mut rhs);
            }
        }
    }

    let final_val = if matches!(op, AssignOp::Assign) {
        rhs
    } else {
        let cur = match target {
            HirTarget::Ident(name) => env.vars.get(name).cloned().unwrap_or_default(),
            HirTarget::Field { base, field } => expr_key(base)
                .and_then(|k| env.vars.get(&format!("{k}.{field}")).cloned())
                .unwrap_or_default(),
            _ => AbstractVal::unknown(),
        };
        apply_compound_op(op, &cur, &rhs, span, env, ctx)
    };

    bind_target(target, final_val, span, env, ctx);
    if !matches!(ctx.language, "c" | "cpp")
        && let HirTarget::Field { base, .. } = target
        && let HirExpr::Ident { name: obj_name, .. } = base.as_ref()
        && !is_receiver_ident(obj_name)
    {
        let mut ext_vars = BTreeSet::new();
        collect_ext_arg_var_keys(value, env, &mut ext_vars);
        if !ext_vars.is_empty() {
            let entry = env.vars.entry(obj_name.clone()).or_default();
            for vk in ext_vars {
                if !entry.err_checked_args.contains(&vk) {
                    entry.err_checked_args.push(vk);
                }
            }
        }
    }
}

fn apply_compound_op(
    op: AssignOp,
    lhs: &AbstractVal,
    rhs: &AbstractVal,
    span: Span,
    env: &Env,
    ctx: &mut AnalyzeContext<'_>,
) -> AbstractVal {
    let mut out = lhs.clone();
    if matches!(ctx.language, "php" | "php_only")
        && matches!(
            op,
            AssignOp::AddAssign | AssignOp::SubAssign | AssignOp::MulAssign | AssignOp::DivAssign
        )
    {
        out.str_val = out
            .str_val
            .narrow_charset(CharSet::DIGIT)
            .mark_passed_opaque_call();
    }
    let any_witness = lhs.parse_witness || rhs.parse_witness;
    let l_fc = lhs.feasible_core.or(lhs.num.must);
    let r_fc = rhs.feasible_core.or(rhs.num.must);
    match op {
        AssignOp::AddAssign => {
            if matches!(ctx.language, "c" | "cpp")
                && (lhs.is_pointer
                    || matches!(
                        lhs.typestate,
                        Typestate::Live {
                            cap_elems: Some(_),
                            ..
                        }
                    ))
                && let Typestate::Live {
                    cap_bytes,
                    cap_elems,
                    elem_size,
                    is_stack,
                    pointee_var,
                    offset_elems,
                } = &lhs.typestate
            {
                out.typestate = Typestate::Live {
                    cap_bytes: *cap_bytes,
                    cap_elems: *cap_elems,
                    elem_size: *elem_size,
                    is_stack: *is_stack,
                    pointee_var: pointee_var.clone(),
                    offset_elems: offset_elems.add_iv(rhs.num),
                };
            }
            out.num = lhs.num.add_iv(rhs.num);
            if any_witness {
                out.parse_witness = true;
                out.feasible_core = match (l_fc, r_fc) {
                    (Some(a), Some(b)) => Some(a.add_iv(b)),
                    _ => None,
                };
            }
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            } else if !matches!(ctx.language, "c" | "cpp") {
                out.str_val = lhs.str_val.concat(&rhs.str_val);
                out.is_local_fresh_ext = lhs.is_local_fresh_ext || rhs.is_local_fresh_ext;
            }
            if ctx.emit_findings {
                check_signed_overflow(
                    ctx,
                    OverflowCtx {
                        op: ArithOverflowOp::Add,
                        in_try_depth: env.in_try_depth,
                        target_bits: lhs.signed_bits,
                    },
                    lhs,
                    rhs,
                    &out,
                    span,
                );
                if !matches!(ctx.language, "c" | "cpp" | "php" | "php_only")
                    && !matches!(
                        rhs.str_val,
                        StringTemplate::Const(_) | StringTemplate::ConstSet(_)
                    )
                {
                    check_sql_template_breakout(&out.str_val, span, ctx.findings);
                    check_sql_template_breakout(&rhs.str_val, span, ctx.findings);
                }
            }
        }
        AssignOp::ConcatAssign => {
            out.str_val = lhs.str_val.concat(&rhs.str_val);
            out.is_local_fresh_ext = lhs.is_local_fresh_ext || rhs.is_local_fresh_ext;
            if ctx.emit_findings
                && !matches!(
                    rhs.str_val,
                    StringTemplate::Const(_) | StringTemplate::ConstSet(_)
                )
            {
                check_sql_template_breakout(&out.str_val, span, ctx.findings);
                check_sql_template_breakout(&rhs.str_val, span, ctx.findings);
            }
        }
        AssignOp::SubAssign => {
            if matches!(ctx.language, "c" | "cpp")
                && (lhs.is_pointer
                    || matches!(
                        lhs.typestate,
                        Typestate::Live {
                            cap_elems: Some(_),
                            ..
                        }
                    ))
                && let Typestate::Live {
                    cap_bytes,
                    cap_elems,
                    elem_size,
                    is_stack,
                    pointee_var,
                    offset_elems,
                } = &lhs.typestate
            {
                out.typestate = Typestate::Live {
                    cap_bytes: *cap_bytes,
                    cap_elems: *cap_elems,
                    elem_size: *elem_size,
                    is_stack: *is_stack,
                    pointee_var: pointee_var.clone(),
                    offset_elems: offset_elems.sub_iv(rhs.num),
                };
            }
            out.num = lhs.num.sub_iv(rhs.num);
            if any_witness {
                out.parse_witness = true;
                out.feasible_core = match (l_fc, r_fc) {
                    (Some(a), Some(b)) => Some(a.sub_iv(b)),
                    _ => None,
                };
            }
            out.neg_witness = true;
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
            if ctx.emit_findings {
                check_signed_overflow(
                    ctx,
                    OverflowCtx {
                        op: ArithOverflowOp::Sub,
                        in_try_depth: env.in_try_depth,
                        target_bits: lhs.signed_bits,
                    },
                    lhs,
                    rhs,
                    &out,
                    span,
                );
            }
        }
        AssignOp::MulAssign => {
            out.num = lhs.num.mul_iv(rhs.num);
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
            if ctx.emit_findings {
                check_signed_overflow(
                    ctx,
                    OverflowCtx {
                        op: ArithOverflowOp::Mul,
                        in_try_depth: env.in_try_depth,
                        target_bits: lhs.signed_bits,
                    },
                    lhs,
                    rhs,
                    &out,
                    span,
                );
            }
        }
        AssignOp::DivAssign => {
            if ctx.emit_findings {
                check_div_zero(ctx, rhs, env, span);
            }
            out.num = lhs.num.div_iv(rhs.num);
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
        }
        AssignOp::ModAssign => {
            if ctx.emit_findings {
                check_div_zero(ctx, rhs, env, span);
            }
            out.num = lhs.num.rem_iv(rhs.num);
            if matches!(ctx.language, "php" | "php_only") {
                out.str_val = out.str_val.narrow_charset(CharSet::NUMERIC);
            }
        }
        _ => {
            out.num = DualInterval::TOP;
        }
    }
    out
}

fn exec_switch(
    scrutinee: &HirExpr,
    arms: &[ironoak_hir::HirSwitchArm],
    default: &[HirStmt],
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) {
    let sv = eval_expr(scrutinee, env, ctx);
    let exact_int = sv.num.as_exact();
    let exact_str = sv.str_val.as_const().map(str::to_string);

    if exact_int.is_some() || exact_str.is_some() {
        let mut matched_idx: Option<usize> = None;
        for (idx, arm) in arms.iter().enumerate() {
            for pat in &arm.patterns {
                if switch_pat_matches(pat, exact_int, exact_str.as_deref(), env, ctx) {
                    matched_idx = Some(idx);
                    break;
                }
            }
            if matched_idx.is_some() {
                break;
            }
        }
        if let Some(start_idx) = matched_idx {
            let mut cur_env = env.clone();
            for arm in &arms[start_idx..] {
                exec_stmts(&arm.body, &mut cur_env, ctx);
                if !arm.falls_through || !cur_env.reachable {
                    break;
                }
            }
            if !stmts_end_with_return(&arms[start_idx].body) {
                cur_env.reachable = true;
            }
            *env = cur_env;
            return;
        } else if !default.is_empty() {
            let mut cur_env = env.clone();
            exec_stmts(default, &mut cur_env, ctx);
            if !stmts_end_with_return(default) {
                cur_env.reachable = true;
            }
            *env = cur_env;
            return;
        }
    }

    let mut joined: Option<Env> = None;
    for arm in arms {
        let mut a_env = env.clone();
        exec_stmts(&arm.body, &mut a_env, ctx);
        if !stmts_end_with_return(&arm.body) {
            a_env.reachable = true;
        }
        joined = Some(match joined {
            Some(prev) => prev.join(&a_env),
            None => a_env,
        });
    }
    if !default.is_empty() {
        let mut d_env = env.clone();
        exec_stmts(default, &mut d_env, ctx);
        if !stmts_end_with_return(default) {
            d_env.reachable = true;
        }
        joined = Some(match joined {
            Some(prev) => prev.join(&d_env),
            None => d_env,
        });
    }
    if let Some(j) = joined {
        *env = j;
    }
    // Pure language-spec exhaustive constant-case switch allowlist:
    // `switch mode { case "fast", "full": ...; default: return }` proves `mode` is in the
    // finite constant set after the `switch` whenever `default` exits unconditionally.
    if env.reachable
        && !arms.is_empty()
        && !default.is_empty()
        && stmts_end_with_return(default)
        && let HirExpr::Ident { name, .. } = scrutinee
    {
        let mut allowed: BTreeSet<String> = BTreeSet::new();
        let mut all_const = true;
        for arm in arms {
            if arm.patterns.is_empty() {
                all_const = false;
                break;
            }
            for pat in &arm.patterns {
                if let HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } = pat
                {
                    allowed.insert(s.clone());
                } else {
                    all_const = false;
                    break;
                }
            }
            if !all_const {
                break;
            }
        }
        if all_const
            && !allowed.is_empty()
            && let Some(v) = env.vars.get_mut(name)
        {
            v.str_val = StringTemplate::ConstSet(allowed);
            v.opaque_guarded = true;
        }
    }
}

pub(super) fn stmts_end_with_return(stmts: &[HirStmt]) -> bool {
    matches!(
        stmts.last(),
        Some(HirStmt::Return { .. } | HirStmt::Throw { .. })
    )
}

pub(super) struct LoopParts<'a> {
    pub(super) init: Option<&'a HirStmt>,
    pub(super) cond: Option<&'a HirExpr>,
    pub(super) update: Option<&'a HirStmt>,
    pub(super) iter_var: Option<&'a HirTarget>,
    pub(super) iter_expr: Option<&'a HirExpr>,
    pub(super) body: &'a [HirStmt],
    pub(super) is_do_while: bool,
    pub(super) stmt_span: Span,
}

/// Returns `true` iff `body` is a single-shot loop (`while (1) { ...; break; }`) that
/// ends with a top-level `break` and contains no `continue` jumping back to the header.
pub(super) fn is_single_shot_loop_body(body: &[HirStmt]) -> bool {
    matches!(body.last(), Some(HirStmt::Break { .. })) && !stmts_have_continue(body)
}

fn stmts_have_continue(stmts: &[HirStmt]) -> bool {
    for st in stmts {
        match st {
            HirStmt::Continue { .. } => return true,
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if stmts_have_continue(then_body) || stmts_have_continue(else_body) {
                    return true;
                }
            }
            HirStmt::Block { stmts: b, .. } => {
                if stmts_have_continue(b) {
                    return true;
                }
            }
            HirStmt::Switch { arms, default, .. }
                if arms.iter().any(|a| stmts_have_continue(&a.body))
                    || stmts_have_continue(default) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// O(1) Ascending & Descending Hoare Inductive Loop Summaries (ZERO loop execution!).
fn exec_loop(parts: LoopParts<'_>, env: &mut Env, ctx: &mut AnalyzeContext<'_>) {
    if let Some(init_st) = parts.init {
        exec_stmt(init_st, env, ctx);
    }

    // Single-shot `do { ... } while (0);` executes its body EXACTLY ONCE!
    // Preserves `W2a-strict` / `W2b-fmt` / `FreshExt` / `feasible_core` across socket-init idioms!
    if parts.is_do_while
        && let Some(c) = parts.cond
        && !expr_has_assign(c)
        && eval_cond_static(c, env, ctx) == Some(false)
    {
        let mut body_env = env.clone();
        exec_stmts(parts.body, &mut body_env, ctx);
        // R3 `M2` C/C++ byte-copy loop taint transfer (`for (...) dst[i] = src[i];`).
        if matches!(ctx.language, "c" | "cpp") {
            propagate_c_byte_copy_loop(parts.body, &mut body_env);
        }
        // `break` inside `do { ... if (err) break; ... } while (0)` exits to the statement after the loop.
        if !matches!(
            parts.body.last(),
            Some(HirStmt::Return { .. } | HirStmt::Throw { .. })
        ) {
            body_env.reachable = true;
        }
        *env = body_env;
        return;
    }

    // Single-shot `while (1) { ...; break; }` / `for (;;) { ...; break; }` executes EXACTLY ONCE!
    // Preserves exact values, `neg_witness` clearing, and correlated `guard_worlds` without widening!
    let cond_always_true = match parts.cond {
        None if parts.iter_var.is_none() => true,
        Some(c) if !expr_has_assign(c) => eval_cond_static(c, env, ctx) == Some(true),
        _ => false,
    };
    if cond_always_true && is_single_shot_loop_body(parts.body) {
        exec_stmts(&parts.body[..parts.body.len() - 1], env, ctx);
        return;
    }
    // Java/C# CWE-789: infinite `while (true)` loop with NO `break`/`return`/`throw` allocating
    // a large concrete array (`>= 1_000_000` elements) on every iteration (unbounded heap exhaustion).
    if matches!(ctx.language, "java" | "csharp")
        && ctx.emit_findings
        && cond_always_true
        && parts.cond.is_some()
        && !stmts_have_loop_exit(parts.body)
        && let Some(alloc_span) = find_large_const_array_alloc(
            parts.body,
            env,
            ctx.macros,
            ctx.language,
            &ctx.graph_file.source,
        )
    {
        ctx.findings.push(RawFinding {
            layer: AnalysisLayer::CoreDualWpds,
            violation: ViolationKind::UncontrolledAllocSize,
            rule_tag: "unbounded_loop_alloc".to_string(),
            span: alloc_span,
            line_override: None,
            message: "Layer A CWE-789: unbounded infinite loop repeatedly allocates large array without exit condition"
                .to_string(),
        });
    }

    env.derefed_before_null_check.clear();
    env.guard_worlds.clear();

    // Python `for i in range(...)`: exact O(1) inductive summary.
    if let (Some(HirTarget::Ident(iv)), Some(HirExpr::Call { callee, args, .. })) =
        (parts.iter_var, parts.iter_expr)
        && let HirExpr::Ident { name, .. } = callee.as_ref()
        && is_py_range_builtin(name)
    {
        let range_iv = match args.len() {
            1 => eval_pure_const_num(&args[0].value, env, ctx.macros, ctx.language)
                .map(|n| DualInterval::inductive_range(0, n - 1)),
            2 => match (
                eval_pure_const_num(&args[0].value, env, ctx.macros, ctx.language),
                eval_pure_const_num(&args[1].value, env, ctx.macros, ctx.language),
            ) {
                (Some(a), Some(b)) if a < b => Some(DualInterval::inductive_range(a, b - 1)),
                _ => None,
            },
            _ => None,
        };
        if let Some(ind_iv) = range_iv {
            let mut body_env = env.clone();
            let mut av = AbstractVal::unknown();
            av.num = ind_iv;
            body_env.vars.insert(iv.clone(), av);
            exec_stmts(parts.body, &mut body_env, ctx);
            // R3 `M2` C/C++ byte-copy loop taint transfer (`for (...) dst[i] = src[i];`).
            if matches!(ctx.language, "c" | "cpp") {
                propagate_c_byte_copy_loop(parts.body, &mut body_env);
            }
            *env = env.join(&body_env);
            return;
        }
    }

    // CWE-400: Uncontrolled loop bound (`for (i = 0; i < count; i++)` with W1/W2/MAX count & no upper guard).
    if ctx.emit_findings
        && env.in_try_depth == 0
        && let Some(c) = parts.cond
    {
        check_uncontrolled_loop_bound(c, env, ctx);
    }

    // Counted ascending or descending `for`/`while` loop: O(1) Hoare summary.
    let step_opt = parts
        .update
        .and_then(extract_induction_step)
        .or_else(|| extract_body_induction_step(parts.body));
    if let (Some(c), Some((ivar, step))) = (parts.cond, step_opt.as_ref())
        && let step = *step
        && let Some((bound_op, bound_val)) =
            extract_induction_bound(c, ivar, env, ctx.macros, ctx.language)
        && let Some(init_val) = env.vars.get(ivar).and_then(|v| v.num.as_exact())
        && let Some((body_iv, exit_val)) =
            compute_hoare_loop_interval(init_val, step, bound_op, bound_val)
    {
        let ivar = ivar.clone();
        let mut body_env = env.clone();
        // CWE-457 `partial_init`: snapshot uninitialized primitive buffers before executing counted loop.
        let pre_uninit_bufs: Vec<(String, i128)> =
            if matches!(ctx.language, "c" | "cpp") && body_iv.may.lo == 0 {
                body_env
                    .vars
                    .iter()
                    .filter_map(|(k, v)| {
                        if v.elements_uninit
                            && let Some(cap) = v.typestate.cap_elems_upper()
                            && body_iv.may.hi + 1 < cap
                        {
                            Some((k.clone(), cap))
                        } else {
                            None
                        }
                    })
                    .collect()
            } else {
                Vec::new()
            };
        if let Some(v) = body_env.vars.get_mut(&ivar) {
            v.num = body_iv;
            v.str_val = StringTemplate::default();
            v.checked_lower_nonneg = body_iv.may.lo >= 0;
            v.checked_upper = body_iv.may.hi < INF;
        }
        // C/C++ CWE-415: Small constant-bound loop (`2 <= N <= 4`) aliased-array double-free check
        // (`_parts[0] = malloc(...); _parts[1] = _parts[0]; for (int k = 0; k < 2; k++) free(_parts[k]);`).
        if ctx.emit_findings
            && matches!(ctx.language, "c" | "cpp")
            && body_iv.may.lo == 0
            && (1..=3).contains(&body_iv.may.hi)
        {
            check_c_small_loop_aliased_double_free(&parts, body_iv, &ivar, env, ctx);
        }
        body_env.loop_depth += 1;
        exec_stmts(parts.body, &mut body_env, ctx);
        body_env.loop_depth = body_env.loop_depth.saturating_sub(1);
        for (buf_k, _cap) in &pre_uninit_bufs {
            if let Some(bv) = body_env.vars.get_mut(buf_k)
                && !bv.elements_uninit
                && body_writes_index_with_var(parts.body, buf_k, &ivar)
            {
                bv.init_prefix_len = Some(body_iv.may.hi.saturating_add(1));
            }
        }
        if matches!(ctx.language, "c" | "cpp") {
            let mut idx_written: BTreeSet<String> = BTreeSet::new();
            collect_index_written_bases(parts.body, &mut idx_written);
            for wk in &idx_written {
                if let Some(v) = body_env.vars.get_mut(wk)
                    && let Some(prev_k) = v.init_prefix_len
                    && let Some(cap) = v.typestate.cap_elems_upper()
                    && body_iv.may.lo <= prev_k
                    && body_iv.may.hi + 1 >= cap
                {
                    v.init_prefix_len = None;
                }
            }
        }
        // R3 `M2` C/C++ byte-copy loop taint transfer & CWE-170 missing NUL-term detection.
        if matches!(ctx.language, "c" | "cpp") {
            propagate_c_byte_copy_loop(parts.body, &mut body_env);
            let copy_iters = body_iv
                .may
                .hi
                .saturating_sub(body_iv.may.lo)
                .saturating_add(1);
            if copy_iters >= 4 {
                mark_c_loop_missing_nul_term(parts.body, copy_iters, &mut body_env);
            }
        }
        let mut post_env = body_env;
        post_env.reachable = true;
        if let Some(v) = post_env.vars.get_mut(&ivar) {
            v.num = DualInterval::exact(exit_val);
        }
        *env = post_env;
        return;
    }

    let saved_outer_break = env.break_exit_vars.take();
    // General loop: 1 widened abstract pass.
    let pre = env.clone();
    let mut body_env = env.clone();
    body_env.break_exit_vars = None;
    let rust_while_let_pop: Option<(String, String)> = if ctx.language == "rust"
        && parts.iter_var.is_none()
        && let Some(first_body) = parts.body.first()
        && parts.stmt_span.start < first_body.span().start
        && let Some(hdr) = ctx
            .graph_file
            .source
            .get(parts.stmt_span.start as usize..first_body.span().start as usize)
    {
        parse_rust_while_let_pop(hdr)
    } else {
        None
    };
    if rust_while_let_pop.is_none()
        && let Some(c) = parts.cond
    {
        if expr_has_assign(c) {
            let (bt, _) = eval_cond_branch_envs(c, &body_env, ctx);
            body_env = bt;
        } else if let Some(false) = eval_cond_static(c, env, ctx) {
            return;
        }
        refine_env_by_cond(c, true, &mut body_env, ctx);
    }
    if matches!(ctx.language, "php" | "php_only")
        && let Some((php_iv, elem_val)) =
            eval_php_foreach_source(parts.stmt_span, parts.iter_expr, &body_env, ctx)
    {
        // PHP `foreach (EXPR as $var)` reverses `iter_var`/`iter_expr` relative to `for x in y`:
        // recover the split/array source before ` as ` in the loop header!
        let bare = php_iv.trim_start_matches('$');
        body_env.vars.insert(bare.to_string(), elem_val.clone());
        body_env.vars.insert(format!("${bare}"), elem_val);
    } else if matches!(ctx.language, "php" | "php_only")
        && let Some(HirExpr::Ident { name: php_iv, .. }) = parts.iter_expr
    {
        body_env.vars.insert(php_iv.clone(), AbstractVal::unknown());
    } else if ctx.language == "go"
        && parts.iter_var.is_none()
        && let Some(HirStmt::Block {
            stmts: init_stmts, ..
        }) = parts.init
        && init_stmts.len() >= 4
        && let HirStmt::Expr {
            expr: HirExpr::Ident { name: lhs_vars, .. },
            ..
        } = &init_stmts[0]
        && let HirStmt::Expr {
            expr: HirExpr::Ident { name: op_tok, .. },
            ..
        } = &init_stmts[1]
        && (op_tok == ":=" || op_tok == "=")
        && let HirStmt::Expr {
            expr: range_expr, ..
        } = &init_stmts[3]
    {
        let target_var = lhs_vars.rsplit(',').next().unwrap_or(lhs_vars).trim();
        if !target_var.is_empty()
            && target_var != "_"
            && target_var
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            let iter_elem_val = eval_delimiter_split_elem(range_expr, &mut body_env, ctx)
                .or_else(|| {
                    let prev_emit = ctx.emit_findings;
                    ctx.emit_findings = false;
                    let ev = eval_expr(range_expr, &mut body_env, ctx);
                    ctx.emit_findings = prev_emit;
                    if !ev.list_elems.is_empty() {
                        let mut acc = ev.list_elems[0].clone();
                        for el in &ev.list_elems[1..] {
                            acc = acc.join(el);
                        }
                        Some(acc)
                    } else if ev.str_val.is_sql_ldap_xpath_raw() && !ev.str_val.passed_opaque_call()
                    {
                        Some(ev)
                    } else {
                        None
                    }
                })
                .unwrap_or_else(AbstractVal::unknown);
            body_env.vars.insert(target_var.to_string(), iter_elem_val);
        }
    } else if let Some((pat_var, recv_var)) = rust_while_let_pop.as_ref()
        && let Some(rv) = body_env.vars.get(recv_var).cloned()
        && (rv.is_split_container
            || (rv.str_val.is_sql_ldap_xpath_raw() && !rv.str_val.passed_opaque_call()))
    {
        let elem_val = if !rv.list_elems.is_empty() {
            let mut acc = rv.list_elems[0].clone();
            for el in &rv.list_elems[1..] {
                acc = acc.join(el);
            }
            acc
        } else {
            rv
        };
        body_env.vars.insert(pat_var.clone(), elem_val);
    } else if let Some(iv_target) = parts.iter_var {
        let iter_elem_val = parts
            .iter_expr
            .and_then(|ie| {
                eval_delimiter_split_elem(ie, &mut body_env, ctx).or_else(|| {
                    let prev_emit = ctx.emit_findings;
                    ctx.emit_findings = false;
                    let ev = eval_expr(ie, &mut body_env, ctx);
                    ctx.emit_findings = prev_emit;
                    if !ev.list_elems.is_empty() {
                        let mut acc = ev.list_elems[0].clone();
                        for el in &ev.list_elems[1..] {
                            acc = acc.join(el);
                        }
                        Some(acc)
                    } else if ev.str_val.is_sql_ldap_xpath_raw() && !ev.str_val.passed_opaque_call()
                    {
                        Some(ev)
                    } else {
                        None
                    }
                })
            })
            .unwrap_or_else(AbstractVal::unknown);
        match iv_target {
            HirTarget::Ident(iv) => {
                body_env.vars.insert(iv.clone(), iter_elem_val);
            }
            HirTarget::Destructure(items) => {
                if let Some(HirTarget::Ident(iv)) = items.last() {
                    body_env.vars.insert(iv.clone(), iter_elem_val);
                }
            }
            _ => {}
        }
    }
    let mut written = BTreeSet::new();
    collect_written_vars(parts.body, &mut written);
    for w in &written {
        if let Some(v) = body_env.vars.get_mut(w) {
            if matches!(v.typestate, Typestate::Null | Typestate::Uninit) {
                v.typestate = Typestate::Unknown;
            }
            v.go_zero_nil_ptr = false;
            v.may_be_uninit = false;
            if !v.is_pointer
                && !matches!(
                    v.typestate,
                    Typestate::Live {
                        cap_elems: Some(_),
                        ..
                    }
                )
            {
                v.num = DualInterval::TOP;
            }
        }
    }
    // C/C++ CWE-126: Propagate parsed loop-bound witness into counted loop induction variable
    // (`for (size_t k = 0; k < _span; k++) sum += _buf[k];`) so unguarded `_span` triggers OOB read
    // while `if (_span > sizeof(_buf)) _span = sizeof(_buf);` keeps `k.feasible_core.hi < sizeof(_buf)`.
    if matches!(ctx.language, "c" | "cpp")
        && let Some(HirExpr::Binary {
            op: op @ (BinOp::Lt | BinOp::Le),
            left,
            right,
            ..
        }) = parts.cond
        && let HirExpr::Ident { name: ivar, .. } = left.as_ref()
        && (env.vars.get(ivar).and_then(|v| v.num.as_exact()) == Some(0)
            || parts.init.is_some_and(|st| {
                ctx.graph_file
                    .source
                    .get(st.span().start as usize..st.span().end as usize)
                    .is_some_and(|s| {
                        s.split('=')
                            .nth(1)
                            .is_some_and(|r| r.trim().trim_end_matches(';').trim() == "0")
                    })
            })
            || ctx
                .graph_file
                .source
                .get(parts.stmt_span.start as usize..parts.stmt_span.end as usize)
                .and_then(|s| s.split_once('(').map(|(_, rest)| rest))
                .and_then(|rest| rest.split(';').next())
                .is_some_and(|init_hdr| {
                    init_hdr.split('=').nth(1).is_some_and(|r| r.trim() == "0")
                }))
        && let HirExpr::Ident { name: bvar, .. } = right.as_ref()
        && let Some(bv) = env.vars.get(bvar)
        && bv.parse_witness
        && !bv.checked_upper
        && let Some(b_hi) = bv
            .feasible_core
            .map(|fc| fc.hi)
            .or_else(|| (bv.num.may.hi < INF / 2).then_some(bv.num.may.hi))
        && b_hi > 0
    {
        let idx_hi = if matches!(op, BinOp::Lt) {
            b_hi.saturating_sub(1)
        } else {
            b_hi
        };
        let iv = body_env.vars.entry(ivar.clone()).or_default();
        iv.num = DualInterval::may_only(0, idx_hi);
        iv.parse_witness = true;
        iv.feasible_core = Some(Interval::range(0, idx_hi));
        iv.checked_lower_nonneg = true;
        iv.checked_upper = bv.checked_upper;
    }
    body_env.loop_depth += 1;
    exec_stmts(parts.body, &mut body_env, ctx);
    body_env.loop_depth = body_env.loop_depth.saturating_sub(1);
    // R3 `M2` C/C++ byte-copy loop taint transfer (`for (...) dst[i] = src[i];`).
    if matches!(ctx.language, "c" | "cpp") {
        propagate_c_byte_copy_loop(parts.body, &mut body_env);
    }
    if let Some(u) = parts.update {
        exec_stmt(u, &mut body_env, ctx);
    }
    let loop_break_vars = body_env.break_exit_vars.take();
    body_env.reachable = true;
    // M_C6 (`CWE-761`): preserve positive in-place heap pointer shift (`for (; *data != '\0'; data++)`)
    // when the loop header directly increments a heap-allocated pointer in place.
    let shifted_heap_ptr = if matches!(ctx.language, "c" | "cpp")
        && let Some(u) = parts.update
        && let Some((ptr_name, step)) = extract_induction_step(u)
        && step > 0
        && pre.vars.get(&ptr_name).is_some_and(|v| v.is_heap_alloc)
        && body_env.vars.get(&ptr_name).is_some_and(|v| {
            matches!(
                v.typestate,
                Typestate::Live { offset_elems, .. } if offset_elems.may.hi > 0
            )
        }) {
        Some((ptr_name, step))
    } else {
        None
    };
    *env = pre.join(&body_env);
    if let Some(bvars) = loop_break_vars {
        env.vars = crate::domain::join_var_maps(&env.vars, &bvars);
    }
    env.break_exit_vars = saved_outer_break;
    if let Some((ptr_name, step)) = shifted_heap_ptr
        && let Some(v) = env.vars.get_mut(&ptr_name)
        && let Typestate::Live { offset_elems, .. } = &mut v.typestate
    {
        offset_elems.must = Some(Interval::range(step, INF));
    }
    if rust_while_let_pop.is_none()
        && let Some(c) = parts.cond
    {
        refine_env_by_cond(c, false, env, ctx);
    }
}

fn extract_body_induction_step(body: &[HirStmt]) -> Option<(String, i128)> {
    let mut found: Option<(String, i128)> = None;
    for st in body {
        if let Some(step) = extract_induction_step(st) {
            if found.is_some() {
                return None;
            }
            found = Some(step);
        }
    }
    found
}

fn extract_induction_step(update: &HirStmt) -> Option<(String, i128)> {
    match update {
        HirStmt::Assign {
            target: HirTarget::Ident(name),
            op: AssignOp::AddAssign,
            value:
                HirExpr::Lit {
                    value: HirLiteral::Int(k),
                    ..
                },
            ..
        } => Some((name.clone(), *k as i128)),
        HirStmt::Assign {
            target: HirTarget::Ident(name),
            op: AssignOp::SubAssign,
            value:
                HirExpr::Lit {
                    value: HirLiteral::Int(k),
                    ..
                },
            ..
        } => Some((name.clone(), -(*k as i128))),
        HirStmt::Expr {
            expr:
                HirExpr::AssignExpr {
                    target: HirTarget::Ident(name),
                    op: AssignOp::AddAssign,
                    value,
                    ..
                },
            ..
        } => {
            if let HirExpr::Lit {
                value: HirLiteral::Int(k),
                ..
            } = value.as_ref()
            {
                Some((name.clone(), *k as i128))
            } else {
                None
            }
        }
        HirStmt::Expr {
            expr:
                HirExpr::AssignExpr {
                    target: HirTarget::Ident(name),
                    op: AssignOp::SubAssign,
                    value,
                    ..
                },
            ..
        } => {
            if let HirExpr::Lit {
                value: HirLiteral::Int(k),
                ..
            } = value.as_ref()
            {
                Some((name.clone(), -(*k as i128)))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn target_writes_index_with_var(target: &HirTarget, buf_name: &str, ivar: &str) -> bool {
    match target {
        HirTarget::Index { base, index } => {
            matches!(base.as_ref(), HirExpr::Ident { name, .. } if name == buf_name)
                && matches!(index.as_ref(), HirExpr::Ident { name, .. } if name == ivar)
        }
        HirTarget::Field { base, .. } => {
            let mut cur = base.as_ref();
            while let HirExpr::Field { base: inner, .. } = cur {
                cur = inner.as_ref();
            }
            if let HirExpr::Index {
                base: arr, index, ..
            } = cur
            {
                matches!(arr.as_ref(), HirExpr::Ident { name, .. } if name == buf_name)
                    && matches!(index.as_ref(), HirExpr::Ident { name, .. } if name == ivar)
            } else {
                false
            }
        }
        _ => false,
    }
}

fn body_writes_index_with_var(stmts: &[HirStmt], buf_name: &str, ivar: &str) -> bool {
    for st in stmts {
        match st {
            HirStmt::Assign { target, .. }
                if target_writes_index_with_var(target, buf_name, ivar) =>
            {
                return true;
            }
            HirStmt::Expr {
                expr: HirExpr::AssignExpr { target, .. },
                ..
            } if target_writes_index_with_var(target, buf_name, ivar) => {
                return true;
            }
            HirStmt::Block { stmts: inner, .. }
                if body_writes_index_with_var(inner, buf_name, ivar) =>
            {
                return true;
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } if body_writes_index_with_var(then_body, buf_name, ivar)
                || body_writes_index_with_var(else_body, buf_name, ivar) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn extract_induction_bound(
    cond: &HirExpr,
    ivar: &str,
    env: &Env,
    macros: &MacroTable,
    language: &str,
) -> Option<(BinOp, i128)> {
    let feasible_bound = |expr: &HirExpr| -> Option<i128> {
        if !matches!(language, "c" | "cpp") || env.in_conditional_branch {
            return None;
        }
        match expr {
            HirExpr::Ident { name, .. } => env
                .vars
                .get(name)
                .filter(|v| !v.checked_upper)
                .and_then(|v| v.max_str_len_feasible),
            HirExpr::Binary {
                op: BinOp::Add,
                left: l,
                right: r,
                ..
            } => {
                if let (HirExpr::Ident { name, .. }, Some(c)) =
                    (l.as_ref(), eval_pure_const_num(r, env, macros, language))
                {
                    env.vars
                        .get(name)
                        .filter(|v| !v.checked_upper)
                        .and_then(|v| v.max_str_len_feasible)
                        .map(|m| m.saturating_add(c))
                } else {
                    None
                }
            }
            _ => None,
        }
    };
    if let HirExpr::Binary {
        op: op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Ne),
        left,
        right,
        ..
    } = cond
    {
        if matches!(left.as_ref(), HirExpr::Ident { name, .. } if name == ivar)
            && let Some(b) =
                eval_pure_const_num(right, env, macros, language).or_else(|| feasible_bound(right))
        {
            return Some((*op, b));
        }
        if matches!(right.as_ref(), HirExpr::Ident { name, .. } if name == ivar)
            && let Some(b) =
                eval_pure_const_num(left, env, macros, language).or_else(|| feasible_bound(left))
        {
            return Some((flip_cmp(*op), b));
        }
    }
    None
}

fn compute_hoare_loop_interval(
    init: i128,
    step: i128,
    op: BinOp,
    bound: i128,
) -> Option<(DualInterval, i128)> {
    if step > 0 {
        let hi = match op {
            BinOp::Lt | BinOp::Ne => {
                if init >= bound {
                    return None;
                }
                let steps = (bound - 1 - init) / step;
                init + steps * step
            }
            BinOp::Le => {
                if init > bound {
                    return None;
                }
                let steps = (bound - init) / step;
                init + steps * step
            }
            _ => return None,
        };
        let exit = hi + step;
        Some((DualInterval::inductive_range(init, hi), exit))
    } else if step < 0 {
        let abs_s = -step;
        let lo = match op {
            BinOp::Gt | BinOp::Ne => {
                if init <= bound {
                    return None;
                }
                let steps = (init - bound - 1) / abs_s;
                init - steps * abs_s
            }
            BinOp::Ge => {
                if init < bound {
                    return None;
                }
                let steps = (init - bound) / abs_s;
                init - steps * abs_s
            }
            _ => return None,
        };
        let exit = lo + step;
        Some((DualInterval::inductive_range(lo, init), exit))
    } else {
        None
    }
}

pub(super) fn collect_written_vars(stmts: &[HirStmt], out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            HirStmt::Assign {
                target: HirTarget::Ident(n),
                ..
            } => {
                out.insert(n.clone());
            }
            HirStmt::Expr {
                expr:
                    HirExpr::AssignExpr {
                        target: HirTarget::Ident(n),
                        ..
                    },
                ..
            } => {
                out.insert(n.clone());
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_written_vars(then_body, out);
                collect_written_vars(else_body, out);
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
                collect_written_vars(body, out);
            }
            _ => {}
        }
    }
}

fn eval_delimiter_split_elem(
    iter_expr: &HirExpr,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> Option<AbstractVal> {
    let HirExpr::Call { callee, args, .. } = iter_expr else {
        return None;
    };
    let is_1char_delim = |s: &str| {
        let b = s.as_bytes();
        b.len() == 1 && matches!(b[0], b',' | b' ' | b';' | b'\n' | b'\t' | b':' | b'|')
    };
    let prev_emit = ctx.emit_findings;
    ctx.emit_findings = false;
    let res = match callee.as_ref() {
        HirExpr::Field { base, .. } => match args.len() {
            0 => {
                let bv = eval_expr(base, env, ctx);
                (bv.str_val.is_sql_ldap_xpath_raw() && !bv.str_val.passed_opaque_call())
                    .then_some(bv)
            }
            1 => {
                let a0 = eval_expr(&args[0].value, env, ctx);
                if a0.str_val.as_const().is_some_and(is_1char_delim) {
                    let bv = eval_expr(base, env, ctx);
                    (bv.str_val.is_sql_ldap_xpath_raw() && !bv.str_val.passed_opaque_call())
                        .then_some(bv)
                } else {
                    None
                }
            }
            2 => {
                let a0 = eval_expr(&args[0].value, env, ctx);
                let a1 = eval_expr(&args[1].value, env, ctx);
                if a0.str_val.as_const().is_some_and(is_1char_delim)
                    && a1.str_val.is_sql_ldap_xpath_raw()
                    && !a1.str_val.passed_opaque_call()
                {
                    Some(a1)
                } else if a1.str_val.as_const().is_some_and(is_1char_delim)
                    && a0.str_val.is_sql_ldap_xpath_raw()
                    && !a0.str_val.passed_opaque_call()
                {
                    Some(a0)
                } else {
                    None
                }
            }
            _ => None,
        },
        HirExpr::Ident { .. } if args.len() == 2 => {
            let a0 = eval_expr(&args[0].value, env, ctx);
            let a1 = eval_expr(&args[1].value, env, ctx);
            if a0.str_val.as_const().is_some_and(is_1char_delim)
                && a1.str_val.is_sql_ldap_xpath_raw()
                && !a1.str_val.passed_opaque_call()
            {
                Some(a1)
            } else if a1.str_val.as_const().is_some_and(is_1char_delim)
                && a0.str_val.is_sql_ldap_xpath_raw()
                && !a0.str_val.passed_opaque_call()
            {
                Some(a0)
            } else {
                None
            }
        }
        _ => None,
    };
    ctx.emit_findings = prev_emit;
    res
}

fn next_stmt_terminates_on_null(next: Option<&HirStmt>, var_name: &str) -> bool {
    let Some(HirStmt::If {
        cond,
        then_body,
        else_body,
        ..
    }) = next
    else {
        return false;
    };
    let check_exits = |body: &[HirStmt]| -> bool {
        body.iter().any(|s| match s {
            HirStmt::Return { .. } => true,
            HirStmt::Expr {
                expr: HirExpr::Call { callee, .. },
                ..
            } => matches!(callee.as_ref(), HirExpr::Ident { name, .. } if is_c_noreturn(name)),
            HirStmt::Block { stmts, .. } => stmts.iter().any(|inner| {
                matches!(inner, HirStmt::Return { .. })
                    || matches!(
                        inner,
                        HirStmt::Expr {
                            expr: HirExpr::Call { callee, .. },
                            ..
                        } if matches!(callee.as_ref(), HirExpr::Ident { name, .. } if is_c_noreturn(name))
                    )
            }),
            _ => false,
        })
    };
    let is_null_check = match cond {
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => matches!(unwrap_casts(operand), HirExpr::Ident { name, .. } if name == var_name),
        HirExpr::Binary {
            op: BinOp::Eq,
            left,
            right,
            ..
        } => {
            (matches!(unwrap_casts(left), HirExpr::Ident { name, .. } if name == var_name)
                && is_null_lit(right))
                || (matches!(unwrap_casts(right), HirExpr::Ident { name, .. } if name == var_name)
                    && is_null_lit(left))
        }
        _ => false,
    };
    if is_null_check && check_exits(then_body) {
        return true;
    }
    let is_nonnull_check = match cond {
        HirExpr::Ident { name, .. } => name == var_name,
        HirExpr::Binary {
            op: BinOp::Ne,
            left,
            right,
            ..
        } => {
            (matches!(unwrap_casts(left), HirExpr::Ident { name, .. } if name == var_name)
                && is_null_lit(right))
                || (matches!(unwrap_casts(right), HirExpr::Ident { name, .. } if name == var_name)
                    && is_null_lit(left))
        }
        _ => false,
    };
    is_nonnull_check && check_exits(else_body)
}

fn eval_php_foreach_source(
    stmt_span: Span,
    iter_expr: Option<&HirExpr>,
    env: &Env,
    ctx: &AnalyzeContext<'_>,
) -> Option<(String, AbstractVal)> {
    let raw = ctx
        .graph_file
        .source
        .get(stmt_span.start as usize..stmt_span.end as usize)?;
    let lp = raw.find('(')?;
    let after_lp = &raw[lp + 1..];
    let as_pos = after_lp.find(" as ")?;
    let src_part = after_lp[..as_pos].trim();
    let target_var: String = if let Some(HirExpr::Ident { name, .. }) = iter_expr {
        name.clone()
    } else {
        let after_as = &after_lp[as_pos + 4..];
        let rp = after_as.find(')')?;
        let rhs = after_as[..rp].trim();
        let var_tok = rhs.rsplit("=>").next().unwrap_or(rhs).trim();
        let clean = var_tok.trim_start_matches('&').trim();
        if clean.is_empty() {
            return None;
        }
        clean.to_string()
    };
    let lookup_var = |k: &str| {
        env.vars
            .get(k)
            .or_else(|| env.vars.get(k.trim_start_matches('$')))
    };
    if let Some(ev) = lookup_var(src_part) {
        if let Some(first) = ev.list_elems.first()
            && first.str_val.is_sql_ldap_xpath_raw()
            && !first.str_val.passed_opaque_call()
        {
            return Some((target_var, first.clone()));
        }
        if ev.str_val.is_sql_ldap_xpath_raw() && !ev.str_val.passed_opaque_call() {
            return Some((target_var, ev.clone()));
        }
        return None;
    }
    // Inline `foreach (explode(',', $userInput) as $token)`
    if let Some(clp) = src_part.find('(')
        && let Some(crp) = src_part.rfind(')')
        && crp > clp
    {
        let call_args = split_top_level_commas(&src_part[clp + 1..crp]);
        if call_args.len() == 2 {
            let a0 = call_args[0].trim();
            let a1 = call_args[1].trim();
            let is_1char_lit = |s: &str| {
                let b = s.as_bytes();
                b.len() == 3
                    && ((b[0] == b'\'' && b[2] == b'\'') || (b[0] == b'"' && b[2] == b'"'))
                    && matches!(b[1], b',' | b' ' | b';' | b':' | b'|')
            };
            if is_1char_lit(a0)
                && let Some(v) = lookup_var(a1)
                && v.str_val.is_sql_ldap_xpath_raw()
                && !v.str_val.passed_opaque_call()
            {
                return Some((target_var, v.clone()));
            }
        }
    }
    None
}

fn stmts_have_loop_exit(stmts: &[HirStmt]) -> bool {
    for st in stmts {
        match st {
            HirStmt::Break { .. } | HirStmt::Return { .. } | HirStmt::Throw { .. } => return true,
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if stmts_have_loop_exit(then_body) || stmts_have_loop_exit(else_body) {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. }
            | HirStmt::ScopedResource { body: inner, .. }
            | HirStmt::Try { body: inner, .. } => {
                if stmts_have_loop_exit(inner) {
                    return true;
                }
            }
            HirStmt::Switch { arms, default, .. }
                if arms.iter().any(|a| stmts_have_loop_exit(&a.body))
                    || stmts_have_loop_exit(default) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn find_large_const_array_alloc(
    stmts: &[HirStmt],
    env: &Env,
    macros: &MacroTable,
    language: &str,
    source: &str,
) -> Option<Span> {
    let check_expr = |e: &HirExpr| -> Option<Span> {
        if let HirExpr::Call {
            callee,
            args,
            is_new: true,
            span,
            ..
        } = e
        {
            let sz_expr = match callee.as_ref() {
                HirExpr::Index { index, .. } => Some(index.as_ref()),
                _ if args.len() == 1 => Some(&args[0].value),
                _ => None,
            };
            let n_opt = sz_expr
                .and_then(|se| eval_pure_const_num(se, env, macros, language))
                .or_else(|| {
                    source
                        .get(span.start as usize..span.end as usize)
                        .and_then(|raw| parse_bracket_len_from_src(raw, env, macros))
                });
            if n_opt.is_some_and(|n| n >= 1_000_000) {
                return Some(*span);
            }
        }
        None
    };
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                init: Some(val), ..
            }
            | HirStmt::Assign { value: val, .. }
            | HirStmt::Expr { expr: val, .. } => {
                if let Some(sp) = check_expr(val) {
                    return Some(sp);
                }
            }
            HirStmt::Block { stmts: inner, .. }
            | HirStmt::If {
                then_body: inner, ..
            } => {
                if let Some(sp) = find_large_const_array_alloc(inner, env, macros, language, source)
                {
                    return Some(sp);
                }
            }
            _ => {}
        }
    }
    None
}

pub(super) fn collect_index_written_bases(stmts: &[HirStmt], out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            HirStmt::Assign {
                target: HirTarget::Index { base, .. },
                ..
            }
            | HirStmt::Assign {
                target: HirTarget::Field { base, .. },
                ..
            } => {
                if let Some(root_name) = root_ident_of_expr(base) {
                    out.insert(root_name.to_string());
                }
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. } => {
                collect_index_written_bases(inner, out);
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_index_written_bases(then_body, out);
                collect_index_written_bases(else_body, out);
            }
            _ => {}
        }
    }
}

/// C/C++ CWE-170: marks a fixed `char dest[N]` copied for `copy_iters >= 4` bytes from a buffer
/// `src` with `known_str_len >= copy_iters` as missing a NUL terminator when `dest` had no prior NUL init.
fn mark_c_loop_missing_nul_term(stmts: &[HirStmt], copy_iters: i128, env: &mut Env) {
    for st in stmts {
        match st {
            HirStmt::Assign {
                target: HirTarget::Index { base: dst_base, .. },
                value: HirExpr::Index { base: src_base, .. },
                ..
            } => {
                if let (Some(dst_k), Some(src_k)) = (expr_key(dst_base), expr_key(src_base))
                    && env
                        .vars
                        .get(&src_k)
                        .and_then(|sv| sv.known_str_len)
                        .is_some_and(|sl| sl >= copy_iters)
                    && let Some(dv) = env.vars.get_mut(&dst_k)
                    && dv.known_str_len.is_none()
                    && dv
                        .hir_type
                        .as_ref()
                        .is_some_and(|t| t.is_array() && t.kind == HirTypeKind::Char)
                {
                    dv.missing_nul_term = true;
                }
            }
            HirStmt::Block { stmts: inner, .. } => {
                mark_c_loop_missing_nul_term(inner, copy_iters, env);
            }
            _ => {}
        }
    }
}

/// R3 `M2`: propagates external string taint across C/C++ byte-copy loops (`dst[i] = src[i]`).
fn propagate_c_byte_copy_loop(stmts: &[HirStmt], env: &mut Env) {
    for st in stmts {
        match st {
            HirStmt::Assign {
                target: HirTarget::Index { base: dst_base, .. },
                value: HirExpr::Index { base: src_base, .. },
                ..
            } => {
                if let (Some(dst_k), Some(src_k)) = (expr_key(dst_base), expr_key(src_base))
                    && let Some(src_v) = env.vars.get(&src_k).cloned()
                    && src_v.str_val.is_sql_ldap_xpath_raw()
                    && let Some(dst_v) = env.vars.get_mut(&dst_k)
                {
                    dst_v.str_val = src_v.str_val;
                    dst_v.is_local_fresh_ext = src_v.is_local_fresh_ext;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                propagate_c_byte_copy_loop(then_body, env);
                propagate_c_byte_copy_loop(else_body, env);
            }
            HirStmt::Block { stmts: inner, .. } => propagate_c_byte_copy_loop(inner, env),
            _ => {}
        }
    }
}

/// Recursively matches Python 3.10 `match/case` patterns including `|` or-patterns (`case 'C' | 'D':`).
fn switch_pat_matches(
    pat: &HirExpr,
    exact_int: Option<i128>,
    exact_str: Option<&str>,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> bool {
    if let HirExpr::Binary {
        op: BinOp::BitOr,
        left,
        right,
        ..
    } = pat
    {
        return switch_pat_matches(left, exact_int, exact_str, env, ctx)
            || switch_pat_matches(right, exact_int, exact_str, env, ctx);
    }
    let pv = eval_expr(pat, env, ctx);
    (exact_int.is_some() && pv.num.as_exact() == exact_int)
        || (exact_str.is_some() && pv.str_val.as_const() == exact_str)
}

/// Parses a Rust `while let Wrapper(var) = recv.pop_front() {` header into `(var, recv)` with zero keyword literals.
fn parse_rust_while_let_pop(hdr: &str) -> Option<(String, String)> {
    let eq_pos = hdr.find('=')?;
    if hdr.as_bytes().get(eq_pos + 1) == Some(&b'=')
        || eq_pos > 0 && matches!(hdr.as_bytes()[eq_pos - 1], b'!' | b'<' | b'>' | b'=')
    {
        return None;
    }
    let lhs = hdr[..eq_pos].trim();
    let lp = lhs.rfind('(')?;
    let rp = lhs[lp + 1..].find(')')?;
    let pat = lhs[lp + 1..lp + 1 + rp].trim();
    if pat.is_empty() || !pat.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return None;
    }
    let rhs = hdr[eq_pos + 1..].trim().trim_end_matches('{').trim();
    let dot = rhs.find('.')?;
    let recv = rhs[..dot].trim();
    if recv.is_empty()
        || !recv.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || !rhs[dot + 1..].contains("()")
    {
        return None;
    }
    Some((pat.to_string(), recv.to_string()))
}

/// Returns `true` iff `expr` is a Rust `data.parse().unwrap_or(0)` chain on an unescaped
/// `FreshExt` string variable (0-arg method on `FreshExt` receiver + 1-arg constant numeric fallback).
fn rust_expr_is_ext_str_parse_fallback(expr: &HirExpr, env: &Env) -> bool {
    let HirExpr::Call { callee, args, .. } = expr else {
        return false;
    };
    if args.len() != 1
        || !matches!(
            args[0].value,
            HirExpr::Lit {
                value: HirLiteral::Int(_),
                ..
            }
        )
    {
        return false;
    }
    let HirExpr::Field { base, .. } = callee.as_ref() else {
        return false;
    };
    let HirExpr::Call {
        callee: inner_callee,
        args: inner_args,
        ..
    } = base.as_ref()
    else {
        return false;
    };
    if !inner_args.is_empty() {
        return false;
    }
    let HirExpr::Field { base: str_base, .. } = inner_callee.as_ref() else {
        return false;
    };
    expr_key(str_base)
        .and_then(|k| env.vars.get(&k))
        .is_some_and(|v| {
            v.str_val.as_const().is_none()
                && v.str_val.is_sql_ldap_xpath_raw()
                && !v.str_val.passed_opaque_call()
        })
}

/// Executes a Ruby `begin ... rescue ... end` compound statement lowered as a multi-line `Ident`
/// by parsing each clause body with Ironoak's Ruby parser and joining all reachable clause environments.
fn try_exec_ruby_compound_ident(
    raw: &str,
    stmt_span: Span,
    env: &mut Env,
    ctx: &mut AnalyzeContext<'_>,
) -> bool {
    let Some(lang) = ironoak::Language::by_name("ruby") else {
        return false;
    };
    let lines: Vec<&str> = raw.lines().collect();
    if lines.len() < 3 {
        return false;
    }
    let is_single_lower_word =
        |s: &str| !s.is_empty() && s.len() <= 8 && s.bytes().all(|b| b.is_ascii_lowercase());
    if !is_single_lower_word(lines.first().map(|l| l.trim()).unwrap_or(""))
        || !is_single_lower_word(lines.last().map(|l| l.trim()).unwrap_or(""))
    {
        return false;
    }
    let mut clauses: Vec<String> = Vec::new();
    let mut cur = String::new();
    for &line in &lines[1..lines.len() - 1] {
        let t = line.trim();
        if t.is_empty() || t.starts_with('#') {
            continue;
        }
        // Clause separator header (e.g. `rescue`, `rescue JSON::ParserError`, `else`, `ensure`):
        // starts with lowercase ASCII word and contains no assignment/call/index/string syntax.
        let is_clause_hdr = t.bytes().next().is_some_and(|b| b.is_ascii_lowercase())
            && !t.contains(['=', '(', ')', '[', ']', '"', '\'', '{', '}', '.']);
        if is_clause_hdr {
            if !cur.trim().is_empty() {
                clauses.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push_str(t);
            cur.push('\n');
        }
    }
    if !cur.trim().is_empty() {
        clauses.push(cur);
    }
    if clauses.is_empty() {
        return false;
    }
    let pre_env = env.clone();
    let mut joined: Option<Env> = None;
    let mut executed_any = false;
    for clause_src in clauses {
        let wrapped = format!("def _\n{clause_src}\nend\n");
        let mut parser = ironoak::Parser::with_limits(
            lang,
            ironoak::Limits::for_source_len(wrapped.len().max(256)),
        );
        let Ok(tree) = parser.parse(&wrapped) else {
            continue;
        };
        let hir = ironoak_hir::lower_to_hir("ruby", &tree, &wrapped);
        let Some(f) = hir.functions.first() else {
            continue;
        };
        if f.body.is_empty() {
            continue;
        }
        executed_any = true;
        let mut c_env = pre_env.clone();
        let before = ctx.findings.len();
        let prev_depth = ctx.expr_depth;
        ctx.expr_depth = prev_depth + 1;
        exec_stmts(&f.body, &mut c_env, ctx);
        ctx.expr_depth = prev_depth;
        for finding in &mut ctx.findings[before..] {
            finding.span = stmt_span;
        }
        if c_env.reachable {
            joined = Some(match joined {
                Some(prev) => prev.join(&c_env),
                None => c_env,
            });
        }
    }
    if !executed_any {
        return false;
    }
    if let Some(j) = joined {
        *env = j;
    } else {
        env.reachable = false;
    }
    true
}
