//! Primitive 1 Synthesizer: Symbolic String-Template Provenance -> Ironoak AST / Path / Origin Oracles.

use std::collections::{HashMap, HashSet};

use ironoak_hir::{
    AssignOp, BinOp, HirArg, HirExpr, HirFn, HirLiteral, HirStmt, HirTarget, HirTemplatePart,
};
use maple_core::{EntryKind, PathStep, ViolationKind};
use maple_graph::{GraphFile, ResolvedEntry};
use maple_oracle::p1::{TemplatePiece, has_hole, verify_p1};

use crate::{ProveCtx, callee_leaf, callee_qual};

#[derive(Clone, Default)]
struct P1Env {
    /// Local variable -> symbolic string template (only populated if it contains an attacker hole).
    vars: HashMap<String, Vec<TemplatePiece>>,
    /// Variables proven safe against specific violation classes by dominating guards.
    guarded_redirect: HashSet<String>,
    guarded_path: HashSet<String>,
    /// Execution trace steps collected so far along `pi`.
    steps: Vec<PathStep>,
}

pub(crate) fn prove_p1_entry(
    gf: &GraphFile,
    resolved: &ResolvedEntry,
    hir_fn: &HirFn,
    ctx: &mut ProveCtx,
) {
    if !matches!(
        resolved.entry.kind,
        EntryKind::HttpHandler | EntryKind::CliEntry | EntryKind::NetworkHandler
    ) {
        return;
    }

    let mut env = P1Env::default();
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

    // If CLI entry with argv parameter, seed argv as an untrusted hole.
    if resolved.entry.kind == EntryKind::CliEntry {
        for p in &hir_fn.params {
            if p.name != "self" && p.name != "cls" {
                env.vars.insert(
                    p.name.clone(),
                    vec![TemplatePiece::Hole {
                        source: format!("cli.{}", p.name),
                    }],
                );
            }
        }
    }

    let req_param = resolved.http_param.as_deref();
    walk_stmts(gf, resolved, &hir_fn.body, req_param, &mut env, ctx);
}

fn walk_stmts(
    gf: &GraphFile,
    resolved: &ResolvedEntry,
    stmts: &[HirStmt],
    req_param: Option<&str>,
    env: &mut P1Env,
    ctx: &mut ProveCtx,
) {
    for stmt in stmts {
        match stmt {
            HirStmt::VarDecl {
                target,
                init: Some(expr),
                span,
                ..
            } => {
                check_expr_sinks(gf, resolved, expr, req_param, env, ctx);
                bind_target(gf, target, expr, span.start, req_param, env);
            }
            HirStmt::Assign {
                target,
                op,
                value,
                span,
            } => {
                check_expr_sinks(gf, resolved, value, req_param, env, ctx);
                if matches!(op, AssignOp::AddAssign | AssignOp::ConcatAssign)
                    && let HirTarget::Ident(name) = target
                {
                    let mut combined = env
                        .vars
                        .get(name)
                        .cloned()
                        .unwrap_or_else(|| vec![TemplatePiece::Literal(String::new())]);
                    if let Some(rhs) = eval_template(gf, value, req_param, env, 0) {
                        combined.extend(rhs);
                        if has_hole(&combined) {
                            env.vars.insert(name.clone(), combined);
                            let line = gf.line_of(span.start);
                            env.steps.push(PathStep {
                                file: gf.path.clone(),
                                line,
                                description: format!("Append into `{name}`"),
                                snippet: gf.line_text(line).trim().to_string(),
                            });
                        }
                    }
                } else {
                    bind_target(gf, target, value, span.start, req_param, env);
                }
            }
            HirStmt::Expr { expr, .. } => {
                check_expr_sinks(gf, resolved, expr, req_param, env, ctx);
            }
            HirStmt::Return {
                value: Some(expr), ..
            } => {
                check_expr_sinks(gf, resolved, expr, req_param, env, ctx);
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                check_expr_sinks(gf, resolved, cond, req_param, env, ctx);

                // Detect dominating guard pattern: `if not safe_check(x): return ...`
                let guard = extract_guard(cond);
                let then_exits = block_always_exits(then_body);
                let else_exits = block_always_exits(else_body);

                let mut then_env = env.clone();
                if let Some((GuardKind::Redirect(ref v), false)) = guard {
                    then_env.guarded_redirect.insert(v.clone());
                } else if let Some((GuardKind::Path(ref v), false)) = guard {
                    then_env.guarded_path.insert(v.clone());
                }
                walk_stmts(gf, resolved, then_body, req_param, &mut then_env, ctx);

                let mut else_env = env.clone();
                if let Some((GuardKind::Redirect(ref v), true)) = guard {
                    else_env.guarded_redirect.insert(v.clone());
                } else if let Some((GuardKind::Path(ref v), true)) = guard {
                    else_env.guarded_path.insert(v.clone());
                }
                walk_stmts(gf, resolved, else_body, req_param, &mut else_env, ctx);

                // Path-sensitive post-if join:
                // If the "invalid" branch either exits (return/throw) OR repairs/validates `v`
                // so `v` leaves that branch safe, then `v` is proven safe on EVERY feasible path
                // after the `if`!
                if let Some((GuardKind::Redirect(v), true)) = guard {
                    let repaired_in_then = then_exits
                        || !then_env.vars.contains_key(&v)
                        || then_env.guarded_redirect.contains(&v);
                    if repaired_in_then {
                        env.guarded_redirect.insert(v);
                    }
                } else if let Some((GuardKind::Redirect(v), false)) = guard {
                    let repaired_in_else = else_exits
                        || !else_env.vars.contains_key(&v)
                        || else_env.guarded_redirect.contains(&v);
                    if repaired_in_else {
                        env.guarded_redirect.insert(v);
                    }
                } else if let Some((GuardKind::Path(v), true)) = guard {
                    let repaired_in_then = then_exits
                        || !then_env.vars.contains_key(&v)
                        || then_env.guarded_path.contains(&v);
                    if repaired_in_then {
                        env.guarded_path.insert(v);
                    }
                } else if let Some((GuardKind::Path(v), false)) = guard {
                    let repaired_in_else = else_exits
                        || !else_env.vars.contains_key(&v)
                        || else_env.guarded_path.contains(&v);
                    if repaired_in_else {
                        env.guarded_path.insert(v);
                    }
                }
            }
            HirStmt::Loop { cond, body, .. } => {
                if let Some(c) = cond {
                    check_expr_sinks(gf, resolved, c, req_param, env, ctx);
                }
                let mut loop_env = env.clone();
                walk_stmts(gf, resolved, body, req_param, &mut loop_env, ctx);
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                walk_stmts(gf, resolved, body, req_param, env, ctx);
                for c in catches {
                    let mut c_env = env.clone();
                    walk_stmts(gf, resolved, &c.body, req_param, &mut c_env, ctx);
                }
                walk_stmts(gf, resolved, finally, req_param, env, ctx);
            }
            HirStmt::Block { stmts, .. } => {
                walk_stmts(gf, resolved, stmts, req_param, env, ctx);
            }
            _ => {}
        }
    }
}

fn bind_target(
    gf: &GraphFile,
    target: &HirTarget,
    value: &HirExpr,
    byte_pos: u32,
    req_param: Option<&str>,
    env: &mut P1Env,
) {
    if let HirTarget::Ident(name) = target {
        if let Some(pieces) = eval_template(gf, value, req_param, env, 0)
            && has_hole(&pieces)
        {
            env.vars.insert(name.clone(), pieces);
            env.guarded_redirect.remove(name);
            env.guarded_path.remove(name);
            let line = gf.line_of(byte_pos);
            env.steps.push(PathStep {
                file: gf.path.clone(),
                line,
                description: format!("Bind untrusted template to `{name}`"),
                snippet: gf.line_text(line).trim().to_string(),
            });
        } else {
            // Reassigned to a safe/sanitized/literal value -> kill old taint!
            env.vars.remove(name);
        }
    }
}

#[derive(Clone, Debug)]
enum GuardKind {
    Redirect(String),
    Path(String),
}

/// Extracts `(guard, negated)` from a condition like `if not url_has_allowed_host_and_scheme(next_url, ...):`
/// or conjunctions like `if (next_url or ...) and not url_has_allowed_host_and_scheme(url=next_url, ...):`.
fn extract_guard(cond: &HirExpr) -> Option<(GuardKind, bool)> {
    match cond {
        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } => extract_guard(left).or_else(|| extract_guard(right)),
        HirExpr::Unary {
            op: ironoak_hir::UnaryOp::Not,
            operand,
            ..
        } => {
            let (kind, neg) = extract_guard(operand)?;
            Some((kind, !neg))
        }
        HirExpr::Call { callee, args, .. } => {
            let leaf = callee_leaf(callee);
            if matches!(
                leaf,
                "url_has_allowed_host_and_scheme" | "is_safe_url" | "validate_redirect_url"
            ) {
                let target_arg = args
                    .iter()
                    .find(|a| a.name.as_deref() == Some("url"))
                    .or_else(|| args.first());
                if let Some(arg) = target_arg
                    && let Some(var) = root_ident(&arg.value)
                {
                    return Some((GuardKind::Redirect(var), false));
                }
            }
            if leaf == "startswith"
                && let HirExpr::Field { base, .. } = callee.as_ref()
                && let Some(var) = root_ident(base)
            {
                if let Some(first) = args.first()
                    && let HirExpr::Lit {
                        value: HirLiteral::Str(s),
                        ..
                    } = &first.value
                    && s == "/"
                {
                    return Some((GuardKind::Redirect(var), false));
                }
                return Some((GuardKind::Path(var), false));
            }
            None
        }
        _ => None,
    }
}

fn block_always_exits(stmts: &[HirStmt]) -> bool {
    stmts
        .iter()
        .any(|s| matches!(s, HirStmt::Return { .. } | HirStmt::Throw { .. }))
}

fn root_ident(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.clone()),
        HirExpr::Call { callee, args, .. } => {
            if let Some(first) = args.first()
                && matches!(
                    callee_leaf(callee),
                    "abspath" | "realpath" | "normpath" | "resolve" | "str"
                )
            {
                return root_ident(&first.value);
            }
            if let HirExpr::Field { base, .. } = callee.as_ref() {
                return root_ident(base);
            }
            None
        }
        _ => None,
    }
}

fn check_expr_sinks(
    gf: &GraphFile,
    resolved: &ResolvedEntry,
    expr: &HirExpr,
    req_param: Option<&str>,
    env: &P1Env,
    ctx: &mut ProveCtx,
) {
    match expr {
        HirExpr::Call {
            callee, args, span, ..
        } => {
            // Check nested argument expressions first (e.g., `FileResponse(open(p))`).
            for a in args {
                check_expr_sinks(gf, resolved, &a.value, req_param, env, ctx);
            }
            if let HirExpr::Field { base, .. } = callee.as_ref() {
                check_expr_sinks(gf, resolved, base, req_param, env, ctx);
            }

            let leaf = callee_leaf(callee);
            let qual = callee_qual(callee);
            let line = gf.line_of(span.start);

            // 1. SQL Execution Sinks (ONLY args[0] query text — parameterized args[1] is safe!)
            if matches!(leaf, "execute" | "executemany" | "raw")
                && let Some(sql_arg) = positional_arg(args, 0)
                && let Some(pieces) = eval_template(gf, sql_arg, req_param, env, 0)
                && has_hole(&pieces)
            {
                submit_p1(
                    gf,
                    resolved,
                    SinkCall {
                        kind: ViolationKind::SqlInjection,
                        line,
                        sink_name: &qual,
                        pieces: &pieces,
                    },
                    env,
                    ctx,
                );
            }

            // 2. OS Command Execution Sinks (subprocess.* requires shell=True!)
            let is_shell_sink = matches!(qual.as_str(), "os.system" | "os.popen")
                || (matches!(
                    leaf,
                    "run" | "Popen" | "call" | "check_call" | "check_output"
                ) && qual.contains("subprocess")
                    && has_kw_bool(args, "shell", true));
            if is_shell_sink
                && let Some(cmd_arg) = positional_arg(args, 0)
                && let Some(pieces) = eval_template(gf, cmd_arg, req_param, env, 0)
                && has_hole(&pieces)
            {
                submit_p1(
                    gf,
                    resolved,
                    SinkCall {
                        kind: ViolationKind::CommandInjection,
                        line,
                        sink_name: &qual,
                        pieces: &pieces,
                    },
                    env,
                    ctx,
                );
            }

            // 3. HTML / XSS Sinks (HttpResponse with default/HTML content_type, mark_safe)
            let is_html_sink = (leaf == "HttpResponse" && !is_non_html_content_type(args))
                || leaf == "mark_safe"
                || leaf == "format_html";
            if is_html_sink
                && let Some(body_arg) = positional_arg(args, 0)
                && let Some(pieces) = eval_template(gf, body_arg, req_param, env, 0)
                && has_hole(&pieces)
            {
                submit_p1(
                    gf,
                    resolved,
                    SinkCall {
                        kind: ViolationKind::CrossSiteScripting,
                        line,
                        sink_name: &qual,
                        pieces: &pieces,
                    },
                    env,
                    ctx,
                );
            }

            // 4. Dynamic Code Evaluation Sinks (eval / exec on untrusted HTTP input)
            if matches!(leaf, "eval" | "exec")
                && let Some(code_arg) = positional_arg(args, 0)
                && let Some(pieces) = eval_template(gf, code_arg, req_param, env, 0)
                && has_hole(&pieces)
            {
                submit_p1(
                    gf,
                    resolved,
                    SinkCall {
                        kind: ViolationKind::CodeInjection,
                        line,
                        sink_name: &qual,
                        pieces: &pieces,
                    },
                    env,
                    ctx,
                );
            }

            // 5. Filesystem Path Traversal Sinks
            let is_file_sink = matches!(leaf, "open" | "send_file")
                || (matches!(leaf, "read_text" | "read_bytes" | "write_text")
                    && matches!(callee.as_ref(), HirExpr::Field { .. }));
            if is_file_sink {
                let target_expr = if matches!(leaf, "read_text" | "read_bytes" | "write_text") {
                    if let HirExpr::Field { base, .. } = callee.as_ref() {
                        Some(base.as_ref())
                    } else {
                        None
                    }
                } else {
                    positional_arg(args, 0)
                };
                if let Some(p_expr) = target_expr
                    && !is_path_guarded(p_expr, env)
                    && let Some(pieces) = eval_template(gf, p_expr, req_param, env, 0)
                    && has_hole(&pieces)
                {
                    submit_p1(
                        gf,
                        resolved,
                        SinkCall {
                            kind: ViolationKind::PathTraversal,
                            line,
                            sink_name: &qual,
                            pieces: &pieces,
                        },
                        env,
                        ctx,
                    );
                }
            }

            // 6. HTTP Open Redirect Sinks
            if matches!(
                leaf,
                "HttpResponseRedirect" | "HttpResponsePermanentRedirect" | "redirect"
            ) && let Some(url_arg) = positional_arg(args, 0)
                && !is_redirect_guarded(url_arg, env)
                && let Some(pieces) = eval_template(gf, url_arg, req_param, env, 0)
                && has_hole(&pieces)
            {
                submit_p1(
                    gf,
                    resolved,
                    SinkCall {
                        kind: ViolationKind::OpenRedirect,
                        line,
                        sink_name: &qual,
                        pieces: &pieces,
                    },
                    env,
                    ctx,
                );
            }
        }
        HirExpr::Binary { left, right, .. } => {
            check_expr_sinks(gf, resolved, left, req_param, env, ctx);
            check_expr_sinks(gf, resolved, right, req_param, env, ctx);
        }
        HirExpr::Unary { operand, .. } => {
            check_expr_sinks(gf, resolved, operand, req_param, env, ctx);
        }
        HirExpr::List { elements, .. } => {
            for e in elements {
                check_expr_sinks(gf, resolved, e, req_param, env, ctx);
            }
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            check_expr_sinks(gf, resolved, cond, req_param, env, ctx);
            check_expr_sinks(gf, resolved, then_expr, req_param, env, ctx);
            check_expr_sinks(gf, resolved, else_expr, req_param, env, ctx);
        }
        _ => {}
    }
}

struct SinkCall<'a> {
    kind: ViolationKind,
    line: u32,
    sink_name: &'a str,
    pieces: &'a [TemplatePiece],
}

fn submit_p1(
    gf: &GraphFile,
    resolved: &ResolvedEntry,
    call: SinkCall<'_>,
    env: &P1Env,
    ctx: &mut ProveCtx,
) {
    let mut path = env.steps.clone();
    let snippet = gf.line_text(call.line).trim().to_string();
    path.push(PathStep {
        file: gf.path.clone(),
        line: call.line,
        description: format!("Reach sink `{}`", call.sink_name),
        snippet: snippet.clone(),
    });
    let witness = verify_p1(
        call.kind,
        gf.language,
        resolved.entry.clone(),
        path,
        call.pieces,
    );
    ctx.record_result(&gf.path, call.line, snippet, witness);
}

fn is_path_guarded(expr: &HirExpr, env: &P1Env) -> bool {
    root_ident(expr).is_some_and(|v| env.guarded_path.contains(&v))
}

fn is_redirect_guarded(expr: &HirExpr, env: &P1Env) -> bool {
    root_ident(expr).is_some_and(|v| env.guarded_redirect.contains(&v))
}

fn positional_arg(args: &[HirArg], idx: usize) -> Option<&HirExpr> {
    args.iter()
        .filter(|a| a.name.is_none())
        .nth(idx)
        .map(|a| &a.value)
}

fn has_kw_bool(args: &[HirArg], kw: &str, expected: bool) -> bool {
    args.iter().any(|a| {
        a.name.as_deref() == Some(kw)
            && matches!(
                a.value,
                HirExpr::Lit {
                    value: HirLiteral::Bool(b),
                    ..
                } if b == expected
            )
    })
}

fn is_non_html_content_type(args: &[HirArg]) -> bool {
    args.iter().any(|a| {
        a.name.as_deref() == Some("content_type")
            && matches!(
                &a.value,
                HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } if !s.to_ascii_lowercase().contains("html")
            )
    })
}

/// Evaluates an expression into symbolic [`TemplatePiece`]s.
///
/// Returns `None` if the expression is guaranteed sanitized/non-string-injectable
/// (e.g. `int(...)`, `html.escape(...)`, `shlex.quote(...)`, `os.path.basename(...)`).
fn eval_template(
    gf: &GraphFile,
    expr: &HirExpr,
    req_param: Option<&str>,
    env: &P1Env,
    depth: usize,
) -> Option<Vec<TemplatePiece>> {
    if depth > 8 {
        return None;
    }

    // Direct untrusted HTTP request input expression?
    if let Some(src_label) = extract_http_source(expr, req_param) {
        return Some(vec![TemplatePiece::Hole { source: src_label }]);
    }

    match expr {
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } => Some(vec![TemplatePiece::Literal(s.clone())]),
        HirExpr::Ident { name, .. } => env.vars.get(name).cloned(),
        HirExpr::Template { parts, .. } => {
            let mut out = Vec::new();
            for p in parts {
                match p {
                    HirTemplatePart::Literal(s) => out.push(TemplatePiece::Literal(s.clone())),
                    HirTemplatePart::Expr(sub) => {
                        if let Some(sub_pieces) = eval_template(gf, sub, req_param, env, depth + 1)
                        {
                            out.extend(sub_pieces);
                        } else {
                            // Safe/numeric interpolation -> benign placeholder literal
                            out.push(TemplatePiece::Literal("1".to_string()));
                        }
                    }
                }
            }
            Some(out)
        }
        HirExpr::Binary {
            op: BinOp::Add | BinOp::Concat,
            left,
            right,
            ..
        } => {
            let l = eval_template(gf, left, req_param, env, depth + 1)
                .unwrap_or_else(|| vec![TemplatePiece::Literal(String::new())]);
            let r = eval_template(gf, right, req_param, env, depth + 1)
                .unwrap_or_else(|| vec![TemplatePiece::Literal(String::new())]);
            let mut out = l;
            out.extend(r);
            Some(out)
        }
        HirExpr::Binary {
            op: BinOp::Div,
            left,
            right,
            ..
        } => {
            // Python `Path(base) / user_part`
            let l = eval_template(gf, left, req_param, env, depth + 1)?;
            let r = eval_template(gf, right, req_param, env, depth + 1)?;
            let mut out = l;
            out.push(TemplatePiece::Literal("/".to_string()));
            out.extend(r);
            Some(out)
        }
        HirExpr::Binary {
            op: BinOp::Mod,
            left,
            right,
            ..
        } => {
            // Python `"SELECT * FROM u WHERE name = '%s'" % q`
            let fmt_str = extract_string_literal(left)?;
            let rhs_list: Vec<&HirExpr> = match right.as_ref() {
                HirExpr::List { elements, .. } => elements.iter().collect(),
                other => vec![other],
            };
            Some(expand_percent_format(
                &fmt_str,
                &rhs_list,
                gf,
                req_param,
                env,
                depth + 1,
            ))
        }
        HirExpr::Call { callee, args, .. } => {
            let leaf = callee_leaf(callee);
            let qual = callee_qual(callee);

            // Hard sanitizers / numeric coercions kill string-injection taint completely.
            if is_sanitizer_call(leaf, &qual) {
                return None;
            }

            // `request.GET.get("q", "")` or `request.POST.get("q")`
            if leaf == "get"
                && let HirExpr::Field { base, .. } = callee.as_ref()
                && let Some(src) = extract_http_source(base, req_param)
            {
                let key = args
                    .first()
                    .and_then(|a| extract_string_literal(&a.value))
                    .unwrap_or_else(|| "*".to_string());
                return Some(vec![TemplatePiece::Hole {
                    source: format!("{src}[{key}]"),
                }]);
            }

            // `Path(x)` / `str(x)` / `x.strip()` / `x.lower()` preserve string template
            if matches!(leaf, "Path" | "PurePosixPath" | "str")
                && let Some(first) = positional_arg(args, 0)
            {
                return eval_template(gf, first, req_param, env, depth + 1);
            }
            if matches!(
                leaf,
                "strip" | "lstrip" | "rstrip" | "lower" | "upper" | "decode"
            ) && let HirExpr::Field { base, .. } = callee.as_ref()
            {
                return eval_template(gf, base, req_param, env, depth + 1);
            }

            // `os.path.join(a, b, ...)`
            if matches!(
                qual.as_str(),
                "os.path.join" | "posixpath.join" | "ntpath.join" | "path.join"
            ) {
                let mut out = Vec::new();
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        out.push(TemplatePiece::Literal("/".to_string()));
                    }
                    if let Some(p) = eval_template(gf, &a.value, req_param, env, depth + 1) {
                        out.extend(p);
                    }
                }
                return Some(out);
            }

            // `"...".format(a, b)`
            if leaf == "format"
                && let HirExpr::Field { base, .. } = callee.as_ref()
                && let Some(fmt_str) = extract_string_literal(base)
            {
                return Some(expand_brace_format(
                    &fmt_str,
                    args,
                    gf,
                    req_param,
                    env,
                    depth + 1,
                ));
            }

            // 1-hop intra-file pure helper function inlining (e.g. `build_query(q)`).
            if depth < 2
                && let HirExpr::Ident { name, .. } = callee.as_ref()
                && let Some(helper) = gf.hir.functions.iter().find(|f| f.name == *name)
            {
                return inline_helper_template(gf, helper, args, req_param, env, depth + 1);
            }

            None
        }
        _ => None,
    }
}

fn inline_helper_template(
    gf: &GraphFile,
    helper: &HirFn,
    call_args: &[HirArg],
    req_param: Option<&str>,
    caller_env: &P1Env,
    depth: usize,
) -> Option<Vec<TemplatePiece>> {
    let mut sub_env = P1Env::default();
    for (param, arg) in helper.params.iter().zip(call_args.iter()) {
        if let Some(p) = eval_template(gf, &arg.value, req_param, caller_env, depth)
            && has_hole(&p)
        {
            sub_env.vars.insert(param.name.clone(), p);
        }
    }
    if sub_env.vars.is_empty() {
        return None;
    }
    for stmt in &helper.body {
        match stmt {
            HirStmt::VarDecl {
                target: HirTarget::Ident(name),
                init: Some(expr),
                ..
            }
            | HirStmt::Assign {
                target: HirTarget::Ident(name),
                value: expr,
                ..
            } => {
                if let Some(p) = eval_template(gf, expr, None, &sub_env, depth)
                    && has_hole(&p)
                {
                    sub_env.vars.insert(name.clone(), p);
                } else {
                    sub_env.vars.remove(name);
                }
            }
            HirStmt::Return {
                value: Some(expr), ..
            } => {
                return eval_template(gf, expr, None, &sub_env, depth);
            }
            _ => {}
        }
    }
    None
}

fn expand_percent_format(
    fmt_str: &str,
    rhs_list: &[&HirExpr],
    gf: &GraphFile,
    req_param: Option<&str>,
    env: &P1Env,
    depth: usize,
) -> Vec<TemplatePiece> {
    let mut out = Vec::new();
    let mut lit = String::new();
    let bytes = fmt_str.as_bytes();
    let mut i = 0usize;
    let mut arg_idx = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 1 < bytes.len() {
            let next = bytes[i + 1];
            if next == b'%' {
                lit.push('%');
                i += 2;
                continue;
            }
            if matches!(next, b's' | b'r' | b'd' | b'i' | b'f') {
                if !lit.is_empty() {
                    out.push(TemplatePiece::Literal(std::mem::take(&mut lit)));
                }
                let numeric_spec = matches!(next, b'd' | b'i' | b'f');
                if numeric_spec {
                    out.push(TemplatePiece::Literal("1".to_string()));
                } else if let Some(&arg_expr) = rhs_list.get(arg_idx)
                    && let Some(pieces) = eval_template(gf, arg_expr, req_param, env, depth)
                {
                    out.extend(pieces);
                } else {
                    out.push(TemplatePiece::Literal("val".to_string()));
                }
                arg_idx += 1;
                i += 2;
                continue;
            }
        }
        lit.push(bytes[i] as char);
        i += 1;
    }
    if !lit.is_empty() {
        out.push(TemplatePiece::Literal(lit));
    }
    out
}

fn expand_brace_format(
    fmt_str: &str,
    args: &[HirArg],
    gf: &GraphFile,
    req_param: Option<&str>,
    env: &P1Env,
    depth: usize,
) -> Vec<TemplatePiece> {
    let mut out = Vec::new();
    let mut lit = String::new();
    let mut chars = fmt_str.chars().peekable();
    let mut pos_idx = 0usize;
    while let Some(ch) = chars.next() {
        if ch == '{' {
            if chars.peek() == Some(&'{') {
                chars.next();
                lit.push('{');
                continue;
            }
            let mut key = String::new();
            for inner in chars.by_ref() {
                if inner == '}' {
                    break;
                }
                key.push(inner);
            }
            if !lit.is_empty() {
                out.push(TemplatePiece::Literal(std::mem::take(&mut lit)));
            }
            let arg_expr = if key.is_empty() {
                let e = positional_arg(args, pos_idx);
                pos_idx += 1;
                e
            } else if let Ok(idx) = key.parse::<usize>() {
                positional_arg(args, idx)
            } else {
                args.iter()
                    .find(|a| a.name.as_deref() == Some(key.as_str()))
                    .map(|a| &a.value)
            };
            if let Some(ae) = arg_expr
                && let Some(pieces) = eval_template(gf, ae, req_param, env, depth)
            {
                out.extend(pieces);
            } else {
                out.push(TemplatePiece::Literal("val".to_string()));
            }
        } else {
            lit.push(ch);
        }
    }
    if !lit.is_empty() {
        out.push(TemplatePiece::Literal(lit));
    }
    out
}

fn extract_string_literal(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } => Some(s.clone()),
        _ => None,
    }
}

fn is_sanitizer_call(leaf: &str, qual: &str) -> bool {
    matches!(
        leaf,
        "int"
            | "float"
            | "bool"
            | "Decimal"
            | "UUID"
            | "parseInt"
            | "Number"
            | "escape"
            | "escapejs"
            | "conditional_escape"
            | "quote"
            | "quote_plus"
            | "encodeURIComponent"
            | "basename"
            | "secure_filename"
            | "safe_join"
            | "slugify"
            | "url_has_allowed_host_and_scheme"
            | "is_safe_url"
    ) || matches!(
        qual,
        "html.escape"
            | "markupsafe.escape"
            | "shlex.quote"
            | "pipes.quote"
            | "os.path.basename"
            | "django.utils.html.escape"
    )
}

/// Recognizes untrusted HTTP request input expressions off `req_param`.
pub(crate) fn extract_http_source(expr: &HirExpr, req_param: Option<&str>) -> Option<String> {
    let req = req_param?;
    match expr {
        HirExpr::Index { base, index, .. } => {
            let parent = extract_http_source(base, req_param)?;
            let key = extract_string_literal(index).unwrap_or_else(|| "*".to_string());
            Some(format!("{parent}[{key}]"))
        }
        HirExpr::Field { base, field, .. } => {
            if matches!(base.as_ref(), HirExpr::Ident { name, .. } if name == req)
                && matches!(
                    field.as_str(),
                    "GET"
                        | "POST"
                        | "COOKIES"
                        | "body"
                        | "FILES"
                        | "query"
                        | "params"
                        | "headers"
                        | "form"
                        | "args"
                        | "data"
                        | "json"
                        | "query_params"
                )
            {
                return Some(format!("{req}.{field}"));
            }
            // e.g. `req.query.q`
            let parent = extract_http_source(base, req_param)?;
            Some(format!("{parent}.{field}"))
        }
        _ => None,
    }
}
