//! Strict external entry-point discovery (`E` in constructive witness `(E, pi, x)`).
//!
//! Maple v3 refuses to treat arbitrary internal library methods, DB backend
//! drivers, or CLI admin commands as untrusted HTTP attacker entry points.

use std::collections::HashSet;

use ironoak_hir::{HirExpr, HirFn, HirStmt};
use maple_core::{EntryKind, EntryPoint};

use crate::{GraphConfig, GraphFile, ResolvedEntry, entry_kind_enabled};

/// Collects handler names explicitly wired into URL/HTTP routing tables across files.
///
/// Recognizes standard route registration calls:
/// - `path("...", view)` / `re_path("...", view)` / `url("...", view)`
/// - `app.get/post/put/delete/route("...", handler)`
/// - `router.HandleFunc("...", handler)` / `http.HandleFunc("...", handler)`
pub fn collect_routed_handler_names(files: &[GraphFile]) -> HashSet<String> {
    let mut routed = HashSet::new();
    for gf in files {
        walk_stmts_for_routes(&gf.hir.top_stmts, &mut routed);
        for f in &gf.hir.functions {
            walk_stmts_for_routes(&f.body, &mut routed);
        }
        for cls in &gf.hir.classes {
            for m in &cls.methods {
                walk_stmts_for_routes(&m.body, &mut routed);
            }
        }
    }
    routed
}

fn walk_stmts_for_routes(stmts: &[HirStmt], out: &mut HashSet<String>) {
    for stmt in stmts {
        match stmt {
            HirStmt::VarDecl {
                init: Some(expr), ..
            }
            | HirStmt::Assign { value: expr, .. }
            | HirStmt::Expr { expr, .. }
            | HirStmt::Return {
                value: Some(expr), ..
            } => walk_expr_for_routes(expr, out),
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                walk_expr_for_routes(cond, out);
                walk_stmts_for_routes(then_body, out);
                walk_stmts_for_routes(else_body, out);
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
                walk_stmts_for_routes(body, out);
            }
            _ => {}
        }
    }
}

fn walk_expr_for_routes(expr: &HirExpr, out: &mut HashSet<String>) {
    match expr {
        HirExpr::Call { callee, args, .. } => {
            let name = callee_leaf(callee);
            if matches!(
                name,
                "path"
                    | "re_path"
                    | "url"
                    | "add_url_rule"
                    | "HandleFunc"
                    | "get"
                    | "post"
                    | "put"
                    | "delete"
                    | "patch"
            ) && args.len() >= 2
                && let Some(handler) = extract_handler_ref(&args[1].value)
            {
                out.insert(handler);
            }
            for a in args {
                walk_expr_for_routes(&a.value, out);
            }
        }
        HirExpr::List { elements, .. } => {
            for e in elements {
                walk_expr_for_routes(e, out);
            }
        }
        HirExpr::Binary { left, right, .. } => {
            walk_expr_for_routes(left, out);
            walk_expr_for_routes(right, out);
        }
        _ => {}
    }
}

fn extract_handler_ref(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.clone()),
        HirExpr::Field { field, .. } => Some(field.clone()),
        HirExpr::Call { callee, .. } => {
            // e.g. `MyView.as_view()`
            if let HirExpr::Field { base, field, .. } = callee.as_ref()
                && field == "as_view"
            {
                return extract_handler_ref(base);
            }
            None
        }
        _ => None,
    }
}

/// Discovers verified external entry points `E` within a single [`GraphFile`].
pub fn discover_file_entries(
    gf: &GraphFile,
    routed_names: &HashSet<String>,
    cfg: &GraphConfig,
    out: &mut Vec<ResolvedEntry>,
) {
    for f in &gf.hir.functions {
        if !cfg.include_tests && f.is_test {
            continue;
        }
        classify_fn_entry(gf, None, None, f, routed_names, cfg, out);
    }

    for cls in &gf.hir.classes {
        let is_cli_command = cls
            .bases
            .iter()
            .any(|b| b.ends_with("Command") || b.ends_with("BaseCommand"));
        let is_http_view_class = cls
            .bases
            .iter()
            .any(|b| b.ends_with("View") || b.ends_with("Controller") || b.ends_with("APIView"));
        for m in &cls.methods {
            if !cfg.include_tests && m.is_test {
                continue;
            }
            if is_cli_command {
                // Management commands (`BaseCommand.handle`) are local CLI tools, not HTTP!
                if m.name == "handle" && entry_kind_enabled(EntryKind::CliEntry, cfg) {
                    push_entry(
                        gf,
                        Some(cls.name.as_str()),
                        m,
                        EntryKind::CliEntry,
                        None,
                        out,
                    );
                }
                continue;
            }
            let cls_hint = if is_http_view_class {
                Some(cls.name.as_str())
            } else {
                None
            };
            classify_fn_entry(
                gf,
                Some(cls.name.as_str()),
                cls_hint,
                m,
                routed_names,
                cfg,
                out,
            );
        }
    }
}

fn classify_fn_entry(
    gf: &GraphFile,
    class_name: Option<&str>,
    http_view_class: Option<&str>,
    f: &HirFn,
    routed_names: &HashSet<String>,
    cfg: &GraphConfig,
    out: &mut Vec<ResolvedEntry>,
) {
    match gf.language {
        "c" | "cpp" => {
            // In C/C++, `main` or non-static functions with parameters are concrete entry points.
            let is_main = f.name == "main";
            let is_static_helper = gf
                .line_text(gf.line_of(f.span.start))
                .trim_start()
                .starts_with("static ");
            if (is_main || !is_static_helper) && entry_kind_enabled(EntryKind::CEntryPoint, cfg) {
                let src = if is_main {
                    "argv".to_string()
                } else {
                    f.params
                        .first()
                        .map(|p| p.name.clone())
                        .unwrap_or_else(|| "call".to_string())
                };
                out.push(ResolvedEntry {
                    file_id: gf.file_id,
                    entry: EntryPoint {
                        file: gf.path.clone(),
                        function: qual_name(class_name, &f.name),
                        kind: EntryKind::CEntryPoint,
                        source_expr: src,
                        line: gf.line_of(f.span.start),
                    },
                    fn_name: f.name.clone(),
                    class_name: class_name.map(ToOwned::to_owned),
                    http_param: None,
                });
            }
        }
        "python" | "javascript" | "typescript" | "java" | "go" | "php" | "ruby" => {
            if !entry_kind_enabled(EntryKind::HttpHandler, cfg) {
                return;
            }
            let has_route_decorator = f.annotations.iter().any(|a| is_http_annotation(a));
            let is_routed = routed_names.contains(&f.name)
                || class_name.is_some_and(|c| routed_names.contains(c));
            let is_http_method_on_view = http_view_class.is_some()
                && matches!(
                    f.name.as_str(),
                    "get" | "post" | "put" | "patch" | "delete" | "dispatch"
                );
            let req_param = find_http_request_param(f);
            let reads_untrusted_http_input = req_param
                .as_deref()
                .is_some_and(|p| body_reads_http_input(&f.body, p));

            // Strict External Entry Gate:
            // Must EITHER be explicitly routed/decorated as an HTTP handler, OR
            // take an HTTP request parameter AND actively read attacker-controlled
            // HTTP payload attributes (`request.GET`, `request.POST`, `request.body`, etc.).
            if has_route_decorator
                || is_routed
                || is_http_method_on_view
                || reads_untrusted_http_input
            {
                push_entry(gf, class_name, f, EntryKind::HttpHandler, req_param, out);
            }
        }
        _ => {}
    }
}

fn push_entry(
    gf: &GraphFile,
    class_name: Option<&str>,
    f: &HirFn,
    kind: EntryKind,
    http_param: Option<String>,
    out: &mut Vec<ResolvedEntry>,
) {
    let source_expr = http_param
        .clone()
        .or_else(|| f.params.first().map(|p| p.name.clone()))
        .unwrap_or_else(|| "entry".to_string());
    out.push(ResolvedEntry {
        file_id: gf.file_id,
        entry: EntryPoint {
            file: gf.path.clone(),
            function: qual_name(class_name, &f.name),
            kind,
            source_expr,
            line: gf.line_of(f.span.start),
        },
        fn_name: f.name.clone(),
        class_name: class_name.map(ToOwned::to_owned),
        http_param,
    });
}

fn qual_name(cls: Option<&str>, name: &str) -> String {
    match cls {
        Some(c) => format!("{c}.{name}"),
        None => name.to_string(),
    }
}

fn is_http_annotation(ann: &str) -> bool {
    let lo = ann.to_ascii_lowercase();
    lo.contains("route")
        || lo.contains("api_view")
        || lo.contains("require_http")
        || lo.contains("require_get")
        || lo.contains("require_post")
        || lo.contains("getmapping")
        || lo.contains("postmapping")
        || lo.contains("requestmapping")
        || lo.contains("app.get")
        || lo.contains("app.post")
        || lo.contains("router.get")
        || lo.contains("router.post")
}

fn find_http_request_param(f: &HirFn) -> Option<String> {
    for p in &f.params {
        if p.name == "self" || p.name == "cls" {
            continue;
        }
        let ty_lo = p.ty.as_deref().unwrap_or("").to_ascii_lowercase();
        let name_lo = p.name.to_ascii_lowercase();
        if ty_lo.contains("httprequest")
            || ty_lo.contains("httpservletrequest")
            || ty_lo.contains("http.request")
            || name_lo == "request"
            || name_lo == "req"
        {
            return Some(p.name.clone());
        }
    }
    None
}

/// Checks whether a function body reads untrusted HTTP input fields off `req_param`.
///
/// Crucially ignores internal metadata-only touches (e.g., `request.user` checks
/// or `request.method`) when deciding whether a function consumes attacker data.
fn body_reads_http_input(stmts: &[HirStmt], req_param: &str) -> bool {
    stmts.iter().any(|s| stmt_reads_http_input(s, req_param))
}

fn stmt_reads_http_input(stmt: &HirStmt, req_param: &str) -> bool {
    match stmt {
        HirStmt::VarDecl {
            init: Some(expr), ..
        }
        | HirStmt::Assign { value: expr, .. }
        | HirStmt::Expr { expr, .. }
        | HirStmt::Return {
            value: Some(expr), ..
        } => expr_reads_http_input(expr, req_param),
        HirStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            expr_reads_http_input(cond, req_param)
                || body_reads_http_input(then_body, req_param)
                || body_reads_http_input(else_body, req_param)
        }
        HirStmt::Loop { cond, body, .. } => {
            cond.as_ref()
                .is_some_and(|c| expr_reads_http_input(c, req_param))
                || body_reads_http_input(body, req_param)
        }
        HirStmt::Try {
            body,
            catches,
            finally,
            ..
        } => {
            body_reads_http_input(body, req_param)
                || catches
                    .iter()
                    .any(|c| body_reads_http_input(&c.body, req_param))
                || body_reads_http_input(finally, req_param)
        }
        HirStmt::Block { stmts, .. } => body_reads_http_input(stmts, req_param),
        _ => false,
    }
}

fn expr_reads_http_input(expr: &HirExpr, req_param: &str) -> bool {
    match expr {
        HirExpr::Field { base, field, .. } => {
            if matches!(base.as_ref(), HirExpr::Ident { name, .. } if name == req_param)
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
                return true;
            }
            expr_reads_http_input(base, req_param)
        }
        HirExpr::Index { base, index, .. } => {
            expr_reads_http_input(base, req_param) || expr_reads_http_input(index, req_param)
        }
        HirExpr::Call { callee, args, .. } => {
            expr_reads_http_input(callee, req_param)
                || args
                    .iter()
                    .any(|a| expr_reads_http_input(&a.value, req_param))
        }
        HirExpr::Binary { left, right, .. } => {
            expr_reads_http_input(left, req_param) || expr_reads_http_input(right, req_param)
        }
        HirExpr::Unary { operand, .. } => expr_reads_http_input(operand, req_param),
        HirExpr::Template { parts, .. } => parts.iter().any(|p| match p {
            ironoak_hir::HirTemplatePart::Expr(e) => expr_reads_http_input(e, req_param),
            ironoak_hir::HirTemplatePart::Literal(_) => false,
        }),
        HirExpr::List { elements, .. } => {
            elements.iter().any(|e| expr_reads_http_input(e, req_param))
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            expr_reads_http_input(cond, req_param)
                || expr_reads_http_input(then_expr, req_param)
                || expr_reads_http_input(else_expr, req_param)
        }
        _ => false,
    }
}

fn callee_leaf(expr: &HirExpr) -> &str {
    match expr {
        HirExpr::Ident { name, .. } => name.as_str(),
        HirExpr::Field { field, .. } => field.as_str(),
        _ => "",
    }
}
