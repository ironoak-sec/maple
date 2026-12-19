//! Purely structural, name-free entry-point discovery powered by `ironoak-ir::WorkspaceIr`.
//!
//! ZERO framework names, ZERO route method lists, ZERO request field lists!
//! External boundaries `E` are derived strictly from the repository's call graph,
//! import graph, symbol visibility/modifiers, and language/W3C-standard entries:
//!
//! 1. **External Callback Registration**: a repo function symbol passed as an
//!    argument to an external/imported call (`ws.definitions(callee).is_empty()`),
//!    or assigned as a C vtable / callback pointer (`= fn_name`).
//! 2. **External Decoration**: a function carrying an annotation/decorator not
//!    defined inside the repository (excluding standard language attributes).
//! 3. **Uncalled Public / Top-Level Entry Root**: `main`, `LLVMFuzzerTestOneInput`,
//!    non-`static` C functions, or uncalled top-level functions with parameters.
//! 4. **W3C Browser Network Callback**: a JS function called with data from a
//!    standard W3C `XMLHttpRequest` / `fetch` / `location` source.

use std::collections::HashSet;

use ironoak_hir::{HirExpr, HirFn, HirStmt};
use ironoak_ir::WorkspaceIr;
use maple_core::{EntryKind, EntryPoint};

use crate::{GraphConfig, GraphFile, ResolvedEntry, entry_kind_enabled};

/// Discovers structural external entry points `E` using `WorkspaceIr` + `GraphFile`s.
pub fn discover_entries(
    files: &[GraphFile],
    ws: &WorkspaceIr,
    cfg: &GraphConfig,
) -> Vec<ResolvedEntry> {
    let registered_callbacks = collect_external_callbacks(ws);
    let mut out = Vec::new();

    for gf in files {
        if !cfg.include_tests && is_test_path(&gf.path) {
            continue;
        }

        // Standard W3C browser network callbacks (XMLHttpRequest / fetch / location)
        let w3c_net_cbs = if matches!(gf.language, "javascript" | "typescript") {
            collect_w3c_network_callbacks(gf)
        } else {
            HashSet::new()
        };

        for f in &gf.hir.functions {
            if !cfg.include_tests && f.is_test {
                continue;
            }
            if f.name.is_empty() {
                continue;
            }

            if w3c_net_cbs.contains(&f.name) && entry_kind_enabled(EntryKind::NetworkHandler, cfg) {
                push_entry(gf, None, f, EntryKind::NetworkHandler, &mut out);
                continue;
            }

            match gf.language {
                "c" | "cpp" => {
                    if !entry_kind_enabled(EntryKind::CEntryPoint, cfg) {
                        continue;
                    }
                    let is_std_entry = f.name == "main" || f.name == "LLVMFuzzerTestOneInput";
                    let header_line = gf.line_text(gf.line_of(f.span.start)).trim_start();
                    let is_static =
                        header_line.starts_with("static ") || header_line.contains(" static ");
                    let vtable_exported = is_static && gf.source.contains(&format!("= {}", f.name));
                    let cb_registered = registered_callbacks.contains(&f.name);
                    if is_std_entry || !is_static || vtable_exported || cb_registered {
                        push_entry(gf, None, f, EntryKind::CEntryPoint, &mut out);
                    }
                }
                _ => {
                    if !entry_kind_enabled(EntryKind::HttpHandler, cfg) {
                        continue;
                    }
                    let has_non_self_param =
                        f.params.iter().any(|p| p.name != "self" && p.name != "cls");
                    if !has_non_self_param {
                        continue;
                    }
                    let is_cb = registered_callbacks.contains(&f.name);
                    let has_ext_decorator = has_external_decorator(f, ws);
                    let is_uncalled_root =
                        !f.name.starts_with('_') && ws.callers(&f.name).is_empty();
                    if is_cb || has_ext_decorator || is_uncalled_root {
                        push_entry(gf, None, f, EntryKind::HttpHandler, &mut out);
                    }
                }
            }
        }

        // Class methods are ONLY entries if explicitly callback-registered or externally decorated!
        // Internal class methods (DB drivers, CLI subcommands, private helpers) are NOT entries.
        for cls in &gf.hir.classes {
            let cls_registered = registered_callbacks.contains(&cls.name);
            for m in &cls.methods {
                if !cfg.include_tests && m.is_test {
                    continue;
                }
                if m.name.is_empty() || m.name.starts_with('_') {
                    continue;
                }
                let has_non_self_param =
                    m.params.iter().any(|p| p.name != "self" && p.name != "cls");
                if !has_non_self_param {
                    continue;
                }
                let m_registered = registered_callbacks.contains(&m.name);
                let has_ext_decorator = has_external_decorator(m, ws);
                if (cls_registered || m_registered || has_ext_decorator)
                    && entry_kind_enabled(EntryKind::HttpHandler, cfg)
                {
                    push_entry(
                        gf,
                        Some(cls.name.as_str()),
                        m,
                        EntryKind::HttpHandler,
                        &mut out,
                    );
                }
            }
        }
    }

    out
}

/// Pure graph query over `WorkspaceIr`: collects every symbol name passed as an
/// argument into ANY external/imported call (`ws.definitions(callee).is_empty()`).
fn collect_external_callbacks(ws: &WorkspaceIr) -> HashSet<String> {
    let mut out = HashSet::new();
    for file in &ws.files {
        for call in &file.calls {
            let is_external_call = ws.definitions(&call.callee_name).is_empty();
            if !is_external_call {
                continue;
            }
            for arg in &call.args {
                for ident in &arg.identifiers {
                    if !ws.definitions(ident).is_empty() {
                        out.insert(ident.clone());
                    }
                }
            }
        }
    }
    out
}

fn has_external_decorator(f: &HirFn, ws: &WorkspaceIr) -> bool {
    f.annotations.iter().any(|ann| {
        let trimmed = ann.trim().trim_start_matches('@').trim_start_matches("#[");
        let head = trimmed
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '.')
            .next()
            .unwrap_or("");
        let leaf = head.rsplit('.').next().unwrap_or("");
        if leaf.is_empty() {
            return false;
        }
        // Standard language/compiler metadata attributes (not external runtime hooks).
        if matches!(
            leaf,
            "property"
                | "staticmethod"
                | "classmethod"
                | "abstractmethod"
                | "override"
                | "inline"
                | "allow"
                | "expect"
                | "cfg"
                | "derive"
                | "test"
                | "deprecated"
                | "dataclass"
                | "cached_property"
                | "lru_cache"
        ) {
            return false;
        }
        ws.definitions(leaf).is_empty()
    })
}

/// Identifies JS functions invoked with data derived from W3C-standard browser network objects
/// (`XMLHttpRequest`, `fetch`, `location`) — strictly W3C spec, zero framework names.
fn collect_w3c_network_callbacks(gf: &GraphFile) -> HashSet<String> {
    // First collect variables initialized from `new XMLHttpRequest()` or `fetch(...)`.
    let mut xhr_vars: HashSet<String> = HashSet::new();
    let mut cbs: HashSet<String> = HashSet::new();

    for s in &gf.hir.top_stmts {
        scan_w3c_stmt(s, &mut xhr_vars, &mut cbs);
    }
    for f in &gf.hir.functions {
        for s in &f.body {
            scan_w3c_stmt(s, &mut xhr_vars, &mut cbs);
        }
    }
    // Second pass in case callback call appeared before `xhr_vars` binding in file order.
    if !xhr_vars.is_empty() {
        for s in &gf.hir.top_stmts {
            scan_w3c_stmt(s, &mut xhr_vars, &mut cbs);
        }
        for f in &gf.hir.functions {
            for s in &f.body {
                scan_w3c_stmt(s, &mut xhr_vars, &mut cbs);
            }
        }
    }
    cbs
}

fn scan_w3c_stmt(stmt: &HirStmt, xhr_vars: &mut HashSet<String>, cbs: &mut HashSet<String>) {
    match stmt {
        HirStmt::VarDecl {
            target,
            init: Some(expr),
            ..
        }
        | HirStmt::Assign {
            target,
            value: expr,
            ..
        } => {
            if let ironoak_hir::HirTarget::Ident(var) = target
                && expr_creates_w3c_network_obj(expr, xhr_vars)
            {
                xhr_vars.insert(var.clone());
            }
            scan_w3c_expr(expr, xhr_vars, cbs);
        }
        HirStmt::Expr { expr, .. }
        | HirStmt::Return {
            value: Some(expr), ..
        } => {
            if let HirExpr::Call { callee, .. } = expr
                && let HirExpr::Ident { name, .. } = callee.as_ref()
                && expr_creates_w3c_network_obj(expr, xhr_vars)
            {
                xhr_vars.insert(name.clone());
            }
            scan_w3c_expr(expr, xhr_vars, cbs);
        }
        HirStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            scan_w3c_expr(cond, xhr_vars, cbs);
            for s in then_body {
                scan_w3c_stmt(s, xhr_vars, cbs);
            }
            for s in else_body {
                scan_w3c_stmt(s, xhr_vars, cbs);
            }
        }
        HirStmt::Switch {
            scrutinee,
            arms,
            default,
            ..
        } => {
            scan_w3c_expr(scrutinee, xhr_vars, cbs);
            for a in arms {
                for s in &a.body {
                    scan_w3c_stmt(s, xhr_vars, cbs);
                }
            }
            for s in default {
                scan_w3c_stmt(s, xhr_vars, cbs);
            }
        }
        HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
            for s in body {
                scan_w3c_stmt(s, xhr_vars, cbs);
            }
        }
        HirStmt::Try {
            body,
            catches,
            finally,
            ..
        } => {
            for s in body {
                scan_w3c_stmt(s, xhr_vars, cbs);
            }
            for c in catches {
                for s in &c.body {
                    scan_w3c_stmt(s, xhr_vars, cbs);
                }
            }
            for s in finally {
                scan_w3c_stmt(s, xhr_vars, cbs);
            }
        }
        HirStmt::LocalFn(f) => {
            // Propagate factory helper returning `new XMLHttpRequest()` (e.g. `create_ajax()`).
            if f.body.iter().any(|s| {
                matches!(s, HirStmt::Return { value: Some(e), .. } if expr_creates_w3c_network_obj(e, xhr_vars))
            }) {
                xhr_vars.insert(f.name.clone());
            }
            for s in &f.body {
                scan_w3c_stmt(s, xhr_vars, cbs);
            }
        }
        _ => {}
    }
}

fn scan_w3c_expr(expr: &HirExpr, xhr_vars: &mut HashSet<String>, cbs: &mut HashSet<String>) {
    match expr {
        HirExpr::Call { callee, args, .. } => {
            if let HirExpr::Ident { name, .. } = callee.as_ref()
                && args
                    .iter()
                    .any(|a| expr_reads_w3c_network(&a.value, xhr_vars))
            {
                cbs.insert(name.clone());
            }
            for a in args {
                scan_w3c_expr(&a.value, xhr_vars, cbs);
            }
        }
        HirExpr::Closure { body, .. } => {
            for s in body {
                scan_w3c_stmt(s, xhr_vars, cbs);
            }
        }
        HirExpr::AssignExpr { value, .. } => scan_w3c_expr(value, xhr_vars, cbs),
        HirExpr::Binary { left, right, .. } => {
            scan_w3c_expr(left, xhr_vars, cbs);
            scan_w3c_expr(right, xhr_vars, cbs);
        }
        _ => {}
    }
}

fn expr_creates_w3c_network_obj(expr: &HirExpr, factories: &HashSet<String>) -> bool {
    match expr {
        HirExpr::Call { callee, .. } => {
            let leaf = match callee.as_ref() {
                HirExpr::Ident { name, .. } => name.as_str(),
                HirExpr::Field { field, .. } => field.as_str(),
                _ => "",
            };
            matches!(leaf, "XMLHttpRequest" | "fetch") || factories.contains(leaf)
        }
        _ => false,
    }
}

fn expr_reads_w3c_network(expr: &HirExpr, xhr_vars: &HashSet<String>) -> bool {
    match expr {
        HirExpr::Field { base, field, .. } => {
            if let HirExpr::Ident { name, .. } = base.as_ref() {
                if xhr_vars.contains(name) {
                    return true;
                }
                if name == "location" && matches!(field.as_str(), "search" | "hash" | "href") {
                    return true;
                }
            }
            expr_reads_w3c_network(base, xhr_vars)
        }
        HirExpr::Call { callee, args, .. } => {
            let leaf = match callee.as_ref() {
                HirExpr::Ident { name, .. } => name.as_str(),
                HirExpr::Field { field, .. } => field.as_str(),
                _ => "",
            };
            leaf == "fetch"
                || args
                    .iter()
                    .any(|a| expr_reads_w3c_network(&a.value, xhr_vars))
        }
        _ => false,
    }
}

fn push_entry(
    gf: &GraphFile,
    class_name: Option<&str>,
    f: &HirFn,
    kind: EntryKind,
    out: &mut Vec<ResolvedEntry>,
) {
    let fn_q = match class_name {
        Some(c) => format!("{c}.{}", f.name),
        None => f.name.clone(),
    };
    if out
        .iter()
        .any(|e| e.file_id == gf.file_id && e.entry.function == fn_q && e.entry.kind == kind)
    {
        return;
    }
    let source_expr = f
        .params
        .iter()
        .find(|p| p.name != "self" && p.name != "cls")
        .map(|p| p.name.clone())
        .unwrap_or_else(|| "entry".to_string());
    out.push(ResolvedEntry {
        file_id: gf.file_id,
        entry: EntryPoint {
            file: gf.path.clone(),
            function: fn_q,
            kind,
            source_expr,
            line: gf.line_of(f.span.start),
        },
        fn_name: f.name.clone(),
        class_name: class_name.map(ToOwned::to_owned),
    });
}

fn is_test_path(path: &str) -> bool {
    let lo = path.to_ascii_lowercase();
    lo.ends_with("_test.go")
        || lo.contains("/tests/")
        || lo.starts_with("tests/")
        || lo.contains("/test_")
        || lo.ends_with("_test.rs")
}
