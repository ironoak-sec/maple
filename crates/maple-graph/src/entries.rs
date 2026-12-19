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
use maple_core::axioms;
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

        // Collect file-scope static C function references (genuine module-level vtables/ops structs,
        // NOT local function-pointer variables like `void (*fp)(int) = static_helper;`).
        let file_scope_idents = if matches!(gf.language, "c" | "cpp") {
            collect_top_stmt_idents(&gf.hir.top_stmts)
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

            // Nested externally-decorated or callback-registered local functions
            // (e.g. `def init(app): @app.route(...) def handler(): ...`).
            if entry_kind_enabled(EntryKind::HttpHandler, cfg) {
                let nctx = NestedEntryCtx {
                    gf,
                    class_name: None,
                    outer_fn: &f.name,
                    registered_callbacks: &registered_callbacks,
                    ws,
                    cfg,
                };
                collect_nested_entries(&nctx, &f.body, &mut out);
            }

            if w3c_net_cbs.contains(&f.name) && entry_kind_enabled(EntryKind::NetworkHandler, cfg) {
                push_entry(gf, None, None, f, EntryKind::NetworkHandler, &mut out);
                continue;
            }

            match gf.language {
                "c" | "cpp" => {
                    if !entry_kind_enabled(EntryKind::CEntryPoint, cfg) {
                        continue;
                    }
                    let is_std_entry = axioms::is_std_program_entry(&f.name);
                    let header_line = gf.line_text(gf.line_of(f.span.start)).trim_start();
                    let is_static = axioms::is_c_static_header(header_line);
                    let vtable_exported = is_static && file_scope_idents.contains(&f.name);
                    let cb_registered = registered_callbacks.contains(&f.name);
                    if is_std_entry || !is_static || vtable_exported || cb_registered {
                        push_entry(gf, None, None, f, EntryKind::CEntryPoint, &mut out);
                    }
                }
                _ => {
                    if !entry_kind_enabled(EntryKind::HttpHandler, cfg) {
                        continue;
                    }
                    let has_non_self_param =
                        f.params.iter().any(|p| !axioms::is_receiver_ident(&p.name));
                    let has_body_boundary = stmts_have_external_boundary(&f.body, gf.language, ws);
                    if !has_non_self_param && !has_body_boundary {
                        continue;
                    }
                    let is_cb = registered_callbacks.contains(&f.name);
                    let has_ext_decorator = has_external_decorator(f, ws);
                    let is_uncalled_root =
                        !f.name.starts_with('_') && ws.callers(&f.name).is_empty();
                    if is_cb || has_ext_decorator || is_uncalled_root {
                        push_entry(gf, None, None, f, EntryKind::HttpHandler, &mut out);
                    }
                }
            }
        }

        // Top-level executable script bodies (PHP/Python/JS/Ruby/Bash scripts with external I/O or superglobals).
        if !gf.hir.top_stmts.is_empty()
            && !matches!(gf.language, "c" | "cpp")
            && entry_kind_enabled(EntryKind::HttpHandler, cfg)
            && stmts_have_external_boundary(&gf.hir.top_stmts, gf.language, ws)
        {
            let first_line = gf.line_of(gf.hir.top_stmts[0].span().start);
            out.push(ResolvedEntry {
                file_id: gf.file_id,
                entry: EntryPoint {
                    file: gf.path.clone(),
                    function: gf.path.clone(),
                    kind: EntryKind::HttpHandler,
                    source_expr: "boundary".to_string(),
                    line: first_line,
                },
                fn_name: String::new(),
                class_name: None,
                local_fn: None,
            });
        }

        // Class methods: external boundary ONLY when registered, externally decorated,
        // or a non-private method on a class inheriting from an external superclass/interface.
        for cls in &gf.hir.classes {
            let cls_registered = registered_callbacks.contains(&cls.name);
            let cls_inherits_external = axioms::is_class_only_entry_lang(gf.language)
                && cls.bases.iter().any(|b| {
                    let leaf = b.rsplit(['.', ':', '\\']).next().unwrap_or(b);
                    !leaf.is_empty() && ws.definitions(leaf).is_empty()
                });
            for m in &cls.methods {
                if !cfg.include_tests && m.is_test {
                    continue;
                }
                if m.name.is_empty() || m.name.starts_with('_') {
                    continue;
                }
                let header_line = gf.line_text(gf.line_of(m.span.start)).trim_start();
                let is_private = axioms::is_oop_private_header(header_line);
                let has_non_self_param =
                    m.params.iter().any(|p| !axioms::is_receiver_ident(&p.name));
                let has_body_boundary = stmts_have_external_boundary(&m.body, gf.language, ws);
                if !has_non_self_param && !has_body_boundary {
                    continue;
                }
                let m_registered = registered_callbacks.contains(&m.name);
                let has_ext_decorator = has_external_decorator(m, ws);
                let is_external_override =
                    cls_inherits_external && !is_private && !m.is_constructor;
                if (cls_registered || m_registered || has_ext_decorator || is_external_override)
                    && entry_kind_enabled(EntryKind::HttpHandler, cfg)
                {
                    push_entry(
                        gf,
                        Some(cls.name.as_str()),
                        None,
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
        if axioms::is_lang_metadata_attr(leaf) {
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
            axioms::is_w3c_network_api(leaf) || factories.contains(leaf)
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
                if axioms::is_w3c_location_source(name, field) {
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
            axioms::is_w3c_network_api(leaf)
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
    outer_fn_for_local: Option<&str>,
    f: &HirFn,
    kind: EntryKind,
    out: &mut Vec<ResolvedEntry>,
) {
    let fn_q = match (class_name, outer_fn_for_local) {
        (Some(c), Some(outer)) => format!("{c}.{outer}.{}", f.name),
        (Some(c), None) => format!("{c}.{}", f.name),
        (None, Some(outer)) => format!("{outer}.{}", f.name),
        (None, None) => f.name.clone(),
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
        .find(|p| !axioms::is_receiver_ident(&p.name))
        .map(|p| p.name.clone())
        .unwrap_or_else(|| "boundary".to_string());
    let (fn_name, local_fn) = match outer_fn_for_local {
        Some(outer) => (outer.to_string(), Some(f.name.clone())),
        None => (f.name.clone(), None),
    };
    out.push(ResolvedEntry {
        file_id: gf.file_id,
        entry: EntryPoint {
            file: gf.path.clone(),
            function: fn_q,
            kind,
            source_expr,
            line: gf.line_of(f.span.start),
        },
        fn_name,
        class_name: class_name.map(ToOwned::to_owned),
        local_fn,
    });
}

struct NestedEntryCtx<'a> {
    gf: &'a GraphFile,
    class_name: Option<&'a str>,
    outer_fn: &'a str,
    registered_callbacks: &'a HashSet<String>,
    ws: &'a WorkspaceIr,
    cfg: &'a GraphConfig,
}

fn collect_nested_entries(
    nctx: &NestedEntryCtx<'_>,
    stmts: &[HirStmt],
    out: &mut Vec<ResolvedEntry>,
) {
    for s in stmts {
        match s {
            HirStmt::LocalFn(inner) => {
                if !nctx.cfg.include_tests && inner.is_test {
                    continue;
                }
                if inner.name.is_empty() {
                    continue;
                }
                let is_cb = nctx.registered_callbacks.contains(&inner.name);
                let has_ext_dec = has_external_decorator(inner, nctx.ws);
                if is_cb || has_ext_dec {
                    push_entry(
                        nctx.gf,
                        nctx.class_name,
                        Some(nctx.outer_fn),
                        inner,
                        EntryKind::HttpHandler,
                        out,
                    );
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_nested_entries(nctx, then_body, out);
                collect_nested_entries(nctx, else_body, out);
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. } => {
                collect_nested_entries(nctx, inner, out);
            }
            _ => {}
        }
    }
}

fn collect_top_stmt_idents(stmts: &[HirStmt]) -> HashSet<String> {
    let mut out = HashSet::new();
    for s in stmts {
        collect_stmt_idents(s, &mut out, 0);
    }
    out
}

fn collect_stmt_idents(stmt: &HirStmt, out: &mut HashSet<String>, depth: usize) {
    if depth > 64 {
        return;
    }
    match stmt {
        HirStmt::VarDecl { init: Some(e), .. }
        | HirStmt::Assign { value: e, .. }
        | HirStmt::Expr { expr: e, .. } => collect_expr_idents(e, out, depth + 1),
        HirStmt::Block { stmts, .. } => {
            for s in stmts {
                collect_stmt_idents(s, out, depth + 1);
            }
        }
        _ => {}
    }
}

fn collect_expr_idents(expr: &HirExpr, out: &mut HashSet<String>, depth: usize) {
    if depth > 64 {
        return;
    }
    match expr {
        HirExpr::Ident { name, .. } => {
            out.insert(name.clone());
        }
        HirExpr::List { elements, .. } => {
            for e in elements {
                collect_expr_idents(e, out, depth + 1);
            }
        }
        HirExpr::Map { entries, .. } => {
            for (k, v) in entries {
                if let Some(ke) = k {
                    collect_expr_idents(ke, out, depth + 1);
                }
                collect_expr_idents(v, out, depth + 1);
            }
        }
        HirExpr::Call { callee, args, .. } => {
            collect_expr_idents(callee, out, depth + 1);
            for a in args {
                collect_expr_idents(&a.value, out, depth + 1);
            }
        }
        HirExpr::AddressOf { expr: inner, .. } | HirExpr::Cast { expr: inner, .. } => {
            collect_expr_idents(inner, out, depth + 1);
        }
        HirExpr::AssignExpr { value, .. } => collect_expr_idents(value, out, depth + 1),
        _ => {}
    }
}

/// Checks structurally whether statements read from an external boundary
/// (PHP superglobals, ISO/POSIX env/stdin I/O, or imported/undefined external objects).
fn stmts_have_external_boundary(stmts: &[HirStmt], lang: &str, ws: &WorkspaceIr) -> bool {
    stmts
        .iter()
        .any(|s| stmt_has_external_boundary(s, lang, ws, 0))
}

fn stmt_has_external_boundary(stmt: &HirStmt, lang: &str, ws: &WorkspaceIr, depth: usize) -> bool {
    if depth > 48 {
        return false;
    }
    match stmt {
        HirStmt::VarDecl { init: Some(e), .. }
        | HirStmt::Assign { value: e, .. }
        | HirStmt::Expr { expr: e, .. }
        | HirStmt::Return { value: Some(e), .. } => {
            expr_has_external_boundary(e, lang, ws, depth + 1)
        }
        HirStmt::If {
            cond,
            then_body,
            else_body,
            ..
        } => {
            expr_has_external_boundary(cond, lang, ws, depth + 1)
                || then_body
                    .iter()
                    .any(|s| stmt_has_external_boundary(s, lang, ws, depth + 1))
                || else_body
                    .iter()
                    .any(|s| stmt_has_external_boundary(s, lang, ws, depth + 1))
        }
        HirStmt::Switch {
            scrutinee,
            arms,
            default,
            ..
        } => {
            expr_has_external_boundary(scrutinee, lang, ws, depth + 1)
                || arms.iter().any(|a| {
                    a.body
                        .iter()
                        .any(|s| stmt_has_external_boundary(s, lang, ws, depth + 1))
                })
                || default
                    .iter()
                    .any(|s| stmt_has_external_boundary(s, lang, ws, depth + 1))
        }
        HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => body
            .iter()
            .any(|s| stmt_has_external_boundary(s, lang, ws, depth + 1)),
        HirStmt::Try {
            body,
            catches,
            finally,
            ..
        } => {
            body.iter()
                .any(|s| stmt_has_external_boundary(s, lang, ws, depth + 1))
                || catches.iter().any(|c| {
                    c.body
                        .iter()
                        .any(|s| stmt_has_external_boundary(s, lang, ws, depth + 1))
                })
                || finally
                    .iter()
                    .any(|s| stmt_has_external_boundary(s, lang, ws, depth + 1))
        }
        _ => false,
    }
}

fn expr_has_external_boundary(expr: &HirExpr, lang: &str, ws: &WorkspaceIr, depth: usize) -> bool {
    if depth > 48 {
        return false;
    }
    match expr {
        HirExpr::Ident { name, .. } => {
            matches!(lang, "php" | "php_only") && axioms::is_php_superglobal(name)
        }
        HirExpr::Call { callee, args, .. } => {
            let leaf = match callee.as_ref() {
                HirExpr::Ident { name, .. } => name.as_str(),
                HirExpr::Field { field, .. } => field.as_str(),
                _ => "",
            };
            let qual = expr_qual_name(callee);
            if axioms::is_stdlib_env_or_stdin_read(leaf, &qual)
                || axioms::is_c_io_buf_read(leaf)
                || axioms::is_c_scanf(leaf)
                || axioms::is_posix_fd_read(leaf)
            {
                return true;
            }
            if let HirExpr::Field { base, .. } = callee.as_ref() {
                let root = root_ident(base);
                if let Some(r) = root
                    && !axioms::is_receiver_ident(r)
                    && ws.definitions(r).is_empty()
                {
                    return true;
                }
            }
            expr_has_external_boundary(callee, lang, ws, depth + 1)
                || args
                    .iter()
                    .any(|a| expr_has_external_boundary(&a.value, lang, ws, depth + 1))
        }
        HirExpr::Field { base, .. } => {
            if let Some(r) = root_ident(base)
                && matches!(lang, "php" | "php_only")
                && axioms::is_php_superglobal(r)
            {
                return true;
            }
            expr_has_external_boundary(base, lang, ws, depth + 1)
        }
        HirExpr::Index { base, index, .. } => {
            expr_has_external_boundary(base, lang, ws, depth + 1)
                || expr_has_external_boundary(index, lang, ws, depth + 1)
        }
        HirExpr::Binary { left, right, .. } => {
            expr_has_external_boundary(left, lang, ws, depth + 1)
                || expr_has_external_boundary(right, lang, ws, depth + 1)
        }
        HirExpr::Template { parts, .. } => parts.iter().any(|p| {
            matches!(p, ironoak_hir::HirTemplatePart::Expr(e) if expr_has_external_boundary(e, lang, ws, depth + 1))
        }),
        HirExpr::Cast { expr: inner, .. }
        | HirExpr::Unary { operand: inner, .. }
        | HirExpr::AssignExpr { value: inner, .. } => {
            expr_has_external_boundary(inner, lang, ws, depth + 1)
        }
        _ => false,
    }
}

fn root_ident(expr: &HirExpr) -> Option<&str> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.as_str()),
        HirExpr::Field { base, .. } | HirExpr::Index { base, .. } => root_ident(base),
        _ => None,
    }
}

fn expr_qual_name(expr: &HirExpr) -> String {
    match expr {
        HirExpr::Ident { name, .. } => name.clone(),
        HirExpr::Field { base, field, .. } => {
            let b = expr_qual_name(base);
            if b.is_empty() {
                field.clone()
            } else {
                format!("{b}.{field}")
            }
        }
        _ => String::new(),
    }
}

fn is_test_path(path: &str) -> bool {
    let lo = path.to_ascii_lowercase();
    lo.ends_with("_test.go")
        || lo.contains("/tests/")
        || lo.starts_with("tests/")
        || lo.contains("/test_")
        || lo.ends_with("_test.rs")
}
