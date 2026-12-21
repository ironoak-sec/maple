//! Purely structural, name-free entry-point discovery powered by `ironoak-ir::WorkspaceIr`.
//!
//! ZERO framework names, ZERO stdlib API lists, ZERO route or request field lists.
//! External boundaries `E` are derived strictly from the repository's call graph,
//! inheritance graph, symbol visibility/linkage, and `main`:
//!
//! 1. **External Callback Registration**: a repo function or class passed as an
//!    argument to an external/imported call (`ws.definitions(callee).is_empty()`),
//!    or a `static` C function referenced in a file-scope initializer/table.
//! 2. **External Decoration**: a function or method carrying an annotation/decorator
//!    not defined inside the repository.
//! 3. **Uncalled Public / Top-Level Entry Root**: ISO C `main`, non-`static` C
//!    functions, uncalled top-level functions with parameters, or non-private
//!    methods on class-only OOP types inheriting an external base class.

use std::collections::HashSet;

use ironoak_hir::{HirExpr, HirFn, HirStmt, HirTarget, HirVisibility};
use ironoak_ir::{CallTarget, FileId, SymbolKind, WorkspaceIr};

use crate::{
    EntryKind, EntryPoint, GraphConfig, GraphFile, ResolvedEntry, axioms, entry_kind_enabled,
};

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

            match gf.language {
                "c" | "cpp" => {
                    if !entry_kind_enabled(EntryKind::CEntryPoint, cfg) {
                        continue;
                    }
                    let is_std_entry = axioms::is_std_program_entry(&f.name);
                    let is_static = f.is_static;
                    let vtable_exported = is_static && file_scope_idents.contains(&f.name);
                    let cb_registered = registered_callbacks.contains(&f.name);
                    if is_std_entry
                        || vtable_exported
                        || cb_registered
                        || (!is_static && !has_internal_caller(ws, gf, f))
                    {
                        push_entry(gf, None, None, f, EntryKind::CEntryPoint, &mut out);
                    }
                }
                _ => {
                    if !entry_kind_enabled(EntryKind::HttpHandler, cfg) {
                        continue;
                    }
                    let has_non_self_param =
                        f.params.iter().any(|p| !axioms::is_receiver_ident(&p.name));
                    let is_cb = registered_callbacks.contains(&f.name);
                    let has_ext_decorator = has_external_decorator(f, ws);
                    let is_uncalled_root = has_non_self_param
                        && !f.name.starts_with('_')
                        && ws.callers(&f.name).is_empty();
                    if is_cb || has_ext_decorator || is_uncalled_root {
                        push_entry(gf, None, None, f, EntryKind::HttpHandler, &mut out);
                    }
                }
            }
        }

        for cls in &gf.hir.classes {
            let cls_registered = registered_callbacks.contains(&cls.name);
            let is_c_family = matches!(gf.language, "c" | "cpp");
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
                let is_private = m.visibility == HirVisibility::Private;
                let m_registered = registered_callbacks.contains(&m.name);
                let has_ext_decorator = has_external_decorator(m, ws);
                let is_external_override =
                    cls_inherits_external && !is_private && !m.is_constructor;
                if is_c_family {
                    if !entry_kind_enabled(EntryKind::CEntryPoint, cfg) {
                        continue;
                    }
                    if is_private || m.is_constructor {
                        continue;
                    }
                    if cls_registered
                        || m_registered
                        || has_ext_decorator
                        || is_external_override
                        || !has_internal_caller(ws, gf, m)
                    {
                        push_entry(
                            gf,
                            Some(cls.name.as_str()),
                            None,
                            m,
                            EntryKind::CEntryPoint,
                            &mut out,
                        );
                    }
                    continue;
                }
                let has_non_self_param =
                    m.params.iter().any(|p| !axioms::is_receiver_ident(&p.name));
                if !has_non_self_param {
                    continue;
                }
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

        if matches!(
            gf.language,
            "php" | "php_only" | "python" | "javascript" | "typescript" | "ruby"
        ) && !gf.hir.top_stmts.is_empty()
            && entry_kind_enabled(EntryKind::HttpHandler, cfg)
            && has_executable_top_stmt(&gf.hir.top_stmts)
        {
            let line = gf
                .hir
                .top_stmts
                .first()
                .map_or(1, |s| gf.line_of(s.span().start));
            out.push(ResolvedEntry {
                file_id: gf.file_id,
                entry: EntryPoint {
                    file: gf.path.clone(),
                    function: String::new(),
                    kind: EntryKind::HttpHandler,
                    source_expr: "entry".to_string(),
                    line,
                },
                fn_name: String::new(),
                class_name: None,
                local_fn: None,
            });
        }
    }

    out
}

/// Returns true iff `f` has at least one resolved internal caller in `ws`
/// other than a direct recursive self-call.
fn has_internal_caller(ws: &WorkspaceIr, gf: &GraphFile, f: &HirFn) -> bool {
    let fid = FileId(gf.file_id as u32);
    let Some(file_ir) = ws.file(fid) else {
        return false;
    };
    let matching_sym = file_ir
        .symbols
        .iter()
        .filter(|sym| {
            matches!(sym.kind, SymbolKind::Function | SymbolKind::Method) && sym.name == f.name
        })
        .min_by_key(|sym| {
            let ds = sym.span.start_byte.abs_diff(f.span.start);
            let de = sym.span.end_byte.abs_diff(f.span.end);
            ds.saturating_add(de)
        });
    let Some(sym) = matching_sym else {
        return false;
    };
    ws.resolved_callers(fid, sym.id)
        .into_iter()
        .any(|(caller_fid, call_id)| {
            let is_self_call = caller_fid == fid
                && ws
                    .file(caller_fid)
                    .and_then(|cf| cf.call(call_id))
                    .is_some_and(|call| call.enclosing_symbol == Some(sym.id));
            !is_self_call
        })
}

/// Pure graph query over `WorkspaceIr`: collects every symbol name passed as an
/// argument into ANY external/imported call (`CallTarget::External`).
fn collect_external_callbacks(ws: &WorkspaceIr) -> HashSet<String> {
    let mut out = HashSet::new();
    for file in &ws.files {
        for call in &file.calls {
            if !matches!(
                ws.call_target(file.file, call.id),
                CallTarget::External { .. }
            ) {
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
        !leaf.is_empty() && ws.definitions(leaf).is_empty()
    })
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

fn has_executable_top_stmt(stmts: &[HirStmt]) -> bool {
    stmts.iter().any(|s| match s {
        HirStmt::VarDecl { init: Some(e), .. } => !matches!(e, HirExpr::Lit { .. }),
        HirStmt::Assign { target, value, .. } => {
            !matches!(target, HirTarget::Ident(_)) || !matches!(value, HirExpr::Lit { .. })
        }
        HirStmt::Expr { expr, .. } => !matches!(expr, HirExpr::Lit { .. }),
        HirStmt::Return { .. }
        | HirStmt::Throw { .. }
        | HirStmt::If { .. }
        | HirStmt::Switch { .. }
        | HirStmt::Loop { .. }
        | HirStmt::Try { .. }
        | HirStmt::ScopedResource { .. }
        | HirStmt::Defer { .. } => true,
        HirStmt::Block { stmts: inner, .. } => has_executable_top_stmt(inner),
        HirStmt::Label {
            stmt: Some(inner), ..
        } => has_executable_top_stmt(std::slice::from_ref(inner.as_ref())),
        _ => false,
    })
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
        .unwrap_or_else(|| "entry".to_string());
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

fn is_test_path(path: &str) -> bool {
    let lo = path.to_ascii_lowercase();
    lo.ends_with("_test.go")
        || lo.contains("/tests/")
        || lo.starts_with("tests/")
        || lo.contains("/test_")
        || lo.ends_with("_test.rs")
}
