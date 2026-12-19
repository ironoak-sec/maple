//! Untrusted `ProofObject` Generator (`maple-prover`).
//!
//! `maple-prover` holds NO [`maple_core::OracleMint`] and performs NO trusted
//! verification. It inspects each structural entry point `E` in [`CodeGraph`],
//! synthesizes concrete [`ProofObject`] candidates `(entry, concrete_inputs, target_line)`,
//! and submits every candidate to Hard Gate 1 ([`maple_oracle::verify_proof`]).
//!
//! Contains **zero** third-party framework names.

#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::time::Instant;

use ironoak_hir::{
    BinOp, HirExpr, HirFn, HirStmt, HirTarget, classify_type, parse_c_fixed_array_len,
};
use maple_core::axioms;
use maple_core::{
    ConcreteVal, EntryKind, Finding, LangSpec, ProofObject, ScanReport, ViolationKind,
};
use maple_graph::{CodeGraph, GraphFile, ResolvedEntry};

const MAX_AST_WALK_DEPTH: usize = 64;

/// Shared counters updated while submitting `ProofObject`s to `maple-oracle`.
struct ProveCtx {
    candidates_checked: usize,
    candidates_refuted: usize,
    findings: Vec<Finding>,
    seen: HashSet<(String, u32, ViolationKind)>,
}

impl ProveCtx {
    fn new() -> Self {
        Self {
            candidates_checked: 0,
            candidates_refuted: 0,
            findings: Vec::new(),
            seen: HashSet::new(),
        }
    }

    fn submit(&mut self, graph: &CodeGraph, proof: ProofObject) {
        let Some(gf) = graph.files.get(proof.file_id) else {
            return;
        };
        let key = (gf.path.clone(), proof.target_line, proof.claimed_violation);
        if self.seen.contains(&key) {
            return;
        }
        self.candidates_checked += 1;
        match maple_oracle::verify_proof(graph, &proof) {
            Some(witness) => {
                let file = witness
                    .path()
                    .last()
                    .map(|s| s.file.clone())
                    .unwrap_or_else(|| gf.path.clone());
                let line = witness
                    .path()
                    .last()
                    .map(|s| s.line)
                    .unwrap_or(proof.target_line);
                let snippet = witness
                    .path()
                    .last()
                    .map(|s| s.snippet.clone())
                    .unwrap_or_else(|| gf.line_text(line).trim().to_string());
                self.seen
                    .insert((file.clone(), line, proof.claimed_violation));
                self.seen.insert(key);
                self.findings.push(Finding {
                    file,
                    line,
                    snippet,
                    witness,
                });
            }
            None => {
                self.candidates_refuted += 1;
            }
        }
    }
}

/// Synthesizes concrete [`ProofObject`]s from [`CodeGraph`] and verifies every
/// one through Hard Gate 1 ([`maple_oracle::verify_proof`]).
pub fn prove_workspace(graph: &CodeGraph) -> ScanReport {
    let start = Instant::now();
    let mut ctx = ProveCtx::new();

    for resolved in &graph.entries {
        let Some(gf) = graph.files.get(resolved.file_id) else {
            continue;
        };
        let Some((hir_fn, body)) = graph.get_entry_body(
            resolved.file_id,
            resolved.class_name.as_deref(),
            &resolved.fn_name,
            resolved.local_fn.as_deref(),
        ) else {
            continue;
        };
        let spec = LangSpec::for_language(gf.language);

        match resolved.entry.kind {
            EntryKind::HttpHandler | EntryKind::NetworkHandler | EntryKind::CliEntry => {
                propose_web_and_script_proofs(graph, gf, resolved, hir_fn, body, spec, &mut ctx);
            }
            EntryKind::CEntryPoint => {
                if let Some(f) = hir_fn {
                    propose_c_proofs(graph, gf, resolved, f, spec, &mut ctx);
                }
            }
        }
    }

    ctx.findings.sort_by(|a, b| {
        a.file
            .cmp(&b.file)
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.rule_id().cmp(b.rule_id()))
    });

    ScanReport {
        files_scanned: graph.files.len(),
        entries_discovered: graph.entries.len(),
        candidates_checked: ctx.candidates_checked,
        candidates_refuted: ctx.candidates_refuted,
        elapsed_ms: start.elapsed().as_millis() as u64,
        findings: ctx.findings,
    }
}

/// Target sites discovered syntactically inside an entry function (and 2-hop repo callees).
#[derive(Default)]
struct SiteSummary {
    ext_call_lines: Vec<u32>,
    redirect_lines: Vec<u32>,
    inner_html_lines: Vec<u32>,
    shell_lines: Vec<u32>,
    eval_lines: Vec<u32>,
    file_lines: Vec<u32>,
    div_lines: Vec<u32>,
    deref_lines: Vec<u32>,
    free_lines: Vec<u32>,
    index_write_lines: Vec<u32>,
    index_read_lines: Vec<u32>,
    arith_lines: Vec<u32>,
    alloc_count: usize,
    array_caps: Vec<usize>,
    has_uninit_decl: bool,
    has_io_read: bool,
    has_c_mem_write: bool,
    read_lines: Vec<u32>,
}

fn collect_sites(
    graph: &CodeGraph,
    file_id: usize,
    stmts: &[HirStmt],
    out: &mut SiteSummary,
    call_depth: usize,
    ast_depth: usize,
) {
    if ast_depth >= MAX_AST_WALK_DEPTH {
        return;
    }
    let gf = &graph.files[file_id];
    for stmt in stmts {
        let line = gf.line_of(stmt.span().start);
        match stmt {
            HirStmt::VarDecl {
                target, ty, init, ..
            } => {
                if let HirTarget::Ident(var) = target {
                    if let Some(cap) = parse_c_fixed_array_len(gf.line_text(line), var) {
                        out.array_caps.push(cap);
                    }
                    if init.is_none()
                        && ty
                            .as_deref()
                            .is_some_and(|t| classify_type(gf.language, t).is_primitive_scalar())
                        && !gf.line_text(line).contains('[')
                    {
                        out.has_uninit_decl = true;
                    }
                }
                if let Some(expr) = init {
                    collect_expr_sites(graph, file_id, expr, line, out, call_depth, ast_depth + 1);
                }
            }
            HirStmt::Assign { target, value, .. } => {
                collect_expr_sites(graph, file_id, value, line, out, call_depth, ast_depth + 1);
                match target {
                    HirTarget::Ident(_) => {
                        if gf.line_text(line).trim_start().starts_with('*') {
                            out.deref_lines.push(line);
                        }
                    }
                    HirTarget::Field { base, field } => {
                        let base_ident = match base.as_ref() {
                            HirExpr::Ident { name, .. } => Some(name.as_str()),
                            _ => None,
                        };
                        if axioms::is_w3c_dom_html_prop(field) {
                            out.inner_html_lines.push(line);
                        } else if axioms::is_w3c_redirect_target(gf.language, base_ident, field) {
                            out.redirect_lines.push(line);
                        } else {
                            out.deref_lines.push(line);
                        }
                    }
                    HirTarget::Index { index, .. } => {
                        if let HirExpr::Lit {
                            value: ironoak_hir::HirLiteral::Str(k),
                            ..
                        } = index.as_ref()
                            && axioms::is_rfc9110_location_header(k)
                        {
                            out.redirect_lines.push(line);
                        }
                        out.index_write_lines.push(line);
                        out.deref_lines.push(line);
                        collect_expr_sites(
                            graph,
                            file_id,
                            index,
                            line,
                            out,
                            call_depth,
                            ast_depth + 1,
                        );
                    }
                    _ => {}
                }
            }
            HirStmt::Expr { expr, .. } => {
                collect_expr_sites(graph, file_id, expr, line, out, call_depth, ast_depth + 1);
            }
            HirStmt::Return { value: Some(e), .. } => {
                collect_expr_sites(graph, file_id, e, line, out, call_depth, ast_depth + 1);
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_expr_sites(graph, file_id, cond, line, out, call_depth, ast_depth + 1);
                collect_sites(graph, file_id, then_body, out, call_depth, ast_depth + 1);
                collect_sites(graph, file_id, else_body, out, call_depth, ast_depth + 1);
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                collect_expr_sites(
                    graph,
                    file_id,
                    scrutinee,
                    line,
                    out,
                    call_depth,
                    ast_depth + 1,
                );
                for arm in arms {
                    collect_sites(graph, file_id, &arm.body, out, call_depth, ast_depth + 1);
                }
                collect_sites(graph, file_id, default, out, call_depth, ast_depth + 1);
            }
            HirStmt::Loop {
                init,
                cond,
                update,
                body,
                ..
            } => {
                if let Some(i) = init {
                    collect_sites(
                        graph,
                        file_id,
                        std::slice::from_ref(i.as_ref()),
                        out,
                        call_depth,
                        ast_depth + 1,
                    );
                }
                if let Some(c) = cond {
                    collect_expr_sites(graph, file_id, c, line, out, call_depth, ast_depth + 1);
                }
                if let Some(u) = update {
                    collect_sites(
                        graph,
                        file_id,
                        std::slice::from_ref(u.as_ref()),
                        out,
                        call_depth,
                        ast_depth + 1,
                    );
                }
                collect_sites(graph, file_id, body, out, call_depth, ast_depth + 1);
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                collect_sites(graph, file_id, body, out, call_depth, ast_depth + 1);
                for c in catches {
                    collect_sites(graph, file_id, &c.body, out, call_depth, ast_depth + 1);
                }
                collect_sites(graph, file_id, finally, out, call_depth, ast_depth + 1);
            }
            HirStmt::Block { stmts: inner, .. } => {
                collect_sites(graph, file_id, inner, out, call_depth, ast_depth + 1);
            }
            _ => {}
        }
    }
}

fn collect_expr_sites(
    graph: &CodeGraph,
    file_id: usize,
    expr: &HirExpr,
    line: u32,
    out: &mut SiteSummary,
    call_depth: usize,
    ast_depth: usize,
) {
    if ast_depth >= MAX_AST_WALK_DEPTH {
        return;
    }
    let lang = graph.files[file_id].language;
    match expr {
        HirExpr::Ident { .. } => {
            if out.has_uninit_decl {
                out.read_lines.push(line);
            }
        }
        HirExpr::Deref { expr: inner, .. } => {
            out.deref_lines.push(line);
            collect_expr_sites(graph, file_id, inner, line, out, call_depth, ast_depth + 1);
        }
        HirExpr::Field { base, .. } => {
            out.deref_lines.push(line);
            collect_expr_sites(graph, file_id, base, line, out, call_depth, ast_depth + 1);
        }
        HirExpr::Index { base, index, .. } => {
            out.index_read_lines.push(line);
            out.deref_lines.push(line);
            collect_expr_sites(graph, file_id, base, line, out, call_depth, ast_depth + 1);
            collect_expr_sites(graph, file_id, index, line, out, call_depth, ast_depth + 1);
        }
        HirExpr::Binary {
            op, left, right, ..
        } => {
            if matches!(op, BinOp::Div | BinOp::Mod) {
                out.div_lines.push(line);
            }
            if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
                out.arith_lines.push(line);
            }
            collect_expr_sites(graph, file_id, left, line, out, call_depth, ast_depth + 1);
            collect_expr_sites(graph, file_id, right, line, out, call_depth, ast_depth + 1);
        }
        HirExpr::Unary { operand, .. } | HirExpr::Cast { expr: operand, .. } => {
            collect_expr_sites(
                graph,
                file_id,
                operand,
                line,
                out,
                call_depth,
                ast_depth + 1,
            );
        }
        HirExpr::AssignExpr { target, value, .. } => {
            if let HirTarget::Field { field, .. } = target
                && axioms::is_w3c_dom_html_prop(field)
            {
                out.inner_html_lines.push(line);
            }
            collect_expr_sites(graph, file_id, value, line, out, call_depth, ast_depth + 1);
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_expr_sites(graph, file_id, cond, line, out, call_depth, ast_depth + 1);
            collect_expr_sites(
                graph,
                file_id,
                then_expr,
                line,
                out,
                call_depth,
                ast_depth + 1,
            );
            collect_expr_sites(
                graph,
                file_id,
                else_expr,
                line,
                out,
                call_depth,
                ast_depth + 1,
            );
        }
        HirExpr::Call {
            callee,
            args,
            is_new,
            ..
        } => {
            for a in args {
                collect_expr_sites(
                    graph,
                    file_id,
                    &a.value,
                    line,
                    out,
                    call_depth,
                    ast_depth + 1,
                );
            }
            if let HirExpr::Field { base, .. } = callee.as_ref() {
                collect_expr_sites(graph, file_id, base, line, out, call_depth, ast_depth + 1);
            }
            let leaf = callee_leaf(callee);
            let qual = callee_qual(callee);
            let is_method = !*is_new && matches!(callee.as_ref(), HirExpr::Field { .. });

            if axioms::is_c_io_buf_read(leaf)
                || axioms::is_posix_fd_read(leaf)
                || axioms::is_c_scanf(leaf)
                || axioms::is_stdlib_env_or_stdin_read(leaf, &qual)
            {
                out.has_io_read = true;
                if axioms::is_c_io_buf_read(leaf)
                    || axioms::is_posix_fd_read(leaf)
                    || axioms::is_c_scanf(leaf)
                {
                    out.has_c_mem_write = true;
                    out.index_write_lines.push(line);
                    out.deref_lines.push(line);
                }
            }

            if axioms::is_c_allocator(leaf) || axioms::is_c_file_open(leaf) {
                out.alloc_count += 1;
                if axioms::is_c_file_open(leaf) {
                    out.file_lines.push(line);
                }
            } else if axioms::is_c_free(leaf) || axioms::is_c_file_close(leaf) {
                out.free_lines.push(line);
            } else if axioms::is_c_mem_op(leaf) {
                out.deref_lines.push(line);
                out.has_c_mem_write = true;
                if axioms::is_c_strcpy(leaf)
                    || axioms::is_c_bounded_mem_op(leaf)
                    || axioms::is_c_sprintf(leaf)
                {
                    out.index_write_lines.push(line);
                }
            } else if axioms::is_stdlib_code_eval(lang, leaf, is_method) {
                out.eval_lines.push(line);
            } else if axioms::is_stdlib_shell_call(lang, leaf, &qual) {
                out.shell_lines.push(line);
            } else if axioms::is_stdlib_file_fn(lang, leaf, &qual, is_method)
                || (axioms::is_stdlib_file_method(leaf) && is_method)
            {
                out.file_lines.push(line);
            } else if axioms::is_w3c_document_write(&qual)
                || axioms::is_stdlib_raw_output_sink(lang, leaf, &qual)
            {
                out.inner_html_lines.push(line);
            } else if call_depth < 2
                && let HirExpr::Ident { name, .. } = callee.as_ref()
                && let Some((cfid, cfn)) = graph.resolve_fn(file_id, name)
            {
                collect_sites(graph, cfid, &cfn.body, out, call_depth + 1, ast_depth + 1);
            } else if call_depth < 2
                && is_method
                && let Some((cfid, _, cm)) = graph.resolve_method(file_id, None, leaf)
            {
                collect_sites(graph, cfid, &cm.body, out, call_depth + 1, ast_depth + 1);
            } else if !args.is_empty() {
                out.ext_call_lines.push(line);
                if args.first().is_some_and(|a| {
                    matches!(
                        &a.value,
                        HirExpr::Lit {
                            value: ironoak_hir::HirLiteral::Str(s),
                            ..
                        } if axioms::is_rfc9110_location_header(s)
                    )
                }) {
                    out.redirect_lines.push(line);
                }
            }
        }
        _ => {}
    }
}

fn propose_web_and_script_proofs(
    graph: &CodeGraph,
    _gf: &GraphFile,
    resolved: &ResolvedEntry,
    hir_fn: Option<&HirFn>,
    body: &[HirStmt],
    spec: LangSpec,
    ctx: &mut ProveCtx,
) {
    let mut sites = SiteSummary::default();
    collect_sites(graph, resolved.file_id, body, &mut sites, 0, 0);

    let params: Vec<String> = hir_fn
        .map(|f| {
            f.params
                .iter()
                .filter(|p| !axioms::is_receiver_ident(&p.name))
                .map(|p| p.name.clone())
                .collect()
        })
        .unwrap_or_default();

    let make_inputs = |val: &str, as_record: bool| -> Vec<(String, ConcreteVal)> {
        let cv = if as_record {
            ConcreteVal::Record(Box::new(ConcreteVal::Str(val.to_string())))
        } else {
            ConcreteVal::Str(val.to_string())
        };
        params.iter().map(|p| (p.clone(), cv.clone())).collect()
    };

    let shapes: &[bool] = if params.is_empty() {
        &[false]
    } else {
        match resolved.entry.kind {
            EntryKind::NetworkHandler => &[false, true],
            _ => &[true, false],
        }
    };

    let submit_p1 =
        |ctx: &mut ProveCtx, line: u32, kind: ViolationKind, benign: &str, attack: &str| {
            for &as_rec in shapes {
                ctx.submit(
                    graph,
                    ProofObject {
                        file_id: resolved.file_id,
                        entry: resolved.entry.clone(),
                        fn_name: resolved.fn_name.clone(),
                        class_name: resolved.class_name.clone(),
                        local_fn: resolved.local_fn.clone(),
                        inputs: make_inputs(benign, as_rec),
                        attack_inputs: Some(make_inputs(attack, as_rec)),
                        boundary_val: Some(ConcreteVal::Str(benign.to_string())),
                        attack_boundary_val: Some(ConcreteVal::Str(attack.to_string())),
                        fail_alloc_at: None,
                        pp_env: Vec::new(),
                        target_line: line,
                        claimed_violation: kind,
                    },
                );
            }
        };

    // 1. P1 SQLi & XSS on external calls
    for &line in dedup_lines(&sites.ext_call_lines).iter() {
        for atk in ["' OR 1=1--", "1 OR 1=1"] {
            submit_p1(ctx, line, ViolationKind::SqlInjection, "mapleval1", atk);
        }
        submit_p1(
            ctx,
            line,
            ViolationKind::CrossSiteScripting,
            "mapleval1",
            "<script>maple_xss()</script>",
        );
    }

    // 2. P1 Open Redirect on RFC 9110 `Location` header / W3C `location` sinks
    for &line in dedup_lines(&sites.redirect_lines).iter() {
        submit_p1(
            ctx,
            line,
            ViolationKind::OpenRedirect,
            "/dashboard",
            "https://evil.example/phish",
        );
    }

    // 3. P1 W3C DOM / Raw HTML XSS (`innerHTML` / `outerHTML` / `document.write` / `echo` / `PrintWriter`)
    for &line in dedup_lines(&sites.inner_html_lines).iter() {
        submit_p1(
            ctx,
            line,
            ViolationKind::CrossSiteScripting,
            "mapleval1",
            "<script>maple_xss()</script>",
        );
    }

    // 4. P1 Shell Command Injection
    for &line in dedup_lines(&sites.shell_lines).iter() {
        submit_p1(
            ctx,
            line,
            ViolationKind::CommandInjection,
            "mapleval1",
            "a; id #",
        );
    }

    // 5. P1 Dynamic Code Evaluation
    for &line in dedup_lines(&sites.eval_lines).iter() {
        submit_p1(
            ctx,
            line,
            ViolationKind::CodeInjection,
            "mapleval1",
            "1; __pwn__()",
        );
    }

    // 6. P1 Path Traversal
    for &line in dedup_lines(&sites.file_lines).iter() {
        submit_p1(
            ctx,
            line,
            ViolationKind::PathTraversal,
            "report.txt",
            "../../../../etc/passwd",
        );
    }

    // 7. P3 Division-by-Zero on web numeric inputs (`d = "0"`)
    if spec.has_div_by_zero_trap {
        for &line in dedup_lines(&sites.div_lines).iter() {
            for &as_rec in shapes {
                ctx.submit(
                    graph,
                    ProofObject {
                        file_id: resolved.file_id,
                        entry: resolved.entry.clone(),
                        fn_name: resolved.fn_name.clone(),
                        class_name: resolved.class_name.clone(),
                        local_fn: resolved.local_fn.clone(),
                        inputs: make_inputs("0", as_rec),
                        attack_inputs: None,
                        boundary_val: Some(ConcreteVal::Str("0".to_string())),
                        attack_boundary_val: None,
                        fail_alloc_at: None,
                        pp_env: Vec::new(),
                        target_line: line,
                        claimed_violation: ViolationKind::DivisionByZero,
                    },
                );
            }
        }
    }
}

fn propose_c_proofs(
    graph: &CodeGraph,
    gf: &GraphFile,
    resolved: &ResolvedEntry,
    hir_fn: &HirFn,
    spec: LangSpec,
    ctx: &mut ProveCtx,
) {
    let mut sites = SiteSummary::default();
    collect_sites(graph, resolved.file_id, &hir_fn.body, &mut sites, 0, 0);

    let int_params: Vec<String> = hir_fn
        .params
        .iter()
        .filter(|p| classify_type(gf.language, p.ty.as_deref().unwrap_or("")).is_signed_int32())
        .map(|p| p.name.clone())
        .collect();
    let ptr_params: Vec<String> = hir_fn
        .params
        .iter()
        .filter(|p| p.ty.as_deref().is_some_and(|t| t.contains('*')))
        .map(|p| p.name.clone())
        .collect();

    let default_inputs: Vec<(String, ConcreteVal)> = int_params
        .iter()
        .map(|p| (p.clone(), ConcreteVal::Int(1)))
        .collect();

    // 1. P2 Use-After-Free & Double-Free (only if `free`/`fclose` exists!)
    if !sites.free_lines.is_empty() {
        for &line in dedup_lines(&sites.deref_lines).iter() {
            ctx.submit(
                graph,
                ProofObject {
                    file_id: resolved.file_id,
                    entry: resolved.entry.clone(),
                    fn_name: resolved.fn_name.clone(),
                    class_name: resolved.class_name.clone(),
                    local_fn: None,
                    inputs: default_inputs.clone(),
                    attack_inputs: None,
                    boundary_val: Some(ConcreteVal::Int(1)),
                    attack_boundary_val: None,
                    fail_alloc_at: None,
                    pp_env: Vec::new(),
                    target_line: line,
                    claimed_violation: ViolationKind::UseAfterFree,
                },
            );
        }
        if sites.free_lines.len() >= 2 {
            for &line in dedup_lines(&sites.free_lines).iter() {
                ctx.submit(
                    graph,
                    ProofObject {
                        file_id: resolved.file_id,
                        entry: resolved.entry.clone(),
                        fn_name: resolved.fn_name.clone(),
                        class_name: resolved.class_name.clone(),
                        local_fn: None,
                        inputs: default_inputs.clone(),
                        attack_inputs: None,
                        boundary_val: Some(ConcreteVal::Int(1)),
                        attack_boundary_val: None,
                        fail_alloc_at: None,
                        pp_env: Vec::new(),
                        target_line: line,
                        claimed_violation: ViolationKind::DoubleFree,
                    },
                );
            }
        }
    }

    // 2. P2 Null-Deref via concrete allocation failure injection (`fail_alloc_at`)
    if sites.alloc_count > 0 && !sites.deref_lines.is_empty() {
        for alloc_idx in 0..sites.alloc_count.min(4) {
            for &line in dedup_lines(&sites.deref_lines).iter() {
                ctx.submit(
                    graph,
                    ProofObject {
                        file_id: resolved.file_id,
                        entry: resolved.entry.clone(),
                        fn_name: resolved.fn_name.clone(),
                        class_name: resolved.class_name.clone(),
                        local_fn: None,
                        inputs: default_inputs.clone(),
                        attack_inputs: None,
                        boundary_val: Some(ConcreteVal::Int(1)),
                        attack_boundary_val: None,
                        fail_alloc_at: Some(alloc_idx),
                        pp_env: Vec::new(),
                        target_line: line,
                        claimed_violation: ViolationKind::NullDeref,
                    },
                );
            }
        }
    }

    // 3. P2 Uninitialized Scalar Read
    if sites.has_uninit_decl && !sites.read_lines.is_empty() {
        for &line in dedup_lines(&sites.read_lines).iter() {
            ctx.submit(
                graph,
                ProofObject {
                    file_id: resolved.file_id,
                    entry: resolved.entry.clone(),
                    fn_name: resolved.fn_name.clone(),
                    class_name: resolved.class_name.clone(),
                    local_fn: None,
                    inputs: default_inputs.clone(),
                    attack_inputs: None,
                    boundary_val: Some(ConcreteVal::Int(1)),
                    attack_boundary_val: None,
                    fail_alloc_at: None,
                    pp_env: Vec::new(),
                    target_line: line,
                    claimed_violation: ViolationKind::UninitRead,
                },
            );
        }
    }

    // 4. P3 Buffer Overflow & Out-of-Bounds Read (fixed arrays, heap buffers, `strcpy`/`memcpy`/`sprintf`/`gets`/`scanf`)
    if !sites.array_caps.is_empty() || sites.alloc_count > 0 || sites.has_c_mem_write {
        let max_cap = *sites.array_caps.iter().max().unwrap_or(&64) as i128;
        let long_str = "A".repeat((max_cap as usize).clamp(64, 512) + 32);
        let mut oob_inputs: Vec<(String, ConcreteVal)> = int_params
            .iter()
            .map(|p| (p.clone(), ConcreteVal::Int(max_cap)))
            .collect();
        for p in &ptr_params {
            oob_inputs.push((p.clone(), ConcreteVal::Str(long_str.clone())));
        }
        for &line in dedup_lines(&sites.index_write_lines).iter() {
            for bval in [
                ConcreteVal::Int(max_cap),
                ConcreteVal::Str(long_str.clone()),
            ] {
                ctx.submit(
                    graph,
                    ProofObject {
                        file_id: resolved.file_id,
                        entry: resolved.entry.clone(),
                        fn_name: resolved.fn_name.clone(),
                        class_name: resolved.class_name.clone(),
                        local_fn: None,
                        inputs: oob_inputs.clone(),
                        attack_inputs: None,
                        boundary_val: Some(bval),
                        attack_boundary_val: None,
                        fail_alloc_at: None,
                        pp_env: Vec::new(),
                        target_line: line,
                        claimed_violation: ViolationKind::BufferOverflow,
                    },
                );
            }
        }
        for &line in dedup_lines(&sites.index_read_lines).iter() {
            ctx.submit(
                graph,
                ProofObject {
                    file_id: resolved.file_id,
                    entry: resolved.entry.clone(),
                    fn_name: resolved.fn_name.clone(),
                    class_name: resolved.class_name.clone(),
                    local_fn: None,
                    inputs: oob_inputs.clone(),
                    attack_inputs: None,
                    boundary_val: Some(ConcreteVal::Int(max_cap)),
                    attack_boundary_val: None,
                    fail_alloc_at: None,
                    pp_env: Vec::new(),
                    target_line: line,
                    claimed_violation: ViolationKind::OutOfBoundsRead,
                },
            );
        }
    }

    // 5. P3 Signed 32-bit Integer Overflow (explicit `int` params OR mid-body I/O reads like `scanf`/`atoi`)
    if spec.has_signed_int_overflow
        && (!int_params.is_empty() || sites.has_io_read)
        && !sites.arith_lines.is_empty()
    {
        for extreme in [i128::from(i32::MAX), i128::from(i32::MIN)] {
            let ext_inputs: Vec<(String, ConcreteVal)> = int_params
                .iter()
                .map(|p| (p.clone(), ConcreteVal::Int(extreme)))
                .collect();
            for &line in dedup_lines(&sites.arith_lines).iter() {
                ctx.submit(
                    graph,
                    ProofObject {
                        file_id: resolved.file_id,
                        entry: resolved.entry.clone(),
                        fn_name: resolved.fn_name.clone(),
                        class_name: resolved.class_name.clone(),
                        local_fn: None,
                        inputs: ext_inputs.clone(),
                        attack_inputs: None,
                        boundary_val: Some(ConcreteVal::Int(extreme)),
                        attack_boundary_val: None,
                        fail_alloc_at: None,
                        pp_env: Vec::new(),
                        target_line: line,
                        claimed_violation: ViolationKind::SignedIntOverflow,
                    },
                );
            }
        }
    }

    // 6. P3 Division-by-Zero in C/C++
    if spec.has_div_by_zero_trap && !sites.div_lines.is_empty() {
        let zero_inputs: Vec<(String, ConcreteVal)> = int_params
            .iter()
            .map(|p| (p.clone(), ConcreteVal::Int(0)))
            .collect();
        for &line in dedup_lines(&sites.div_lines).iter() {
            ctx.submit(
                graph,
                ProofObject {
                    file_id: resolved.file_id,
                    entry: resolved.entry.clone(),
                    fn_name: resolved.fn_name.clone(),
                    class_name: resolved.class_name.clone(),
                    local_fn: None,
                    inputs: zero_inputs.clone(),
                    attack_inputs: None,
                    boundary_val: Some(ConcreteVal::Int(0)),
                    attack_boundary_val: None,
                    fail_alloc_at: None,
                    pp_env: Vec::new(),
                    target_line: line,
                    claimed_violation: ViolationKind::DivisionByZero,
                },
            );
        }
    }

    // 7. P1 C/C++ Command Injection & Path Traversal (via `char*` params or `fgets`/`getenv`/`scanf`)
    let make_c_str_inputs = |s: &str| -> Vec<(String, ConcreteVal)> {
        let mut v = default_inputs.clone();
        for p in &ptr_params {
            v.push((p.clone(), ConcreteVal::Str(s.to_string())));
        }
        v
    };
    for &line in dedup_lines(&sites.shell_lines).iter() {
        ctx.submit(
            graph,
            ProofObject {
                file_id: resolved.file_id,
                entry: resolved.entry.clone(),
                fn_name: resolved.fn_name.clone(),
                class_name: resolved.class_name.clone(),
                local_fn: None,
                inputs: make_c_str_inputs("mapleval1"),
                attack_inputs: Some(make_c_str_inputs("a; id #")),
                boundary_val: Some(ConcreteVal::Str("mapleval1".to_string())),
                attack_boundary_val: Some(ConcreteVal::Str("a; id #".to_string())),
                fail_alloc_at: None,
                pp_env: Vec::new(),
                target_line: line,
                claimed_violation: ViolationKind::CommandInjection,
            },
        );
    }
    for &line in dedup_lines(&sites.file_lines).iter() {
        ctx.submit(
            graph,
            ProofObject {
                file_id: resolved.file_id,
                entry: resolved.entry.clone(),
                fn_name: resolved.fn_name.clone(),
                class_name: resolved.class_name.clone(),
                local_fn: None,
                inputs: make_c_str_inputs("report.txt"),
                attack_inputs: Some(make_c_str_inputs("../../../../etc/passwd")),
                boundary_val: Some(ConcreteVal::Str("report.txt".to_string())),
                attack_boundary_val: Some(ConcreteVal::Str("../../../../etc/passwd".to_string())),
                fail_alloc_at: None,
                pp_env: Vec::new(),
                target_line: line,
                claimed_violation: ViolationKind::PathTraversal,
            },
        );
    }
}

fn dedup_lines(lines: &[u32]) -> Vec<u32> {
    let mut out = lines.to_vec();
    out.sort_unstable();
    out.dedup();
    out
}

fn callee_leaf(expr: &HirExpr) -> &str {
    match expr {
        HirExpr::Ident { name, .. } => name.as_str(),
        HirExpr::Field { field, .. } => field.as_str(),
        _ => "",
    }
}

fn callee_qual(expr: &HirExpr) -> String {
    match expr {
        HirExpr::Ident { name, .. } => name.clone(),
        HirExpr::Field { base, field, .. } => {
            let b = callee_qual(base);
            if b.is_empty() {
                field.clone()
            } else {
                format!("{b}.{field}")
            }
        }
        _ => String::new(),
    }
}
