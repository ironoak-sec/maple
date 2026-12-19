//! Untrusted `ProofObject` Generator (`maple-prover`).
//!
//! `maple-prover` holds NO [`maple_core::OracleMint`] and performs NO trusted
//! verification. It inspects each structural entry point `E` in [`CodeGraph`],
//! synthesizes concrete [`ProofObject`] candidates `(entry, concrete_inputs, target_line)`,
//! and submits every candidate to Hard Gate 1 ([`maple_oracle::verify_proof`]).
//!
//! Contains **zero** third-party framework names and **zero** stdlib shims.

#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::time::Instant;

use ironoak_hir::{
    BinOp, HirExpr, HirFn, HirStmt, HirTarget, classify_type, parse_c_fixed_array_len, parse_type,
};
use maple_core::axioms;
use maple_core::{CodeGraph, GraphFile, ResolvedEntry};
use maple_core::{
    ConcreteVal, EntryKind, Finding, LangSpec, ProofObject, ScanReport, ViolationKind,
};

const MAX_AST_WALK_DEPTH: usize = 64;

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
                propose_web_proofs(graph, resolved, hir_fn, body, spec, &mut ctx);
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

#[derive(Default)]
struct SiteSummary {
    ext_call_lines: Vec<u32>,
    redirect_lines: Vec<u32>,
    div_lines: Vec<u32>,
    deref_lines: Vec<u32>,
    free_lines: Vec<u32>,
    index_write_lines: Vec<u32>,
    index_read_lines: Vec<u32>,
    arith_lines: Vec<u32>,
    alloc_count: usize,
    array_caps: Vec<usize>,
    has_uninit_decl: bool,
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
                    if let Some(cap) =
                        parse_c_fixed_array_len(gf.line_text(line), var).or_else(|| {
                            ty.as_deref()
                                .and_then(|t| parse_type(gf.language, t).fixed_array_len())
                        })
                    {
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
                    HirTarget::Field { .. } => {
                        out.deref_lines.push(line);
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
            HirStmt::Label {
                stmt: Some(inner), ..
            } => {
                collect_sites(
                    graph,
                    file_id,
                    std::slice::from_ref(inner.as_ref()),
                    out,
                    call_depth,
                    ast_depth + 1,
                );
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
        HirExpr::AssignExpr { value, .. } => {
            collect_expr_sites(graph, file_id, value, line, out, call_depth, ast_depth + 1);
        }
        HirExpr::Delete { expr: inner, .. } => {
            out.free_lines.push(line);
            collect_expr_sites(graph, file_id, inner, line, out, call_depth, ast_depth + 1);
        }
        HirExpr::Comma { exprs, .. } => {
            for e in exprs {
                collect_expr_sites(graph, file_id, e, line, out, call_depth, ast_depth + 1);
            }
        }
        // Compile-time `sizeof`/`alignof` does not evaluate or read its operand.
        HirExpr::SizeOf { .. } => {}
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
            let is_method = !*is_new && matches!(callee.as_ref(), HirExpr::Field { .. });

            if axioms::is_c_malloc(leaf) {
                out.alloc_count += 1;
            } else if axioms::is_c_free(leaf) {
                out.free_lines.push(line);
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

fn propose_web_proofs(
    graph: &CodeGraph,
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
    if params.is_empty() {
        return;
    }

    let make_inputs = |val: &str, as_record: bool| -> Vec<(String, ConcreteVal)> {
        let cv = if as_record {
            ConcreteVal::Record(Box::new(ConcreteVal::Str(val.to_string())))
        } else {
            ConcreteVal::Str(val.to_string())
        };
        params.iter().map(|p| (p.clone(), cv.clone())).collect()
    };

    for &line in dedup_lines(&sites.ext_call_lines).iter() {
        for &as_rec in &[true, false] {
            for atk in ["' OR 1=1--", "1 OR 1=1"] {
                ctx.submit(
                    graph,
                    ProofObject {
                        file_id: resolved.file_id,
                        entry: resolved.entry.clone(),
                        fn_name: resolved.fn_name.clone(),
                        class_name: resolved.class_name.clone(),
                        local_fn: resolved.local_fn.clone(),
                        inputs: make_inputs("mapleval1", as_rec),
                        attack_inputs: Some(make_inputs(atk, as_rec)),
                        fail_alloc_at: None,
                        pp_env: Vec::new(),
                        target_line: line,
                        claimed_violation: ViolationKind::SqlInjection,
                    },
                );
            }
            ctx.submit(
                graph,
                ProofObject {
                    file_id: resolved.file_id,
                    entry: resolved.entry.clone(),
                    fn_name: resolved.fn_name.clone(),
                    class_name: resolved.class_name.clone(),
                    local_fn: resolved.local_fn.clone(),
                    inputs: make_inputs("mapleval1", as_rec),
                    attack_inputs: Some(make_inputs("<script>maple_xss()</script>", as_rec)),
                    fail_alloc_at: None,
                    pp_env: Vec::new(),
                    target_line: line,
                    claimed_violation: ViolationKind::CrossSiteScripting,
                },
            );
        }
    }

    for &line in dedup_lines(&sites.redirect_lines).iter() {
        for &as_rec in &[true, false] {
            ctx.submit(
                graph,
                ProofObject {
                    file_id: resolved.file_id,
                    entry: resolved.entry.clone(),
                    fn_name: resolved.fn_name.clone(),
                    class_name: resolved.class_name.clone(),
                    local_fn: resolved.local_fn.clone(),
                    inputs: make_inputs("/dashboard", as_rec),
                    attack_inputs: Some(make_inputs("https://evil.example/phish", as_rec)),
                    fail_alloc_at: None,
                    pp_env: Vec::new(),
                    target_line: line,
                    claimed_violation: ViolationKind::OpenRedirect,
                },
            );
        }
    }

    if spec.has_div_by_zero_trap {
        for &line in dedup_lines(&sites.div_lines).iter() {
            let zero_inputs: Vec<(String, ConcreteVal)> = params
                .iter()
                .map(|p| (p.clone(), ConcreteVal::Int(0)))
                .collect();
            ctx.submit(
                graph,
                ProofObject {
                    file_id: resolved.file_id,
                    entry: resolved.entry.clone(),
                    fn_name: resolved.fn_name.clone(),
                    class_name: resolved.class_name.clone(),
                    local_fn: resolved.local_fn.clone(),
                    inputs: zero_inputs,
                    attack_inputs: None,
                    fail_alloc_at: None,
                    pp_env: Vec::new(),
                    target_line: line,
                    claimed_violation: ViolationKind::DivisionByZero,
                },
            );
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
    let default_inputs: Vec<(String, ConcreteVal)> = int_params
        .iter()
        .map(|p| (p.clone(), ConcreteVal::Int(1)))
        .collect();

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
                        fail_alloc_at: None,
                        pp_env: Vec::new(),
                        target_line: line,
                        claimed_violation: ViolationKind::DoubleFree,
                    },
                );
            }
        }
    }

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
                        fail_alloc_at: Some(alloc_idx),
                        pp_env: Vec::new(),
                        target_line: line,
                        claimed_violation: ViolationKind::NullDeref,
                    },
                );
            }
        }
    }

    let idx_write_lines = dedup_lines(&sites.index_write_lines);
    let idx_read_lines = dedup_lines(&sites.index_read_lines);
    if !idx_write_lines.is_empty() || !idx_read_lines.is_empty() {
        for &line in &idx_write_lines {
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
                    fail_alloc_at: None,
                    pp_env: Vec::new(),
                    target_line: line,
                    claimed_violation: ViolationKind::BufferOverflow,
                },
            );
        }
        for &line in &idx_read_lines {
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
                    fail_alloc_at: None,
                    pp_env: Vec::new(),
                    target_line: line,
                    claimed_violation: ViolationKind::OutOfBoundsRead,
                },
            );
        }
        if !sites.array_caps.is_empty() && !int_params.is_empty() {
            let max_cap = *sites.array_caps.iter().max().unwrap_or(&16) as i128;
            let oob_inputs: Vec<(String, ConcreteVal)> = int_params
                .iter()
                .map(|p| (p.clone(), ConcreteVal::Int(max_cap)))
                .collect();
            for &line in &idx_write_lines {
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
                        fail_alloc_at: None,
                        pp_env: Vec::new(),
                        target_line: line,
                        claimed_violation: ViolationKind::BufferOverflow,
                    },
                );
            }
            for &line in &idx_read_lines {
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
                        fail_alloc_at: None,
                        pp_env: Vec::new(),
                        target_line: line,
                        claimed_violation: ViolationKind::OutOfBoundsRead,
                    },
                );
            }
        }
    }

    if spec.has_signed_int_overflow && !sites.arith_lines.is_empty() {
        let arith_lines = dedup_lines(&sites.arith_lines);
        for &line in &arith_lines {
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
                    fail_alloc_at: None,
                    pp_env: Vec::new(),
                    target_line: line,
                    claimed_violation: ViolationKind::SignedIntOverflow,
                },
            );
        }
        if !int_params.is_empty() {
            for extreme in [i128::from(i32::MAX), i128::from(i32::MIN)] {
                let ext_inputs: Vec<(String, ConcreteVal)> = int_params
                    .iter()
                    .map(|p| (p.clone(), ConcreteVal::Int(extreme)))
                    .collect();
                for &line in &arith_lines {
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
                            fail_alloc_at: None,
                            pp_env: Vec::new(),
                            target_line: line,
                            claimed_violation: ViolationKind::SignedIntOverflow,
                        },
                    );
                }
            }
        }
    }

    if spec.has_div_by_zero_trap && !sites.div_lines.is_empty() {
        let div_lines = dedup_lines(&sites.div_lines);
        for &line in &div_lines {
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
                    fail_alloc_at: None,
                    pp_env: Vec::new(),
                    target_line: line,
                    claimed_violation: ViolationKind::DivisionByZero,
                },
            );
        }
        if !int_params.is_empty() {
            let zero_inputs: Vec<(String, ConcreteVal)> = int_params
                .iter()
                .map(|p| (p.clone(), ConcreteVal::Int(0)))
                .collect();
            for &line in &div_lines {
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
                        fail_alloc_at: None,
                        pp_env: Vec::new(),
                        target_line: line,
                        claimed_violation: ViolationKind::DivisionByZero,
                    },
                );
            }
        }
    }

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
                    fail_alloc_at: None,
                    pp_env: Vec::new(),
                    target_line: line,
                    claimed_violation: ViolationKind::UninitRead,
                },
            );
        }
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
