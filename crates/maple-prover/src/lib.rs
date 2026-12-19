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

use ironoak_hir::{BinOp, HirExpr, HirFn, HirStmt, HirTarget};
use maple_core::{
    ConcreteVal, EntryKind, Finding, LangSpec, ProofObject, ScanReport, ViolationKind,
};
use maple_graph::{CodeGraph, GraphFile, ResolvedEntry};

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
        let Some(hir_fn) = graph.get_fn(
            resolved.file_id,
            resolved.class_name.as_deref(),
            &resolved.fn_name,
        ) else {
            continue;
        };
        let spec = LangSpec::for_language(gf.language);

        match resolved.entry.kind {
            EntryKind::HttpHandler | EntryKind::NetworkHandler | EntryKind::CliEntry => {
                propose_web_and_script_proofs(graph, gf, resolved, hir_fn, spec, &mut ctx);
            }
            EntryKind::CEntryPoint => {
                propose_c_proofs(graph, gf, resolved, hir_fn, spec, &mut ctx);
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

/// Target sites discovered syntactically inside an entry function (and 1-hop repo callees).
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
    read_lines: Vec<u32>,
}

fn collect_sites(
    graph: &CodeGraph,
    file_id: usize,
    stmts: &[HirStmt],
    out: &mut SiteSummary,
    depth: usize,
) {
    let gf = &graph.files[file_id];
    for stmt in stmts {
        let line = gf.line_of(stmt.span().start);
        match stmt {
            HirStmt::VarDecl {
                target, ty, init, ..
            } => {
                if let HirTarget::Ident(var) = target {
                    if let Some(cap) = parse_c_array_cap(gf.line_text(line), var) {
                        out.array_caps.push(cap);
                    }
                    if init.is_none()
                        && ty.as_deref().is_some_and(is_c_primitive_scalar)
                        && !gf.line_text(line).contains('[')
                    {
                        out.has_uninit_decl = true;
                    }
                }
                if let Some(expr) = init {
                    collect_expr_sites(graph, file_id, expr, line, out, depth);
                }
            }
            HirStmt::Assign { target, value, .. } => {
                collect_expr_sites(graph, file_id, value, line, out, depth);
                match target {
                    HirTarget::Ident(_) => {
                        if gf.line_text(line).trim_start().starts_with('*') {
                            out.deref_lines.push(line);
                        }
                    }
                    HirTarget::Field { field, .. } => {
                        if matches!(field.as_str(), "innerHTML" | "outerHTML") {
                            out.inner_html_lines.push(line);
                        } else if matches!(field.as_str(), "location" | "href") {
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
                            && k.eq_ignore_ascii_case("location")
                        {
                            out.redirect_lines.push(line);
                        }
                        out.index_write_lines.push(line);
                        out.deref_lines.push(line);
                        collect_expr_sites(graph, file_id, index, line, out, depth);
                    }
                    _ => {}
                }
            }
            HirStmt::Expr { expr, .. } => {
                collect_expr_sites(graph, file_id, expr, line, out, depth);
            }
            HirStmt::Return { value: Some(e), .. } => {
                collect_expr_sites(graph, file_id, e, line, out, depth);
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_expr_sites(graph, file_id, cond, line, out, depth);
                collect_sites(graph, file_id, then_body, out, depth);
                collect_sites(graph, file_id, else_body, out, depth);
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                collect_expr_sites(graph, file_id, scrutinee, line, out, depth);
                for arm in arms {
                    collect_sites(graph, file_id, &arm.body, out, depth);
                }
                collect_sites(graph, file_id, default, out, depth);
            }
            HirStmt::Loop {
                init,
                cond,
                update,
                body,
                ..
            } => {
                if let Some(i) = init {
                    collect_sites(graph, file_id, std::slice::from_ref(i.as_ref()), out, depth);
                }
                if let Some(c) = cond {
                    collect_expr_sites(graph, file_id, c, line, out, depth);
                }
                if let Some(u) = update {
                    collect_sites(graph, file_id, std::slice::from_ref(u.as_ref()), out, depth);
                }
                collect_sites(graph, file_id, body, out, depth);
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                collect_sites(graph, file_id, body, out, depth);
                for c in catches {
                    collect_sites(graph, file_id, &c.body, out, depth);
                }
                collect_sites(graph, file_id, finally, out, depth);
            }
            HirStmt::Block { stmts: inner, .. } => {
                collect_sites(graph, file_id, inner, out, depth);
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
    depth: usize,
) {
    match expr {
        HirExpr::Ident { .. } => {
            if out.has_uninit_decl {
                out.read_lines.push(line);
            }
        }
        HirExpr::Deref { expr: inner, .. } => {
            out.deref_lines.push(line);
            collect_expr_sites(graph, file_id, inner, line, out, depth);
        }
        HirExpr::Field { base, .. } => {
            out.deref_lines.push(line);
            collect_expr_sites(graph, file_id, base, line, out, depth);
        }
        HirExpr::Index { base, index, .. } => {
            out.index_read_lines.push(line);
            out.deref_lines.push(line);
            collect_expr_sites(graph, file_id, base, line, out, depth);
            collect_expr_sites(graph, file_id, index, line, out, depth);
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
            collect_expr_sites(graph, file_id, left, line, out, depth);
            collect_expr_sites(graph, file_id, right, line, out, depth);
        }
        HirExpr::Unary { operand, .. } | HirExpr::Cast { expr: operand, .. } => {
            collect_expr_sites(graph, file_id, operand, line, out, depth);
        }
        HirExpr::AssignExpr { target, value, .. } => {
            if let HirTarget::Field { field, .. } = target
                && matches!(field.as_str(), "innerHTML" | "outerHTML")
            {
                out.inner_html_lines.push(line);
            }
            collect_expr_sites(graph, file_id, value, line, out, depth);
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_expr_sites(graph, file_id, cond, line, out, depth);
            collect_expr_sites(graph, file_id, then_expr, line, out, depth);
            collect_expr_sites(graph, file_id, else_expr, line, out, depth);
        }
        HirExpr::Call { callee, args, .. } => {
            for a in args {
                collect_expr_sites(graph, file_id, &a.value, line, out, depth);
            }
            if let HirExpr::Field { base, .. } = callee.as_ref() {
                collect_expr_sites(graph, file_id, base, line, out, depth);
            }
            let leaf = callee_leaf(callee);
            let qual = callee_qual(callee);

            if matches!(leaf, "malloc" | "calloc" | "realloc" | "strdup") {
                out.alloc_count += 1;
            } else if leaf == "free" {
                out.free_lines.push(line);
            } else if matches!(leaf, "memcpy" | "memset" | "strcpy" | "strncpy") {
                out.deref_lines.push(line);
                if leaf == "strcpy" {
                    out.index_write_lines.push(line);
                }
            } else if matches!(leaf, "eval" | "exec") {
                out.eval_lines.push(line);
            } else if matches!(qual.as_str(), "os.system" | "os.popen")
                || (matches!(
                    leaf,
                    "run" | "Popen" | "call" | "check_call" | "check_output"
                ) && qual.contains("subprocess"))
            {
                out.shell_lines.push(line);
            } else if matches!(
                leaf,
                "open" | "Open" | "ReadFile" | "read_text" | "read_bytes" | "read_to_string"
            ) {
                out.file_lines.push(line);
            } else if qual == "document.write" {
                out.inner_html_lines.push(line);
            } else if depth < 2
                && let HirExpr::Ident { name, .. } = callee.as_ref()
                && let Some((cfid, cfn)) = graph.resolve_fn(file_id, name)
            {
                // Recurse into repo helper to discover target lines inside it!
                collect_sites(graph, cfid, &cfn.body, out, depth + 1);
            } else if !args.is_empty() {
                out.ext_call_lines.push(line);
                if args.first().is_some_and(|a| {
                    matches!(
                        &a.value,
                        HirExpr::Lit {
                            value: ironoak_hir::HirLiteral::Str(s),
                            ..
                        } if s.eq_ignore_ascii_case("location")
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
    hir_fn: &HirFn,
    spec: LangSpec,
    ctx: &mut ProveCtx,
) {
    let mut sites = SiteSummary::default();
    collect_sites(graph, resolved.file_id, &hir_fn.body, &mut sites, 0);

    let params: Vec<String> = hir_fn
        .params
        .iter()
        .filter(|p| p.name != "self" && p.name != "cls")
        .map(|p| p.name.clone())
        .collect();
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

    let shapes: &[bool] = match resolved.entry.kind {
        EntryKind::NetworkHandler => &[false, true],
        _ => &[true, false],
    };

    // 1. P1 SQLi & XSS on external calls
    for &line in dedup_lines(&sites.ext_call_lines).iter() {
        for &as_rec in shapes {
            for atk in ["' OR 1=1--", "1 OR 1=1"] {
                ctx.submit(
                    graph,
                    ProofObject {
                        file_id: resolved.file_id,
                        entry: resolved.entry.clone(),
                        fn_name: resolved.fn_name.clone(),
                        class_name: resolved.class_name.clone(),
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

    // 2. P1 Open Redirect on RFC 9110 `Location` header / W3C `location` sinks
    for &line in dedup_lines(&sites.redirect_lines).iter() {
        for &as_rec in shapes {
            ctx.submit(
                graph,
                ProofObject {
                    file_id: resolved.file_id,
                    entry: resolved.entry.clone(),
                    fn_name: resolved.fn_name.clone(),
                    class_name: resolved.class_name.clone(),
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

    // 3. P1 W3C DOM XSS (`innerHTML` / `outerHTML` / `document.write`)
    for &line in dedup_lines(&sites.inner_html_lines).iter() {
        for &as_rec in shapes {
            ctx.submit(
                graph,
                ProofObject {
                    file_id: resolved.file_id,
                    entry: resolved.entry.clone(),
                    fn_name: resolved.fn_name.clone(),
                    class_name: resolved.class_name.clone(),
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

    // 4. P1 Shell Command Injection
    for &line in dedup_lines(&sites.shell_lines).iter() {
        for &as_rec in shapes {
            ctx.submit(
                graph,
                ProofObject {
                    file_id: resolved.file_id,
                    entry: resolved.entry.clone(),
                    fn_name: resolved.fn_name.clone(),
                    class_name: resolved.class_name.clone(),
                    inputs: make_inputs("mapleval1", as_rec),
                    attack_inputs: Some(make_inputs("a; id #", as_rec)),
                    fail_alloc_at: None,
                    pp_env: Vec::new(),
                    target_line: line,
                    claimed_violation: ViolationKind::CommandInjection,
                },
            );
        }
    }

    // 5. P1 Dynamic Code Evaluation
    for &line in dedup_lines(&sites.eval_lines).iter() {
        for &as_rec in shapes {
            ctx.submit(
                graph,
                ProofObject {
                    file_id: resolved.file_id,
                    entry: resolved.entry.clone(),
                    fn_name: resolved.fn_name.clone(),
                    class_name: resolved.class_name.clone(),
                    inputs: make_inputs("mapleval1", as_rec),
                    attack_inputs: Some(make_inputs("1; __pwn__()", as_rec)),
                    fail_alloc_at: None,
                    pp_env: Vec::new(),
                    target_line: line,
                    claimed_violation: ViolationKind::CodeInjection,
                },
            );
        }
    }

    // 6. P1 Path Traversal
    for &line in dedup_lines(&sites.file_lines).iter() {
        for &as_rec in shapes {
            ctx.submit(
                graph,
                ProofObject {
                    file_id: resolved.file_id,
                    entry: resolved.entry.clone(),
                    fn_name: resolved.fn_name.clone(),
                    class_name: resolved.class_name.clone(),
                    inputs: make_inputs("report.txt", as_rec),
                    attack_inputs: Some(make_inputs("../../../../etc/passwd", as_rec)),
                    fail_alloc_at: None,
                    pp_env: Vec::new(),
                    target_line: line,
                    claimed_violation: ViolationKind::PathTraversal,
                },
            );
        }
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
                        inputs: make_inputs("0", as_rec),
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
}

fn propose_c_proofs(
    graph: &CodeGraph,
    _gf: &GraphFile,
    resolved: &ResolvedEntry,
    hir_fn: &HirFn,
    spec: LangSpec,
    ctx: &mut ProveCtx,
) {
    let mut sites = SiteSummary::default();
    collect_sites(graph, resolved.file_id, &hir_fn.body, &mut sites, 0);

    let int_params: Vec<String> = hir_fn
        .params
        .iter()
        .filter(|p| is_explicit_c_signed_int32(p.ty.as_deref().unwrap_or("")))
        .map(|p| p.name.clone())
        .collect();

    let default_inputs: Vec<(String, ConcreteVal)> = int_params
        .iter()
        .map(|p| (p.clone(), ConcreteVal::Int(1)))
        .collect();

    // 1. P2 Use-After-Free & Double-Free (only if `free` exists in function!)
    if !sites.free_lines.is_empty() {
        for &line in dedup_lines(&sites.deref_lines).iter() {
            ctx.submit(
                graph,
                ProofObject {
                    file_id: resolved.file_id,
                    entry: resolved.entry.clone(),
                    fn_name: resolved.fn_name.clone(),
                    class_name: resolved.class_name.clone(),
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

    // 3. P3 Buffer Overflow & Out-of-Bounds Read on fixed-capacity arrays
    if !sites.array_caps.is_empty() && !int_params.is_empty() {
        let max_cap = *sites.array_caps.iter().max().unwrap_or(&16) as i128;
        let oob_inputs: Vec<(String, ConcreteVal)> = int_params
            .iter()
            .map(|p| (p.clone(), ConcreteVal::Int(max_cap)))
            .collect();
        for &line in dedup_lines(&sites.index_write_lines).iter() {
            ctx.submit(
                graph,
                ProofObject {
                    file_id: resolved.file_id,
                    entry: resolved.entry.clone(),
                    fn_name: resolved.fn_name.clone(),
                    class_name: resolved.class_name.clone(),
                    inputs: oob_inputs.clone(),
                    attack_inputs: None,
                    fail_alloc_at: None,
                    pp_env: Vec::new(),
                    target_line: line,
                    claimed_violation: ViolationKind::BufferOverflow,
                },
            );
        }
        for &line in dedup_lines(&sites.index_read_lines).iter() {
            ctx.submit(
                graph,
                ProofObject {
                    file_id: resolved.file_id,
                    entry: resolved.entry.clone(),
                    fn_name: resolved.fn_name.clone(),
                    class_name: resolved.class_name.clone(),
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

    // 4. P3 Signed 32-bit Integer Overflow on explicit `int` parameters
    if spec.has_signed_int_overflow && !int_params.is_empty() && !sites.arith_lines.is_empty() {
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

fn is_explicit_c_signed_int32(ty: &str) -> bool {
    matches!(ty.trim(), "int" | "signed int" | "int32_t")
}

fn is_c_primitive_scalar(ty: &str) -> bool {
    matches!(
        ty.trim(),
        "int"
            | "signed int"
            | "unsigned int"
            | "long"
            | "short"
            | "char"
            | "float"
            | "double"
            | "int32_t"
            | "int64_t"
            | "uint32_t"
            | "uint64_t"
            | "size_t"
    )
}

fn parse_c_array_cap(line_text: &str, var: &str) -> Option<usize> {
    let needle = format!("{var}[");
    let pos = line_text.find(&needle)?;
    let rest = &line_text[pos + needle.len()..];
    let end = rest.find(']')?;
    rest[..end].trim().parse::<usize>().ok()
}
