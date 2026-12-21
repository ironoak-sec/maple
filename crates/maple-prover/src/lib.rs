//! Untrusted `ProofObject` Generator (`maple-prover`).
//!
//! `maple-prover` holds NO [`maple_core::OracleMint`] and performs NO trusted
//! verification. It inspects each structural entry point `E` in [`CodeGraph`],
//! lowers each entry body into a normalized post-HIR CFG ([`cfg::ProverCfg`]),
//! synthesizes concrete [`ProofObject`] candidates `(entry, concrete_inputs, target_line)`
//! using bounded backward slicing, and submits every candidate to Hard Gate 1
//! ([`maple_oracle::verify_proof`]).
//!
//! Contains **zero** third-party framework names and **zero** stdlib shims.

#![forbid(unsafe_code)]

pub mod cfg;
pub mod solver;

use std::collections::{HashMap, HashSet};
use std::time::Instant;

use ironoak_hir::{HirFn, HirStmt, HirTypeKind};
use maple_core::axioms;
use maple_core::{CodeGraph, GraphFile, ResolvedEntry};
use maple_core::{
    ConcreteVal, EntryKind, Finding, LangSpec, ProofObject, ScanReport, ViolationKind,
};

use crate::cfg::{BlockId, HazardKind, PathHints, PathSolveOutcome, ProverCfg};

const MAX_CANDIDATE_INPUTS: usize = 6;
const MAX_ALT_HINTS: usize = 3;
const MAX_WEB_GUARD_COMBOS: usize = 2;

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

fn cached_hints<'a>(
    cfg: &ProverCfg,
    cache: &'a mut HashMap<BlockId, PathHints>,
    bb: BlockId,
) -> &'a PathHints {
    cache
        .entry(bb)
        .or_insert_with(|| cfg.extract_path_hints(bb))
}

fn cached_path_solve<'a>(
    cfg: &ProverCfg,
    cache: &'a mut HashMap<BlockId, PathSolveOutcome>,
    bb: BlockId,
    clamp_i32: bool,
) -> &'a PathSolveOutcome {
    cache
        .entry(bb)
        .or_insert_with(|| cfg.solve_target(bb, None, None, clamp_i32))
}

fn propose_web_proofs(
    graph: &CodeGraph,
    resolved: &ResolvedEntry,
    hir_fn: Option<&HirFn>,
    body: &[HirStmt],
    spec: LangSpec,
    ctx: &mut ProveCtx,
) {
    let params: Vec<String> = hir_fn
        .map(|f| {
            f.params
                .iter()
                .filter(|p| !axioms::is_receiver_ident(&p.name))
                .map(|p| p.name.clone())
                .collect()
        })
        .unwrap_or_default();

    let cfg = ProverCfg::build_with_params(graph, resolved.file_id, &params, body);
    let mut probe_vars = params;
    for g in &cfg.external_globals {
        if !probe_vars.contains(g) {
            probe_vars.push(g.clone());
        }
    }
    if probe_vars.is_empty() {
        return;
    }

    let mut hints_cache: HashMap<BlockId, PathHints> = HashMap::new();
    let mut path_solve_cache: HashMap<BlockId, PathSolveOutcome> = HashMap::new();

    let make_inputs = |val: &str, as_record: bool| -> Vec<(String, ConcreteVal)> {
        let cv = if as_record {
            ConcreteVal::Record(Box::new(ConcreteVal::Str(val.to_string())))
        } else {
            ConcreteVal::Str(val.to_string())
        };
        probe_vars.iter().map(|p| (p.clone(), cv.clone())).collect()
    };

    for site in cfg.reachable_sites(HazardKind::ExtCall) {
        let psolve = cached_path_solve(&cfg, &mut path_solve_cache, site.bb, false);
        if psolve.all_paths_unsat {
            continue;
        }
        let line = site.line;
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

        let hints = cached_hints(&cfg, &mut hints_cache, site.bb);
        let mut guard_combos = build_web_guard_combos(&probe_vars, hints);
        append_solver_web_guard_combos(&probe_vars, &psolve.models, &mut guard_combos);
        for guard_map in &guard_combos {
            for &as_rec in &[false, true] {
                let benign = build_guarded_web_inputs(&probe_vars, guard_map, "mapleval1", as_rec);
                for atk in ["' OR 1=1--", "1 OR 1=1"] {
                    ctx.submit(
                        graph,
                        ProofObject {
                            file_id: resolved.file_id,
                            entry: resolved.entry.clone(),
                            fn_name: resolved.fn_name.clone(),
                            class_name: resolved.class_name.clone(),
                            local_fn: resolved.local_fn.clone(),
                            inputs: benign.clone(),
                            attack_inputs: Some(build_guarded_web_inputs(
                                &probe_vars,
                                guard_map,
                                atk,
                                as_rec,
                            )),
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
                        inputs: benign,
                        attack_inputs: Some(build_guarded_web_inputs(
                            &probe_vars,
                            guard_map,
                            "<script>maple_xss()</script>",
                            as_rec,
                        )),
                        fail_alloc_at: None,
                        pp_env: Vec::new(),
                        target_line: line,
                        claimed_violation: ViolationKind::CrossSiteScripting,
                    },
                );
            }
        }
    }

    for site in cfg.reachable_sites(HazardKind::Redirect) {
        let psolve = cached_path_solve(&cfg, &mut path_solve_cache, site.bb, false);
        if psolve.all_paths_unsat {
            continue;
        }
        let line = site.line;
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

        let hints = cached_hints(&cfg, &mut hints_cache, site.bb);
        let mut guard_combos = build_web_guard_combos(&probe_vars, hints);
        append_solver_web_guard_combos(&probe_vars, &psolve.models, &mut guard_combos);
        for guard_map in &guard_combos {
            for &as_rec in &[false, true] {
                ctx.submit(
                    graph,
                    ProofObject {
                        file_id: resolved.file_id,
                        entry: resolved.entry.clone(),
                        fn_name: resolved.fn_name.clone(),
                        class_name: resolved.class_name.clone(),
                        local_fn: resolved.local_fn.clone(),
                        inputs: build_guarded_web_inputs(
                            &probe_vars,
                            guard_map,
                            "/dashboard",
                            as_rec,
                        ),
                        attack_inputs: Some(build_guarded_web_inputs(
                            &probe_vars,
                            guard_map,
                            "https://evil.example/phish",
                            as_rec,
                        )),
                        fail_alloc_at: None,
                        pp_env: Vec::new(),
                        target_line: line,
                        claimed_violation: ViolationKind::OpenRedirect,
                    },
                );
            }
        }
    }

    if spec.has_div_by_zero_trap {
        let zero_inputs: Vec<(String, ConcreteVal)> = probe_vars
            .iter()
            .map(|p| (p.clone(), ConcreteVal::Int(0)))
            .collect();
        for site in cfg.reachable_sites(HazardKind::Div) {
            if cached_path_solve(&cfg, &mut path_solve_cache, site.bb, false).all_paths_unsat {
                continue;
            }
            let ssolve = cfg.solve_site(site, None, false);
            if ssolve.all_paths_unsat {
                continue;
            }
            let line = site.line;
            let hints = cached_hints(&cfg, &mut hints_cache, site.bb);
            let mut cands = Vec::with_capacity(MAX_CANDIDATE_INPUTS);
            for model in &ssolve.models {
                let inputs: Vec<(String, ConcreteVal)> = probe_vars
                    .iter()
                    .map(|p| {
                        let v = model.get(p).copied().unwrap_or(0);
                        (p.clone(), ConcreteVal::Int(v))
                    })
                    .collect();
                push_unique(&mut cands, inputs, MAX_CANDIDATE_INPUTS);
            }
            if !hints.is_empty() {
                for guard_map in build_web_div_guard_combos(&probe_vars, hints) {
                    let inputs: Vec<(String, ConcreteVal)> = probe_vars
                        .iter()
                        .map(|p| {
                            let val = guard_map
                                .get(p.as_str())
                                .cloned()
                                .unwrap_or(ConcreteVal::Int(0));
                            (p.clone(), val)
                        })
                        .collect();
                    push_unique(&mut cands, inputs, MAX_CANDIDATE_INPUTS);
                }
            }
            push_unique(&mut cands, zero_inputs.clone(), MAX_CANDIDATE_INPUTS);
            for inputs in cands {
                ctx.submit(
                    graph,
                    ProofObject {
                        file_id: resolved.file_id,
                        entry: resolved.entry.clone(),
                        fn_name: resolved.fn_name.clone(),
                        class_name: resolved.class_name.clone(),
                        local_fn: resolved.local_fn.clone(),
                        inputs,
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

fn append_solver_web_guard_combos(
    probe_vars: &[String],
    models: &[HashMap<String, i128>],
    out: &mut Vec<HashMap<String, ConcreteVal>>,
) {
    if probe_vars.len() < 2 || models.is_empty() {
        return;
    }
    let cap = MAX_WEB_GUARD_COMBOS + 1;
    for model in models {
        if out.len() >= cap {
            break;
        }
        let mut guard = HashMap::new();
        for p in probe_vars {
            if let Some(&v) = model.get(p) {
                guard.insert(p.clone(), ConcreteVal::Int(v));
            }
        }
        if !guard.is_empty() && guard.len() < probe_vars.len() && !out.contains(&guard) {
            out.push(guard);
        }
    }
}

/// Returns up to [`MAX_WEB_GUARD_COMBOS`] guard-parameter assignments when
/// `hints` constrains a strict non-empty subset of `params` (leaving at least
/// one payload parameter free to mutate between benign and attack).
fn build_web_guard_combos(
    params: &[String],
    hints: &PathHints,
) -> Vec<HashMap<String, ConcreteVal>> {
    if hints.is_empty() || params.len() < 2 {
        return Vec::new();
    }
    let mut guard_choices: Vec<(&String, Vec<ConcreteVal>)> = Vec::new();
    let mut payload_count = 0usize;
    for p in params {
        let choices = web_param_hint_values(p, hints);
        if choices.is_empty() {
            payload_count += 1;
        } else {
            guard_choices.push((p, choices));
        }
    }
    if guard_choices.is_empty() || payload_count == 0 {
        return Vec::new();
    }
    expand_guard_combos(&guard_choices)
}

fn build_web_div_guard_combos(
    params: &[String],
    hints: &PathHints,
) -> Vec<HashMap<String, ConcreteVal>> {
    let mut guard_choices: Vec<(&String, Vec<ConcreteVal>)> = Vec::new();
    for p in params {
        let choices = web_param_hint_values(p, hints);
        if !choices.is_empty() {
            guard_choices.push((p, choices));
        }
    }
    if guard_choices.is_empty() {
        return Vec::new();
    }
    expand_guard_combos(&guard_choices)
}

fn expand_guard_combos(
    guard_choices: &[(&String, Vec<ConcreteVal>)],
) -> Vec<HashMap<String, ConcreteVal>> {
    let mut base = HashMap::with_capacity(guard_choices.len());
    for (name, vals) in guard_choices {
        base.insert((*name).clone(), vals[0].clone());
    }
    let mut out = vec![base.clone()];
    'outer: for (name, vals) in guard_choices {
        for alt in vals.iter().skip(1) {
            if out.len() >= MAX_WEB_GUARD_COMBOS {
                break 'outer;
            }
            let mut next = base.clone();
            next.insert((*name).clone(), alt.clone());
            if !out.contains(&next) {
                out.push(next);
            }
        }
    }
    out
}

fn web_param_hint_values(name: &str, hints: &PathHints) -> Vec<ConcreteVal> {
    let mut out = Vec::new();
    if let Some(strs) = hints.str_hints.get(name) {
        for s in strs.iter().take(MAX_WEB_GUARD_COMBOS) {
            let cv = ConcreteVal::Str(s.clone());
            if !out.contains(&cv) {
                out.push(cv);
            }
        }
    }
    if let Some(bools) = hints.bool_hints.get(name) {
        for &b in bools.iter().take(MAX_WEB_GUARD_COMBOS) {
            let cv = ConcreteVal::Bool(b);
            if !out.contains(&cv) {
                out.push(cv);
            }
        }
    }
    if let Some(ints) = hints.int_hints.get(name) {
        for &k in ints.iter().take(MAX_WEB_GUARD_COMBOS) {
            let cv = ConcreteVal::Int(k);
            if !out.contains(&cv) {
                out.push(cv);
            }
        }
    }
    out.truncate(MAX_WEB_GUARD_COMBOS);
    out
}

fn build_guarded_web_inputs(
    params: &[String],
    guard_map: &HashMap<String, ConcreteVal>,
    payload_val: &str,
    as_record: bool,
) -> Vec<(String, ConcreteVal)> {
    let payload_cv = if as_record {
        ConcreteVal::Record(Box::new(ConcreteVal::Str(payload_val.to_string())))
    } else {
        ConcreteVal::Str(payload_val.to_string())
    };
    params
        .iter()
        .map(|p| {
            let cv = guard_map
                .get(p)
                .cloned()
                .unwrap_or_else(|| payload_cv.clone());
            (p.clone(), cv)
        })
        .collect()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CParamKind {
    Int,
    Bool,
    Pointer,
    Other,
}

struct CParam {
    name: String,
    kind: CParamKind,
}

fn classify_c_params(gf: &GraphFile, hir_fn: &HirFn) -> Vec<CParam> {
    hir_fn
        .params
        .iter()
        .filter(|p| !axioms::is_receiver_ident(&p.name))
        .map(|p| {
            let kind = match p.parsed_type(gf.language) {
                Some(ty) if ty.is_pointer() => CParamKind::Pointer,
                Some(ty) if ty.is_signed_int().is_some() => CParamKind::Int,
                Some(ty) if ty.kind == HirTypeKind::Bool && !ty.is_array() => CParamKind::Bool,
                Some(ty) if ty.kind == HirTypeKind::Char && !ty.is_array() => CParamKind::Int,
                _ => CParamKind::Other,
            };
            CParam {
                name: p.name.clone(),
                kind,
            }
        })
        .collect()
}

fn build_base_c_inputs(
    params: &[CParam],
    hints: &PathHints,
    default_int: i128,
    ptr_null: bool,
    override_all_ints: Option<i128>,
) -> Vec<(String, ConcreteVal)> {
    let mut out = Vec::with_capacity(params.len());
    for p in params {
        match p.kind {
            CParamKind::Int => {
                let v = if let Some(forced) = override_all_ints {
                    forced
                } else if let Some(&h) = hints.int_hints.get(&p.name).and_then(|v| v.first()) {
                    h
                } else {
                    default_int
                };
                out.push((p.name.clone(), ConcreteVal::Int(v)));
            }
            CParamKind::Bool => {
                let b = hints
                    .bool_hints
                    .get(&p.name)
                    .and_then(|v| v.first())
                    .copied()
                    .unwrap_or(true);
                out.push((p.name.clone(), ConcreteVal::Bool(b)));
            }
            CParamKind::Pointer => {
                if ptr_null || hints.null_params.contains(&p.name) {
                    out.push((p.name.clone(), ConcreteVal::Null));
                }
            }
            CParamKind::Other => {
                if let Some(&h) = hints.int_hints.get(&p.name).and_then(|v| v.first()) {
                    out.push((p.name.clone(), ConcreteVal::Int(h)));
                } else if let Some(&b) = hints.bool_hints.get(&p.name).and_then(|v| v.first()) {
                    out.push((p.name.clone(), ConcreteVal::Bool(b)));
                } else if let Some(s) = hints.str_hints.get(&p.name).and_then(|v| v.first()) {
                    out.push((p.name.clone(), ConcreteVal::Str(s.clone())));
                }
            }
        }
    }
    out
}

fn push_unique(
    out: &mut Vec<Vec<(String, ConcreteVal)>>,
    cand: Vec<(String, ConcreteVal)>,
    cap: usize,
) {
    if out.len() < cap && !out.contains(&cand) {
        out.push(cand);
    }
}

fn replace_binding(
    base: &[(String, ConcreteVal)],
    name: &str,
    val: ConcreteVal,
) -> Vec<(String, ConcreteVal)> {
    let mut next = base.to_vec();
    if let Some((_, slot)) = next.iter_mut().find(|(k, _)| k == name) {
        *slot = val;
    } else {
        next.push((name.to_string(), val));
    }
    next
}

fn push_alt_hint_candidates(
    out: &mut Vec<Vec<(String, ConcreteVal)>>,
    params: &[CParam],
    hints: &PathHints,
    base: &[(String, ConcreteVal)],
    cap: usize,
) {
    let mut added = 0usize;
    for p in params {
        if added >= MAX_ALT_HINTS || out.len() >= cap {
            break;
        }
        if let Some(ints) = hints.int_hints.get(&p.name)
            && matches!(p.kind, CParamKind::Int | CParamKind::Other)
        {
            for &alt in ints.iter().skip(1) {
                if added >= MAX_ALT_HINTS || out.len() >= cap {
                    break;
                }
                let cand = replace_binding(base, &p.name, ConcreteVal::Int(alt));
                let before = out.len();
                push_unique(out, cand, cap);
                if out.len() > before {
                    added += 1;
                }
            }
        }
        if let Some(bools) = hints.bool_hints.get(&p.name)
            && matches!(p.kind, CParamKind::Bool | CParamKind::Other)
        {
            for &alt in bools.iter().skip(1) {
                if added >= MAX_ALT_HINTS || out.len() >= cap {
                    break;
                }
                let cand = replace_binding(base, &p.name, ConcreteVal::Bool(alt));
                let before = out.len();
                push_unique(out, cand, cap);
                if out.len() > before {
                    added += 1;
                }
            }
        }
    }
}

fn build_solver_c_inputs(
    params: &[CParam],
    model: &HashMap<String, i128>,
    hints: &PathHints,
    default_int: i128,
) -> Vec<(String, ConcreteVal)> {
    let mut out = Vec::with_capacity(params.len());
    for p in params {
        match p.kind {
            CParamKind::Int => {
                let v = if let Some(&mv) = model.get(&p.name) {
                    mv
                } else if let Some(&h) = hints.int_hints.get(&p.name).and_then(|v| v.first()) {
                    h
                } else {
                    default_int
                };
                out.push((p.name.clone(), ConcreteVal::Int(v)));
            }
            CParamKind::Bool => {
                let b = if let Some(&mv) = model.get(&p.name) {
                    mv != 0
                } else {
                    hints
                        .bool_hints
                        .get(&p.name)
                        .and_then(|v| v.first())
                        .copied()
                        .unwrap_or(true)
                };
                out.push((p.name.clone(), ConcreteVal::Bool(b)));
            }
            CParamKind::Pointer => {
                if hints.null_params.contains(&p.name) {
                    out.push((p.name.clone(), ConcreteVal::Null));
                }
            }
            CParamKind::Other => {
                if let Some(&mv) = model.get(&p.name) {
                    out.push((p.name.clone(), ConcreteVal::Int(mv)));
                } else if let Some(&h) = hints.int_hints.get(&p.name).and_then(|v| v.first()) {
                    out.push((p.name.clone(), ConcreteVal::Int(h)));
                } else if let Some(&b) = hints.bool_hints.get(&p.name).and_then(|v| v.first()) {
                    out.push((p.name.clone(), ConcreteVal::Bool(b)));
                } else if let Some(s) = hints.str_hints.get(&p.name).and_then(|v| v.first()) {
                    out.push((p.name.clone(), ConcreteVal::Str(s.clone())));
                }
            }
        }
    }
    out
}

fn push_solver_c_candidates(
    out: &mut Vec<Vec<(String, ConcreteVal)>>,
    params: &[CParam],
    models: &[HashMap<String, i128>],
    hints: &PathHints,
    default_int: i128,
    cap: usize,
) {
    for model in models {
        if out.len() >= cap {
            break;
        }
        let cand = build_solver_c_inputs(params, model, hints, default_int);
        push_unique(out, cand, cap);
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
    let cfg = ProverCfg::build(graph, resolved.file_id, &hir_fn.body);
    let c_params = classify_c_params(gf, hir_fn);
    let has_int_param = c_params.iter().any(|p| p.kind == CParamKind::Int);
    let has_ptr_param = c_params.iter().any(|p| p.kind == CParamKind::Pointer);
    let mut hints_cache: HashMap<BlockId, PathHints> = HashMap::new();
    let mut path_solve_cache: HashMap<BlockId, PathSolveOutcome> = HashMap::new();

    let pp_env_for = |line: u32| -> Vec<(u32, u32)> { gf.pp_constraints(line).to_vec() };

    let free_sites = cfg.reachable_sites(HazardKind::Free);
    let deref_sites = cfg.reachable_sites(HazardKind::Deref);

    if !free_sites.is_empty() {
        for site in &deref_sites {
            let psolve = cached_path_solve(&cfg, &mut path_solve_cache, site.bb, true);
            if psolve.all_paths_unsat {
                continue;
            }
            let hints = cached_hints(&cfg, &mut hints_cache, site.bb);
            let mut cands = Vec::with_capacity(MAX_CANDIDATE_INPUTS);
            push_solver_c_candidates(
                &mut cands,
                &c_params,
                &psolve.models,
                hints,
                1,
                MAX_CANDIDATE_INPUTS,
            );
            let base = build_base_c_inputs(&c_params, hints, 1, false, None);
            push_unique(&mut cands, base.clone(), MAX_CANDIDATE_INPUTS);
            push_alt_hint_candidates(&mut cands, &c_params, hints, &base, MAX_CANDIDATE_INPUTS);
            let pp_env = pp_env_for(site.line);
            for inputs in cands {
                ctx.submit(
                    graph,
                    ProofObject {
                        file_id: resolved.file_id,
                        entry: resolved.entry.clone(),
                        fn_name: resolved.fn_name.clone(),
                        class_name: resolved.class_name.clone(),
                        local_fn: None,
                        inputs,
                        attack_inputs: None,
                        fail_alloc_at: None,
                        pp_env: pp_env.clone(),
                        target_line: site.line,
                        claimed_violation: ViolationKind::UseAfterFree,
                    },
                );
            }
        }
        if free_sites.len() >= 2 {
            for site in &free_sites {
                let psolve = cached_path_solve(&cfg, &mut path_solve_cache, site.bb, true);
                if psolve.all_paths_unsat {
                    continue;
                }
                let hints = cached_hints(&cfg, &mut hints_cache, site.bb);
                let mut cands = Vec::with_capacity(MAX_CANDIDATE_INPUTS);
                push_solver_c_candidates(
                    &mut cands,
                    &c_params,
                    &psolve.models,
                    hints,
                    1,
                    MAX_CANDIDATE_INPUTS,
                );
                let base = build_base_c_inputs(&c_params, hints, 1, false, None);
                push_unique(&mut cands, base.clone(), MAX_CANDIDATE_INPUTS);
                push_alt_hint_candidates(&mut cands, &c_params, hints, &base, MAX_CANDIDATE_INPUTS);
                let pp_env = pp_env_for(site.line);
                for inputs in cands {
                    ctx.submit(
                        graph,
                        ProofObject {
                            file_id: resolved.file_id,
                            entry: resolved.entry.clone(),
                            fn_name: resolved.fn_name.clone(),
                            class_name: resolved.class_name.clone(),
                            local_fn: None,
                            inputs,
                            attack_inputs: None,
                            fail_alloc_at: None,
                            pp_env: pp_env.clone(),
                            target_line: site.line,
                            claimed_violation: ViolationKind::DoubleFree,
                        },
                    );
                }
            }
        }
    }

    let has_explicit_null_def = cfg.has_null_def;

    if !deref_sites.is_empty() && (has_ptr_param || has_explicit_null_def) {
        for site in &deref_sites {
            let psolve = cached_path_solve(&cfg, &mut path_solve_cache, site.bb, true);
            if psolve.all_paths_unsat {
                continue;
            }
            let hints = cached_hints(&cfg, &mut hints_cache, site.bb);
            // Only inject `NULL` into pointer parameters when the function itself
            // explicitly tests that parameter against `NULL` along the backward-sliced
            // path (e.g. `if (p == NULL) { *p = 1; }`). Never fabricate `NULL` for
            // `main(argc, argv)` or C API pointers whose callers guarantee non-null.
            let has_sliced_null_ptr = has_ptr_param
                && c_params
                    .iter()
                    .any(|p| p.kind == CParamKind::Pointer && hints.null_params.contains(&p.name));
            if !has_sliced_null_ptr && !has_explicit_null_def {
                continue;
            }
            let mut cands = Vec::with_capacity(MAX_CANDIDATE_INPUTS);
            push_solver_c_candidates(
                &mut cands,
                &c_params,
                &psolve.models,
                hints,
                1,
                MAX_CANDIDATE_INPUTS,
            );
            let null_base = build_base_c_inputs(&c_params, hints, 1, false, None);
            push_unique(&mut cands, null_base.clone(), MAX_CANDIDATE_INPUTS);
            push_alt_hint_candidates(
                &mut cands,
                &c_params,
                hints,
                &null_base,
                MAX_CANDIDATE_INPUTS,
            );
            let pp_env = pp_env_for(site.line);
            for inputs in cands {
                ctx.submit(
                    graph,
                    ProofObject {
                        file_id: resolved.file_id,
                        entry: resolved.entry.clone(),
                        fn_name: resolved.fn_name.clone(),
                        class_name: resolved.class_name.clone(),
                        local_fn: None,
                        inputs,
                        attack_inputs: None,
                        fail_alloc_at: None,
                        pp_env: pp_env.clone(),
                        target_line: site.line,
                        claimed_violation: ViolationKind::NullDeref,
                    },
                );
            }
        }
    }

    if cfg.alloc_count > 0 && !deref_sites.is_empty() {
        for alloc_idx in 0..cfg.alloc_count.min(4) {
            for site in &deref_sites {
                let psolve = cached_path_solve(&cfg, &mut path_solve_cache, site.bb, true);
                if psolve.all_paths_unsat {
                    continue;
                }
                let hints = cached_hints(&cfg, &mut hints_cache, site.bb);
                let mut cands = Vec::with_capacity(4);
                push_solver_c_candidates(&mut cands, &c_params, &psolve.models, hints, 1, 4);
                let base = build_base_c_inputs(&c_params, hints, 1, false, None);
                push_unique(&mut cands, base.clone(), 4);
                push_alt_hint_candidates(&mut cands, &c_params, hints, &base, 4);
                let pp_env = pp_env_for(site.line);
                for inputs in cands {
                    ctx.submit(
                        graph,
                        ProofObject {
                            file_id: resolved.file_id,
                            entry: resolved.entry.clone(),
                            fn_name: resolved.fn_name.clone(),
                            class_name: resolved.class_name.clone(),
                            local_fn: None,
                            inputs,
                            attack_inputs: None,
                            fail_alloc_at: Some(alloc_idx),
                            pp_env: pp_env.clone(),
                            target_line: site.line,
                            claimed_violation: ViolationKind::NullDeref,
                        },
                    );
                }
            }
        }
    }

    let idx_write_sites = cfg.reachable_sites(HazardKind::IndexWrite);
    let idx_read_sites = cfg.reachable_sites(HazardKind::IndexRead);
    if !idx_write_sites.is_empty() || !idx_read_sites.is_empty() {
        let max_cap_usize = cfg.array_caps.iter().copied().max();
        let max_cap = max_cap_usize.map(|c| c as i128);
        for (sites, violation) in [
            (&idx_write_sites, ViolationKind::BufferOverflow),
            (&idx_read_sites, ViolationKind::OutOfBoundsRead),
        ] {
            for site in sites {
                if cached_path_solve(&cfg, &mut path_solve_cache, site.bb, true).all_paths_unsat {
                    continue;
                }
                let ssolve = cfg.solve_site(*site, max_cap_usize, true);
                if ssolve.all_paths_unsat {
                    continue;
                }
                let hints = cached_hints(&cfg, &mut hints_cache, site.bb);
                let mut cands = Vec::with_capacity(MAX_CANDIDATE_INPUTS);
                push_solver_c_candidates(
                    &mut cands,
                    &c_params,
                    &ssolve.models,
                    hints,
                    max_cap.unwrap_or(1),
                    MAX_CANDIDATE_INPUTS,
                );
                let base = build_base_c_inputs(&c_params, hints, 1, false, None);
                push_unique(&mut cands, base.clone(), MAX_CANDIDATE_INPUTS);
                push_alt_hint_candidates(&mut cands, &c_params, hints, &base, MAX_CANDIDATE_INPUTS);
                if has_int_param && let Some(cap) = max_cap {
                    let oob_guided = build_base_c_inputs(&c_params, hints, cap, false, None);
                    push_unique(&mut cands, oob_guided, MAX_CANDIDATE_INPUTS);
                    let oob_all = build_base_c_inputs(&c_params, hints, cap, false, Some(cap));
                    push_unique(&mut cands, oob_all, MAX_CANDIDATE_INPUTS);
                }
                let pp_env = pp_env_for(site.line);
                for inputs in cands {
                    ctx.submit(
                        graph,
                        ProofObject {
                            file_id: resolved.file_id,
                            entry: resolved.entry.clone(),
                            fn_name: resolved.fn_name.clone(),
                            class_name: resolved.class_name.clone(),
                            local_fn: None,
                            inputs,
                            attack_inputs: None,
                            fail_alloc_at: None,
                            pp_env: pp_env.clone(),
                            target_line: site.line,
                            claimed_violation: violation,
                        },
                    );
                }
            }
        }
    }

    if spec.has_signed_int_overflow {
        for site in cfg.reachable_sites(HazardKind::Arith) {
            if cached_path_solve(&cfg, &mut path_solve_cache, site.bb, true).all_paths_unsat {
                continue;
            }
            let ssolve = cfg.solve_site(site, None, true);
            if ssolve.all_paths_unsat {
                continue;
            }
            let hints = cached_hints(&cfg, &mut hints_cache, site.bb);
            let mut cands = Vec::with_capacity(MAX_CANDIDATE_INPUTS);
            push_solver_c_candidates(
                &mut cands,
                &c_params,
                &ssolve.models,
                hints,
                1,
                MAX_CANDIDATE_INPUTS,
            );
            let base = build_base_c_inputs(&c_params, hints, 1, false, None);
            push_unique(&mut cands, base.clone(), MAX_CANDIDATE_INPUTS);
            if has_int_param {
                for extreme in [i128::from(i32::MAX), i128::from(i32::MIN)] {
                    let ext_guided = build_base_c_inputs(&c_params, hints, extreme, false, None);
                    push_unique(&mut cands, ext_guided, MAX_CANDIDATE_INPUTS);
                    let ext_all =
                        build_base_c_inputs(&c_params, hints, extreme, false, Some(extreme));
                    push_unique(&mut cands, ext_all, MAX_CANDIDATE_INPUTS);
                }
            }
            push_alt_hint_candidates(&mut cands, &c_params, hints, &base, MAX_CANDIDATE_INPUTS);
            let pp_env = pp_env_for(site.line);
            for inputs in cands {
                ctx.submit(
                    graph,
                    ProofObject {
                        file_id: resolved.file_id,
                        entry: resolved.entry.clone(),
                        fn_name: resolved.fn_name.clone(),
                        class_name: resolved.class_name.clone(),
                        local_fn: None,
                        inputs,
                        attack_inputs: None,
                        fail_alloc_at: None,
                        pp_env: pp_env.clone(),
                        target_line: site.line,
                        claimed_violation: ViolationKind::SignedIntOverflow,
                    },
                );
            }
        }
    }

    if spec.has_div_by_zero_trap {
        for site in cfg.reachable_sites(HazardKind::Div) {
            if cached_path_solve(&cfg, &mut path_solve_cache, site.bb, true).all_paths_unsat {
                continue;
            }
            let ssolve = cfg.solve_site(site, None, true);
            if ssolve.all_paths_unsat {
                continue;
            }
            let hints = cached_hints(&cfg, &mut hints_cache, site.bb);
            let mut cands = Vec::with_capacity(MAX_CANDIDATE_INPUTS);
            push_solver_c_candidates(
                &mut cands,
                &c_params,
                &ssolve.models,
                hints,
                0,
                MAX_CANDIDATE_INPUTS,
            );
            let zero_base = build_base_c_inputs(&c_params, hints, 0, false, None);
            push_unique(&mut cands, zero_base.clone(), MAX_CANDIDATE_INPUTS);
            push_alt_hint_candidates(
                &mut cands,
                &c_params,
                hints,
                &zero_base,
                MAX_CANDIDATE_INPUTS,
            );
            if has_int_param {
                let all_zero = build_base_c_inputs(&c_params, hints, 0, false, Some(0));
                push_unique(&mut cands, all_zero, MAX_CANDIDATE_INPUTS);
                let one_base = build_base_c_inputs(&c_params, hints, 1, false, None);
                push_unique(&mut cands, one_base, MAX_CANDIDATE_INPUTS);
            }
            let pp_env = pp_env_for(site.line);
            for inputs in cands {
                ctx.submit(
                    graph,
                    ProofObject {
                        file_id: resolved.file_id,
                        entry: resolved.entry.clone(),
                        fn_name: resolved.fn_name.clone(),
                        class_name: resolved.class_name.clone(),
                        local_fn: None,
                        inputs,
                        attack_inputs: None,
                        fail_alloc_at: None,
                        pp_env: pp_env.clone(),
                        target_line: site.line,
                        claimed_violation: ViolationKind::DivisionByZero,
                    },
                );
            }
        }
    }

    if cfg.has_uninit_decl {
        for site in cfg.reachable_sites(HazardKind::UninitRead) {
            let psolve = cached_path_solve(&cfg, &mut path_solve_cache, site.bb, true);
            if psolve.all_paths_unsat {
                continue;
            }
            let hints = cached_hints(&cfg, &mut hints_cache, site.bb);
            let mut cands = Vec::with_capacity(MAX_CANDIDATE_INPUTS);
            push_solver_c_candidates(
                &mut cands,
                &c_params,
                &psolve.models,
                hints,
                1,
                MAX_CANDIDATE_INPUTS,
            );
            let base = build_base_c_inputs(&c_params, hints, 1, false, None);
            push_unique(&mut cands, base.clone(), MAX_CANDIDATE_INPUTS);
            push_alt_hint_candidates(&mut cands, &c_params, hints, &base, MAX_CANDIDATE_INPUTS);
            let pp_env = pp_env_for(site.line);
            for inputs in cands {
                ctx.submit(
                    graph,
                    ProofObject {
                        file_id: resolved.file_id,
                        entry: resolved.entry.clone(),
                        fn_name: resolved.fn_name.clone(),
                        class_name: resolved.class_name.clone(),
                        local_fn: None,
                        inputs,
                        attack_inputs: None,
                        fail_alloc_at: None,
                        pp_env: pp_env.clone(),
                        target_line: site.line,
                        claimed_violation: ViolationKind::UninitRead,
                    },
                );
            }
        }
    }
}
