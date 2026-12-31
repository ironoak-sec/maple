//! `Delta-WPDS` — Differential PR-Mode Contract Regression Engine (`base -> head`).
//!
//! Implements all three differential axioms (zero framework/stdlib dictionaries):
//! - `Delta-Axiom 1`: Monotonic guard weakening (`GuardRegression`) and total wrapper stripping
//!   (`W_base != empty -> W_head == empty` -> `WrapperRegression`), with zero FPs on guard
//!   tightening, sanitizer migration (`esc_v1 -> esc_v2`), or helper extraction.
//! - `Delta-Axiom 2`: 100%-unanimous baseline across `N >= 3` non-const sites in `>= 2` functions
//!   violated by a newly added raw unguarded/unwrapped call site (`UnanimousCallOutlier`).
//! - `Delta-Axiom 3`: Whole-repo semantic contract preservation (`P_req(head) <= P_req(base)`)
//!   with R6 opaque-predicate introduction filtering, plus differential new `DE-WPDS` findings.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

use ironoak_hir::{BinOp, HirExpr, HirFn, HirLiteral, HirStmt, HirTarget, Span, UnaryOp};
use maple_core::{
    AnalysisLayer, CertificationMint, CodeGraph, Finding, GraphFile, ProofCertificate, ScanConfig,
    ScanReport, ViolationKind, build_from_memory, detect_language, is_excluded_path, is_test_path,
};

use crate::analyze_graph;
use crate::epistemic::{expr_key, is_null_lit};
use crate::summary::{SummaryTable, WorkspaceSummary, build_workspace_summary};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct GuardFacts {
    checked_nonnull: bool,
    checked_nonzero: bool,
    checked_lower_nonneg: bool,
    checked_upper: bool,
    opaque_predicates: BTreeSet<String>,
}

impl GuardFacts {
    fn has_any_guard(&self) -> bool {
        self.checked_nonnull
            || self.checked_nonzero
            || self.checked_lower_nonneg
            || self.checked_upper
            || !self.opaque_predicates.is_empty()
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum HazardKind {
    Deref,
    Index,
    Div,
}

#[derive(Clone, Debug)]
struct HazardFact {
    kind: HazardKind,
    var_key: String,
    guards: GuardFacts,
    span: Span,
}

#[derive(Clone, Debug)]
struct CallSiteFact {
    callee: String,
    arg_idx: usize,
    base_var: String,
    wrappers: BTreeSet<String>,
    guards: GuardFacts,
    span: Span,
}

#[derive(Clone, Debug, Default)]
struct FnDiffFacts {
    file_id: usize,
    hazards: Vec<HazardFact>,
    calls: Vec<CallSiteFact>,
}

type FnKey = (String, Option<String>, String);

/// Compares `base_graph` against `head_graph` using `Delta-WPDS` (`Delta-Axioms 1–3` + diff DE-WPDS).
pub fn diff_memory(base_graph: &CodeGraph, head_graph: &CodeGraph, cfg: &ScanConfig) -> ScanReport {
    let t0 = Instant::now();

    let base_ws = build_workspace_summary(base_graph, cfg.max_workers);
    let head_ws = build_workspace_summary(head_graph, cfg.max_workers);

    let base_facts = extract_graph_facts(base_graph, &base_ws.summaries);
    let head_facts = extract_graph_facts(head_graph, &head_ws.summaries);

    let mut findings: Vec<Finding> = Vec::new();

    // Delta-Axiom 1: Monotonic Guard Weakening & Total Wrapper Stripping.
    check_delta_axiom_1(
        head_graph,
        &base_facts,
        &head_facts,
        &head_ws.summaries,
        &mut findings,
    );

    // Delta-Axiom 2: 100%-Unanimous Baseline Outlier (`N >= 3` sites in `>= 2` functions).
    check_delta_axiom_2(head_graph, &base_facts, &head_facts, &mut findings);

    // Delta-Axiom 3: Whole-Repo Semantic Contract Preservation (`P_req(head) <= P_req(base)`).
    check_delta_axiom_3(head_graph, &base_ws, &head_ws, &head_facts, &mut findings);

    // Differential new DE-WPDS findings (`head \ base` keyed by `(file, rule_id, cwe, snippet)`).
    let base_report = analyze_graph(base_graph, cfg);
    let head_report = analyze_graph(head_graph, cfg);
    let base_sigs: BTreeSet<(String, &'static str, &'static str, String)> = base_report
        .findings
        .iter()
        .map(|f| {
            (
                f.file.clone(),
                f.rule_id(),
                f.cwe(),
                f.snippet.trim().to_string(),
            )
        })
        .collect();
    for hf in head_report.findings {
        let sig = (
            hf.file.clone(),
            hf.rule_id(),
            hf.cwe(),
            hf.snippet.trim().to_string(),
        );
        if !base_sigs.contains(&sig) {
            findings.push(hf);
        }
    }

    let mut seen = BTreeSet::new();
    findings.retain(|f| seen.insert((f.file.clone(), f.line, f.certificate.rule_tag.clone())));
    findings.sort_by(|a, b| {
        a.file
            .cmp(&b.file)
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.certificate.rule_tag.cmp(&b.certificate.rule_tag))
    });

    ScanReport {
        files_scanned: head_graph.files.len() + head_graph.raw_docs.len(),
        functions_analyzed: head_report.functions_analyzed,
        elapsed_ms: t0.elapsed().as_millis() as u64,
        findings,
    }
}

/// Runs `Delta-WPDS` PR-Diff mode directly on a git repository between `base_ref` and `head_ref`
/// (or working tree when `head_ref` is `None`).
pub fn diff_repo(
    root: &Path,
    base_ref: &str,
    head_ref: Option<&str>,
    cfg: &ScanConfig,
) -> Result<ScanReport, String> {
    let mut git_args = vec!["diff", "--name-only", base_ref];
    if let Some(hr) = head_ref {
        git_args.push(hr);
    }
    let output = Command::new("git")
        .args(&git_args)
        .current_dir(root)
        .output()
        .map_err(|e| format!("failed to run git diff: {e}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!("git diff failed: {}", stderr.trim()));
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut base_inputs: Vec<(String, &'static str, String)> = Vec::new();
    let mut head_inputs: Vec<(String, &'static str, String)> = Vec::new();

    for line in stdout.lines() {
        let rel = line.trim().replace('\\', "/");
        if rel.is_empty() {
            continue;
        }
        if is_excluded_path(&rel, cfg) {
            continue;
        }
        if !cfg.include_tests && is_test_path(&rel) {
            continue;
        }
        let rel_path = Path::new(&rel);
        let Some(lang) = detect_language(rel_path) else {
            continue;
        };

        if let Some(base_src) = git_show_file(root, base_ref, &rel)
            && base_src.len() <= cfg.max_file_bytes
        {
            base_inputs.push((rel.clone(), lang, base_src));
        }

        let head_src_opt = match head_ref {
            Some(hr) => git_show_file(root, hr, &rel),
            None => fs::read_to_string(root.join(&rel)).ok(),
        };
        if let Some(head_src) = head_src_opt
            && head_src.len() <= cfg.max_file_bytes
        {
            head_inputs.push((rel, lang, head_src));
        }
    }

    let base_graph = build_from_memory(base_inputs, cfg);
    let head_graph = build_from_memory(head_inputs, cfg);
    Ok(diff_memory(&base_graph, &head_graph, cfg))
}

fn git_show_file(root: &Path, rev: &str, rel_path: &str) -> Option<String> {
    let spec = format!("{rev}:{rel_path}");
    let out = Command::new("git")
        .args(["show", &spec])
        .current_dir(root)
        .output()
        .ok()?;
    if out.status.success() {
        String::from_utf8(out.stdout).ok()
    } else {
        None
    }
}

fn check_delta_axiom_1(
    head_graph: &CodeGraph,
    base_facts: &BTreeMap<FnKey, FnDiffFacts>,
    head_facts: &BTreeMap<FnKey, FnDiffFacts>,
    head_summaries: &SummaryTable,
    out: &mut Vec<Finding>,
) {
    for (fn_key, hf) in head_facts {
        let Some(bf) = base_facts.get(fn_key) else {
            continue;
        };
        let Some(gf) = head_graph.files.get(hf.file_id) else {
            continue;
        };

        // 1a. Monotonic Guard Weakening on Hazards (Deref, Index, Div).
        for hh in &hf.hazards {
            // Find strongest matching guard in `base` for the same `(kind, var_key)`.
            let base_matches: Vec<&HazardFact> = bf
                .hazards
                .iter()
                .filter(|bh| bh.kind == hh.kind && bh.var_key == hh.var_key)
                .collect();
            if base_matches.is_empty() {
                continue;
            }
            // R6 Opaque-Predicate Introduction Filter: if head added a new dominating opaque predicate, abstain!
            let added_opaque = base_matches.iter().all(|bh| {
                !hh.guards
                    .opaque_predicates
                    .is_subset(&bh.guards.opaque_predicates)
            });
            if added_opaque {
                continue;
            }

            let regressed = base_matches.iter().all(|bh| match hh.kind {
                HazardKind::Deref => bh.guards.checked_nonnull && !hh.guards.checked_nonnull,
                HazardKind::Div => bh.guards.checked_nonzero && !hh.guards.checked_nonzero,
                HazardKind::Index => {
                    (bh.guards.checked_lower_nonneg && !hh.guards.checked_lower_nonneg)
                        || (bh.guards.checked_upper && !hh.guards.checked_upper)
                }
            });
            if regressed {
                let line = gf.line_of(hh.span.start);
                out.push(CertificationMint::new_for_dewpds().mint(
                    gf.path.clone(),
                    line,
                    gf.line_text(line).to_string(),
                    ProofCertificate {
                        layer: AnalysisLayer::DeltaWpds,
                        violation: ViolationKind::GuardRegression,
                        rule_tag: "delta_ax1_guard_weakened".to_string(),
                        message: format!(
                            "Delta-Axiom 1: dominating safety guard on `{}` weakened or deleted in `{}`",
                            hh.var_key, fn_key.2
                        ),
                    },
                ));
            }
        }

        // 1b. Total Wrapper Stripping (`W_base != empty -> W_head == empty`).
        for hc in &hf.calls {
            if !hc.wrappers.is_empty() {
                // Still wrapped (including sanitizer migration `esc_v1 -> esc_v2` or helper extraction!).
                continue;
            }
            // Skip if callee itself is an in-repo helper that applies wrappers internally.
            if head_summaries
                .lookup(None, &hc.callee)
                .is_some_and(|s| !s.param_wrappers.is_empty())
            {
                continue;
            }
            let base_sites: Vec<&CallSiteFact> = bf
                .calls
                .iter()
                .filter(|bc| bc.callee == hc.callee && bc.arg_idx == hc.arg_idx)
                .collect();
            if base_sites.is_empty() {
                continue;
            }
            // Require ALL matching base sites to have been wrapped AND head did NOT introduce a new guard!
            let all_base_wrapped = base_sites.iter().all(|bc| !bc.wrappers.is_empty());
            let added_guard = base_sites.iter().any(|bc| {
                (!bc.guards.has_any_guard() && hc.guards.has_any_guard())
                    || !hc
                        .guards
                        .opaque_predicates
                        .is_subset(&bc.guards.opaque_predicates)
            });
            if all_base_wrapped && !added_guard {
                let line = gf.line_of(hc.span.start);
                out.push(CertificationMint::new_for_dewpds().mint(
                    gf.path.clone(),
                    line,
                    gf.line_text(line).to_string(),
                    ProofCertificate {
                        layer: AnalysisLayer::DeltaWpds,
                        violation: ViolationKind::WrapperRegression,
                        rule_tag: "delta_ax1_wrapper_stripped".to_string(),
                        message: format!(
                            "Delta-Axiom 1: all wrappers stripped from arg {} of `{}` (`{}`) in `{}`",
                            hc.arg_idx, hc.callee, hc.base_var, fn_key.2
                        ),
                    },
                ));
            }
        }
    }
}

fn check_delta_axiom_2(
    head_graph: &CodeGraph,
    base_facts: &BTreeMap<FnKey, FnDiffFacts>,
    head_facts: &BTreeMap<FnKey, FnDiffFacts>,
    out: &mut Vec<Finding>,
) {
    // Aggregate `(callee, arg_idx)` baseline statistics across `base_graph`.
    struct BaselineStat {
        total_sites: usize,
        protected_sites: usize,
        functions: BTreeSet<FnKey>,
    }
    let mut stats: BTreeMap<(String, usize), BaselineStat> = BTreeMap::new();
    for (fn_key, bf) in base_facts {
        for c in &bf.calls {
            let entry = stats
                .entry((c.callee.clone(), c.arg_idx))
                .or_insert_with(|| BaselineStat {
                    total_sites: 0,
                    protected_sites: 0,
                    functions: BTreeSet::new(),
                });
            entry.total_sites += 1;
            if !c.wrappers.is_empty() || c.guards.has_any_guard() {
                entry.protected_sites += 1;
            }
            entry.functions.insert(fn_key.clone());
        }
    }

    // 100%-unanimous baseline requires `N >= 3` sites across `>= 2` distinct functions.
    let unanimous: BTreeSet<(String, usize)> = stats
        .into_iter()
        .filter(|(_, st)| {
            st.total_sites >= 3 && st.functions.len() >= 2 && st.protected_sites == st.total_sites
        })
        .map(|(k, _)| k)
        .collect();

    if unanimous.is_empty() {
        return;
    }

    for (fn_key, hf) in head_facts {
        let Some(gf) = head_graph.files.get(hf.file_id) else {
            continue;
        };
        let base_site_count = |callee: &str, arg_idx: usize| -> usize {
            base_facts
                .get(fn_key)
                .map(|bf| {
                    bf.calls
                        .iter()
                        .filter(|c| c.callee == callee && c.arg_idx == arg_idx)
                        .count()
                })
                .unwrap_or(0)
        };
        let mut head_seen_counts: BTreeMap<(String, usize), usize> = BTreeMap::new();
        for hc in &hf.calls {
            let key = (hc.callee.clone(), hc.arg_idx);
            let idx_in_fn = {
                let c = head_seen_counts.entry(key.clone()).or_insert(0);
                *c += 1;
                *c
            };
            if !unanimous.contains(&key) {
                continue;
            }
            // Only flag NEWLY added call sites (or sites in a newly added function) that are raw/unprotected!
            let is_new_site = !base_facts.contains_key(fn_key)
                || idx_in_fn > base_site_count(&hc.callee, hc.arg_idx);
            if is_new_site && hc.wrappers.is_empty() && !hc.guards.has_any_guard() {
                let line = gf.line_of(hc.span.start);
                out.push(CertificationMint::new_for_dewpds().mint(
                    gf.path.clone(),
                    line,
                    gf.line_text(line).to_string(),
                    ProofCertificate {
                        layer: AnalysisLayer::DeltaWpds,
                        violation: ViolationKind::UnanimousCallOutlier,
                        rule_tag: "delta_ax2_unanimous_outlier".to_string(),
                        message: format!(
                            "Delta-Axiom 2: newly added unguarded call `{}(arg {})` violates 100%-unanimous baseline",
                            hc.callee, hc.arg_idx
                        ),
                    },
                ));
            }
        }
    }
}

fn check_delta_axiom_3(
    head_graph: &CodeGraph,
    base_ws: &WorkspaceSummary,
    head_ws: &WorkspaceSummary,
    head_facts: &BTreeMap<FnKey, FnDiffFacts>,
    out: &mut Vec<Finding>,
) {
    // Compare `P_req(head)` vs `P_req(base)` for every function in `head_graph`.
    for gf in &head_graph.files {
        for f in &gf.hir.functions {
            let Some(base_sum) = base_ws.summaries.lookup(f.class_name.as_deref(), &f.name) else {
                continue;
            };
            let Some(head_sum) = head_ws.summaries.lookup(f.class_name.as_deref(), &f.name) else {
                continue;
            };
            for (bp, hp) in base_sum.preconds.iter().zip(head_sum.preconds.iter()) {
                if !hp.strictly_stronger_than(bp) {
                    continue;
                }
                // Verify whether any caller in `head_graph` calls `f` without discharging the new precondition.
                let mut has_unguarded_caller = false;
                for hf in head_facts.values() {
                    for c in &hf.calls {
                        if c.callee == f.name && c.arg_idx == hp.param_idx {
                            let discharged = (hp.requires_nonnull && c.guards.checked_nonnull)
                                || (hp.requires_nonzero && c.guards.checked_nonzero)
                                || !c.guards.opaque_predicates.is_empty();
                            if !discharged {
                                has_unguarded_caller = true;
                                break;
                            }
                        }
                    }
                    if has_unguarded_caller {
                        break;
                    }
                }
                if has_unguarded_caller {
                    let line = gf.line_of(f.span.start);
                    out.push(CertificationMint::new_for_dewpds().mint(
                        gf.path.clone(),
                        line,
                        gf.line_text(line).to_string(),
                        ProofCertificate {
                            layer: AnalysisLayer::DeltaWpds,
                            violation: ViolationKind::GuardRegression,
                            rule_tag: "delta_ax3_contract_regression".to_string(),
                            message: format!(
                                "Delta-Axiom 3: `{}` strengthened parameter {} precondition (caller contract broken)",
                                f.name, hp.param_idx
                            ),
                        },
                    ));
                }
            }
        }
    }
}

fn extract_graph_facts(
    graph: &CodeGraph,
    summaries: &SummaryTable,
) -> BTreeMap<FnKey, FnDiffFacts> {
    let mut out = BTreeMap::new();
    for gf in &graph.files {
        for f in &gf.hir.functions {
            let key = (gf.path.clone(), f.class_name.clone(), f.name.clone());
            out.insert(key, extract_fn_facts(gf, f, summaries));
        }
        for cls in &gf.hir.classes {
            for m in &cls.methods {
                let key = (gf.path.clone(), Some(cls.name.clone()), m.name.clone());
                out.insert(key, extract_fn_facts(gf, m, summaries));
            }
        }
    }
    out
}

fn extract_fn_facts(gf: &GraphFile, f: &HirFn, summaries: &SummaryTable) -> FnDiffFacts {
    let mut facts = FnDiffFacts {
        file_id: gf.file_id,
        hazards: Vec::new(),
        calls: Vec::new(),
    };
    let mut dom_guards: BTreeMap<String, GuardFacts> = BTreeMap::new();
    let mut var_wrappers: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    walk_diff_stmts(
        &f.body,
        summaries,
        &mut dom_guards,
        &mut var_wrappers,
        &mut facts,
    );
    facts
}

fn walk_diff_stmts(
    stmts: &[HirStmt],
    summaries: &SummaryTable,
    dom_guards: &mut BTreeMap<String, GuardFacts>,
    var_wrappers: &mut BTreeMap<String, BTreeSet<String>>,
    facts: &mut FnDiffFacts,
) {
    for st in stmts {
        match st {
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
                walk_diff_expr(expr, summaries, dom_guards, var_wrappers, facts);
                let mut w = collect_expr_wrappers(expr, var_wrappers, summaries);
                if let HirExpr::Ident { name: src, .. } = expr
                    && let Some(prev) = var_wrappers.get(src)
                {
                    w.extend(prev.iter().cloned());
                }
                if !w.is_empty() {
                    var_wrappers.insert(name.clone(), w);
                } else {
                    var_wrappers.remove(name);
                }
            }
            HirStmt::Assign {
                target,
                value,
                span,
                ..
            } => {
                match target {
                    HirTarget::Field { base, .. } => {
                        if let Some(k) = expr_key(base) {
                            facts.hazards.push(HazardFact {
                                kind: HazardKind::Deref,
                                var_key: k.clone(),
                                guards: dom_guards.get(&k).cloned().unwrap_or_default(),
                                span: *span,
                            });
                        }
                    }
                    HirTarget::Index { base, index } => {
                        if let Some(k) = expr_key(index) {
                            facts.hazards.push(HazardFact {
                                kind: HazardKind::Index,
                                var_key: k.clone(),
                                guards: dom_guards.get(&k).cloned().unwrap_or_default(),
                                span: *span,
                            });
                        }
                        walk_diff_expr(base, summaries, dom_guards, var_wrappers, facts);
                        walk_diff_expr(index, summaries, dom_guards, var_wrappers, facts);
                    }
                    _ => {}
                }
                walk_diff_expr(value, summaries, dom_guards, var_wrappers, facts);
            }
            HirStmt::Expr { expr, .. }
            | HirStmt::Return {
                value: Some(expr), ..
            } => {
                walk_diff_expr(expr, summaries, dom_guards, var_wrappers, facts);
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                walk_diff_expr(cond, summaries, dom_guards, var_wrappers, facts);
                let mut then_guards = dom_guards.clone();
                let mut else_guards = dom_guards.clone();
                record_cond_guards(cond, true, &mut then_guards);
                record_cond_guards(cond, false, &mut else_guards);

                let mut then_w = var_wrappers.clone();
                let mut else_w = var_wrappers.clone();
                walk_diff_stmts(then_body, summaries, &mut then_guards, &mut then_w, facts);
                walk_diff_stmts(else_body, summaries, &mut else_guards, &mut else_w, facts);

                // Early-exit dominance: `if (bad_cond) return;` propagates `!bad_cond` to rest of block!
                let then_exits = block_always_exits(then_body);
                let else_exits = block_always_exits(else_body);
                if then_exits && !else_exits {
                    *dom_guards = else_guards;
                    *var_wrappers = else_w;
                } else if else_exits && !then_exits {
                    *dom_guards = then_guards;
                    *var_wrappers = then_w;
                }
            }
            HirStmt::Loop { cond, body, .. } => {
                if let Some(c) = cond {
                    walk_diff_expr(c, summaries, dom_guards, var_wrappers, facts);
                }
                let mut body_guards = dom_guards.clone();
                if let Some(c) = cond {
                    record_cond_guards(c, true, &mut body_guards);
                }
                let mut body_w = var_wrappers.clone();
                walk_diff_stmts(body, summaries, &mut body_guards, &mut body_w, facts);
            }
            HirStmt::Block { stmts: inner, .. }
            | HirStmt::ScopedResource { body: inner, .. }
            | HirStmt::Defer { body: inner, .. } => {
                walk_diff_stmts(inner, summaries, dom_guards, var_wrappers, facts);
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                walk_diff_stmts(body, summaries, dom_guards, var_wrappers, facts);
                for c in catches {
                    let mut cg = dom_guards.clone();
                    let mut cw = var_wrappers.clone();
                    walk_diff_stmts(&c.body, summaries, &mut cg, &mut cw, facts);
                }
                walk_diff_stmts(finally, summaries, dom_guards, var_wrappers, facts);
            }
            _ => {}
        }
    }
}

fn walk_diff_expr(
    expr: &HirExpr,
    summaries: &SummaryTable,
    dom_guards: &BTreeMap<String, GuardFacts>,
    var_wrappers: &BTreeMap<String, BTreeSet<String>>,
    facts: &mut FnDiffFacts,
) {
    match expr {
        HirExpr::Deref { expr: inner, span } => {
            if let Some(k) = expr_key(inner) {
                facts.hazards.push(HazardFact {
                    kind: HazardKind::Deref,
                    var_key: k.clone(),
                    guards: dom_guards.get(&k).cloned().unwrap_or_default(),
                    span: *span,
                });
            }
            walk_diff_expr(inner, summaries, dom_guards, var_wrappers, facts);
        }
        HirExpr::Field {
            base,
            optional: false,
            span,
            ..
        } => {
            if let Some(k) = expr_key(base) {
                facts.hazards.push(HazardFact {
                    kind: HazardKind::Deref,
                    var_key: k.clone(),
                    guards: dom_guards.get(&k).cloned().unwrap_or_default(),
                    span: *span,
                });
            }
            walk_diff_expr(base, summaries, dom_guards, var_wrappers, facts);
        }
        HirExpr::Index {
            base, index, span, ..
        } => {
            if let Some(k) = expr_key(index) {
                facts.hazards.push(HazardFact {
                    kind: HazardKind::Index,
                    var_key: k.clone(),
                    guards: dom_guards.get(&k).cloned().unwrap_or_default(),
                    span: *span,
                });
            }
            walk_diff_expr(base, summaries, dom_guards, var_wrappers, facts);
            walk_diff_expr(index, summaries, dom_guards, var_wrappers, facts);
        }
        HirExpr::Binary {
            op,
            left,
            right,
            span,
        } => {
            if matches!(op, BinOp::Div | BinOp::Mod)
                && let Some(k) = expr_key(right)
            {
                facts.hazards.push(HazardFact {
                    kind: HazardKind::Div,
                    var_key: k.clone(),
                    guards: dom_guards.get(&k).cloned().unwrap_or_default(),
                    span: *span,
                });
            }
            walk_diff_expr(left, summaries, dom_guards, var_wrappers, facts);
            walk_diff_expr(right, summaries, dom_guards, var_wrappers, facts);
        }
        HirExpr::Call {
            callee, args, span, ..
        } => {
            let cname = match callee.as_ref() {
                HirExpr::Ident { name, .. } => name.clone(),
                HirExpr::Field { field, .. } => field.clone(),
                _ => String::new(),
            };
            if !cname.is_empty() {
                for (arg_idx, a) in args.iter().enumerate() {
                    if is_const_expr(&a.value) {
                        continue;
                    }
                    let base_var = root_ident_of(&a.value).unwrap_or_else(|| "<expr>".to_string());
                    let wrappers = collect_expr_wrappers(&a.value, var_wrappers, summaries);
                    let guards = dom_guards.get(&base_var).cloned().unwrap_or_default();
                    facts.calls.push(CallSiteFact {
                        callee: cname.clone(),
                        arg_idx,
                        base_var,
                        wrappers,
                        guards,
                        span: *span,
                    });
                }
            }
            for a in args {
                walk_diff_expr(&a.value, summaries, dom_guards, var_wrappers, facts);
            }
        }
        HirExpr::Unary { operand, .. } | HirExpr::Cast { expr: operand, .. } => {
            walk_diff_expr(operand, summaries, dom_guards, var_wrappers, facts);
        }
        _ => {}
    }
}

fn is_const_expr(expr: &HirExpr) -> bool {
    matches!(expr, HirExpr::Lit { .. })
}

fn root_ident_of(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.clone()),
        HirExpr::Call { args, .. } => args.iter().find_map(|a| root_ident_of(&a.value)),
        HirExpr::Field { base, .. }
        | HirExpr::Deref { expr: base, .. }
        | HirExpr::Cast { expr: base, .. }
        | HirExpr::Unary { operand: base, .. } => root_ident_of(base),
        HirExpr::Binary { left, right, .. } => root_ident_of(left).or_else(|| root_ident_of(right)),
        HirExpr::Template { parts, .. } => parts.iter().find_map(|p| match p {
            ironoak_hir::HirTemplatePart::Expr(e) => root_ident_of(e),
            ironoak_hir::HirTemplatePart::Literal(_) => None,
        }),
        _ => None,
    }
}

fn collect_expr_wrappers(
    expr: &HirExpr,
    var_wrappers: &BTreeMap<String, BTreeSet<String>>,
    summaries: &SummaryTable,
) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    match expr {
        HirExpr::Ident { name, .. } => {
            if let Some(ws) = var_wrappers.get(name) {
                out.extend(ws.iter().cloned());
            }
        }
        HirExpr::Call { callee, args, .. } => {
            let cname = match callee.as_ref() {
                HirExpr::Ident { name, .. } => Some(name.as_str()),
                HirExpr::Field { field, .. } => Some(field.as_str()),
                _ => None,
            };
            if let Some(cn) = cname {
                out.insert(cn.to_string());
                if let Some(sum) = summaries.lookup(None, cn) {
                    out.extend(sum.param_wrappers.iter().cloned());
                }
            }
            for a in args {
                out.extend(collect_expr_wrappers(&a.value, var_wrappers, summaries));
            }
        }
        HirExpr::Binary { left, right, .. } => {
            out.extend(collect_expr_wrappers(left, var_wrappers, summaries));
            out.extend(collect_expr_wrappers(right, var_wrappers, summaries));
        }
        HirExpr::Template { parts, .. } => {
            for p in parts {
                if let ironoak_hir::HirTemplatePart::Expr(e) = p {
                    out.extend(collect_expr_wrappers(e, var_wrappers, summaries));
                }
            }
        }
        HirExpr::Cast { expr: inner, .. } => {
            out.extend(collect_expr_wrappers(inner, var_wrappers, summaries));
        }
        _ => {}
    }
    out
}

fn record_cond_guards(cond: &HirExpr, truth: bool, guards: &mut BTreeMap<String, GuardFacts>) {
    match cond {
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => record_cond_guards(operand, !truth, guards),
        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } if truth => {
            record_cond_guards(left, true, guards);
            record_cond_guards(right, true, guards);
        }
        HirExpr::Binary {
            op: BinOp::Or,
            left,
            right,
            ..
        } if !truth => {
            record_cond_guards(left, false, guards);
            record_cond_guards(right, false, guards);
        }
        HirExpr::Call { callee, args, .. } => {
            let cname = match callee.as_ref() {
                HirExpr::Ident { name, .. } => name.clone(),
                HirExpr::Field { field, .. } => field.clone(),
                _ => String::new(),
            };
            if !cname.is_empty() {
                for a in args {
                    if let Some(v) = root_ident_of(&a.value) {
                        guards
                            .entry(v)
                            .or_default()
                            .opaque_predicates
                            .insert(cname.clone());
                    }
                }
            }
        }
        HirExpr::Binary {
            op: op @ (BinOp::Eq | BinOp::Ne | BinOp::Is | BinOp::IsNot),
            left,
            right,
            ..
        } => {
            let is_eq = matches!(op, BinOp::Eq | BinOp::Is);
            let is_ne_branch = (is_eq && !truth) || (!is_eq && truth);
            if is_ne_branch {
                if is_null_lit(right)
                    && let Some(k) = expr_key(left)
                {
                    let g = guards.entry(k).or_default();
                    g.checked_nonnull = true;
                    g.checked_nonzero = true;
                } else if is_null_lit(left)
                    && let Some(k) = expr_key(right)
                {
                    let g = guards.entry(k).or_default();
                    g.checked_nonnull = true;
                    g.checked_nonzero = true;
                }
            }
        }
        HirExpr::Binary {
            op: op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge),
            left,
            right,
            ..
        } => {
            let eff_op = if truth {
                *op
            } else {
                match op {
                    BinOp::Lt => BinOp::Ge,
                    BinOp::Le => BinOp::Gt,
                    BinOp::Gt => BinOp::Le,
                    BinOp::Ge => BinOp::Lt,
                    o => *o,
                }
            };
            if let Some(k) = expr_key(left) {
                let g = guards.entry(k).or_default();
                match eff_op {
                    BinOp::Ge | BinOp::Gt => {
                        g.checked_lower_nonneg = true;
                        if matches!(eff_op, BinOp::Gt)
                            && matches!(
                                right.as_ref(),
                                HirExpr::Lit {
                                    value: HirLiteral::Int(0),
                                    ..
                                }
                            )
                        {
                            g.checked_nonzero = true;
                        }
                    }
                    BinOp::Lt | BinOp::Le => g.checked_upper = true,
                    _ => {}
                }
            } else if let Some(k) = expr_key(right) {
                let g = guards.entry(k).or_default();
                match eff_op {
                    BinOp::Lt | BinOp::Le => g.checked_lower_nonneg = true,
                    BinOp::Gt | BinOp::Ge => g.checked_upper = true,
                    _ => {}
                }
            }
        }
        HirExpr::Ident { name, .. } if truth => {
            let g = guards.entry(name.clone()).or_default();
            g.checked_nonnull = true;
            g.checked_nonzero = true;
        }
        _ => {}
    }
}

fn block_always_exits(stmts: &[HirStmt]) -> bool {
    stmts.iter().any(|st| {
        matches!(
            st,
            HirStmt::Return { .. }
                | HirStmt::Throw { .. }
                | HirStmt::Goto { .. }
                | HirStmt::Break { .. }
                | HirStmt::Continue { .. }
        )
    })
}
