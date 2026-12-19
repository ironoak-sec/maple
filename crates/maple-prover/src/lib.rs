//! Constructive Witness `(E, pi, x)` Prover for Primitives 1, 2, and 3.
//!
//! `maple-prover` searches from verified external entry points `E` in a
//! [`maple_graph::CodeGraph`], synthesizes candidate witnesses `(E, pi, x)`,
//! and submits every candidate to [`maple_oracle`].
//!
//! Because `maple-prover` holds no [`maple_core::OracleMint`] capability, it is
//! **impossible at compile time** for the prover to emit an unverified finding.

#![forbid(unsafe_code)]

mod p1_synth;
mod p2_synth;
mod p3_synth;

use std::time::Instant;

use ironoak_hir::HirFn;
use maple_core::{Finding, LangSpec, ScanReport};
use maple_graph::{CodeGraph, GraphFile, ResolvedEntry};

/// Shared mutable counters updated while proving a [`CodeGraph`].
pub(crate) struct ProveCtx {
    pub candidates_checked: usize,
    pub candidates_refuted: usize,
    pub findings: Vec<Finding>,
}

impl ProveCtx {
    fn new() -> Self {
        Self {
            candidates_checked: 0,
            candidates_refuted: 0,
            findings: Vec::new(),
        }
    }

    pub(crate) fn record_result(
        &mut self,
        file: &str,
        line: u32,
        snippet: String,
        witness: Option<maple_core::VerifiedWitness>,
    ) {
        self.candidates_checked += 1;
        match witness {
            Some(w) => {
                // Deduplicate identical (file, line, rule_id) witnesses.
                let rule = w.proof().violation;
                let dup = self
                    .findings
                    .iter()
                    .any(|f| f.file == file && f.line == line && f.violation() == rule);
                if !dup {
                    self.findings.push(Finding {
                        file: file.to_string(),
                        line,
                        snippet,
                        witness: w,
                    });
                }
            }
            None => {
                self.candidates_refuted += 1;
            }
        }
    }
}

/// Runs constructive witness synthesis + formal oracle verification across a [`CodeGraph`].
pub fn prove_workspace(graph: &CodeGraph) -> ScanReport {
    let start = Instant::now();
    let mut ctx = ProveCtx::new();

    for resolved in &graph.entries {
        let Some(gf) = graph.files.get(resolved.file_id) else {
            continue;
        };
        let Some(hir_fn) = find_fn(gf, resolved) else {
            continue;
        };
        let spec = LangSpec::for_language(gf.language);

        // Primitive 1: Dataflow + Grammar (Differential Ironoak AST / Path / RFC 3986)
        p1_synth::prove_p1_entry(gf, resolved, hir_fn, &mut ctx);

        // Primitive 2: Typestate (Temporal) — strictly gated by LangSpec
        if spec.has_manual_memory {
            p2_synth::prove_p2_entry(gf, resolved, hir_fn, spec, &mut ctx);
        }

        // Primitive 3: Value / Interval — strictly gated by LangSpec
        p3_synth::prove_p3_entry(gf, resolved, hir_fn, spec, &mut ctx);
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

fn find_fn<'a>(gf: &'a GraphFile, resolved: &ResolvedEntry) -> Option<&'a HirFn> {
    match resolved.class_name.as_deref() {
        Some(cls_name) => gf
            .hir
            .classes
            .iter()
            .find(|c| c.name == cls_name)
            .and_then(|c| c.methods.iter().find(|m| m.name == resolved.fn_name)),
        None => gf.hir.functions.iter().find(|f| f.name == resolved.fn_name),
    }
}

pub(crate) fn callee_leaf(expr: &ironoak_hir::HirExpr) -> &str {
    match expr {
        ironoak_hir::HirExpr::Ident { name, .. } => name.as_str(),
        ironoak_hir::HirExpr::Field { field, .. } => field.as_str(),
        _ => "",
    }
}

pub(crate) fn callee_qual(expr: &ironoak_hir::HirExpr) -> String {
    match expr {
        ironoak_hir::HirExpr::Ident { name, .. } => name.clone(),
        ironoak_hir::HirExpr::Field { base, field, .. } => {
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
