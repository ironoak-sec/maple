//! Maple v4 — Dual-Approximation Epistemic WPDS (`DE-WPDS`), Hardened CSMI,
//! Whole-Workspace Compositional Bi-Abduction, 4-Axiom `EAP-RP`, and `Delta-WPDS` PR Diff Engine.

#![forbid(unsafe_code)]

pub mod asm_isa;
pub mod bash_ast;
pub mod contracts;
pub mod csmi;
pub mod diff;
pub mod domain;
pub mod engine;
pub mod epistemic;
pub mod preproc;
pub mod pure_lang_cwes;
pub mod summary;
pub mod tier1_oracles;

use std::collections::BTreeSet;
use std::path::Path;
use std::time::Instant;

use maple_core::{
    CertificationMint, CodeGraph, Finding, ProofCertificate, ScanConfig, ScanReport,
    build_from_paths, chunk_paths, collect_paths,
};

pub use diff::{diff_memory, diff_repo};

use crate::asm_isa::analyze_asm_doc;
use crate::bash_ast::analyze_bash_doc;
use crate::engine::analyze_graph_file;
use crate::epistemic::RawFinding;
use crate::summary::{build_workspace_summary_with_contracts, effective_workers, run_parallel};
use crate::tier1_oracles::analyze_raw_doc;

/// Analyzes an already-loaded [`CodeGraph`] in parallel using Maple v4 (`DE-WPDS + CSMI + Tier-1`).
pub fn analyze_graph(graph: &CodeGraph, cfg: &ScanConfig) -> ScanReport {
    let t0 = Instant::now();
    let n_files = graph.files.len();
    let workers = effective_workers(cfg.max_workers, n_files.max(1));

    // Phase 1 + Phase 2: Whole-workspace compositional summaries, global constants, CWE-134 & EAP-RP.
    let ws =
        build_workspace_summary_with_contracts(graph, cfg.max_workers, cfg.contracts.as_deref());

    // Phase 3 (parallel): Analyze every HIR GraphFile using the shared read-only WorkspaceSummary.
    let per_file_results: Vec<(Vec<Finding>, usize)> = run_parallel(n_files, workers, |idx| {
        let gf = &graph.files[idx];
        let macros = &ws.file_macros[idx];
        let (raws, fn_count) = analyze_graph_file(gf, macros, &graph.headers, &ws, cfg);
        let minted = mint_file_findings(gf, raws);
        (minted, fn_count)
    });

    let mut findings: Vec<Finding> = Vec::new();
    let mut functions_analyzed = 0usize;
    for (mut mf, fc) in per_file_results {
        findings.append(&mut mf);
        functions_analyzed += fc;
    }

    // Mint whole-workspace AB-BA lock-order deadlock findings.
    for (fid, rf) in &ws.abba_findings {
        if let Some(gf) = graph.files.get(*fid) {
            findings.push(mint_one(gf, rf.clone()));
        }
    }

    // Analyze non-HIR raw documents (Dockerfile, PEM private keys, HTML5/SVG, SQL `%xx`, Bash AST, and pure-ISA x86_64 `.S`/`.s`).
    for doc in &graph.raw_docs {
        let mut raws = analyze_raw_doc(doc);
        if doc.language == "asm" {
            raws.extend(analyze_asm_doc(doc));
        } else if doc.language == "bash" {
            raws.extend(analyze_bash_doc(doc));
        }
        for rf in raws {
            let line = rf
                .line_override
                .unwrap_or_else(|| byte_offset_to_line_u32(&doc.source, rf.span.start));
            let snippet = line_text_raw(&doc.source, line);
            findings.push(CertificationMint::new_for_dewpds().mint(
                doc.path.clone(),
                line,
                snippet,
                ProofCertificate {
                    layer: rf.layer,
                    violation: rf.violation,
                    rule_tag: rf.rule_tag,
                    message: rf.message,
                },
            ));
        }
    }

    // Deterministic deduplication and ordering.
    let mut seen = BTreeSet::new();
    findings.retain(|f| {
        seen.insert((
            f.file.clone(),
            f.line,
            f.violation(),
            f.certificate.rule_tag.clone(),
        ))
    });
    findings.sort_by(|a, b| {
        a.file
            .cmp(&b.file)
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.violation().cmp(&b.violation()))
            .then_with(|| a.certificate.rule_tag.cmp(&b.certificate.rule_tag))
    });

    ScanReport {
        files_scanned: graph.files.len() + graph.raw_docs.len(),
        functions_analyzed,
        elapsed_ms: t0.elapsed().as_millis() as u64,
        findings,
    }
}

/// Analyzes a file or repository on disk, automatically switching to directory-grouped chunked
/// streaming when `paths.len() > cfg.chunk_threshold` to keep peak RSS bounded on massive repos.
pub fn analyze_path(root: &Path, cfg: &ScanConfig) -> Result<ScanReport, String> {
    let t0 = Instant::now();
    let paths = collect_paths(root, cfg)?;
    if paths.len() <= cfg.chunk_threshold {
        let graph = build_from_paths(&paths, cfg);
        let mut rep = analyze_graph(&graph, cfg);
        rep.elapsed_ms = t0.elapsed().as_millis() as u64;
        return Ok(rep);
    }

    let chunks = chunk_paths(paths, cfg.chunk_size);
    let mut total_files = 0usize;
    let mut total_fns = 0usize;
    let mut all_findings: Vec<Finding> = Vec::new();
    for chunk in chunks {
        let graph = build_from_paths(&chunk, cfg);
        let rep = analyze_graph(&graph, cfg);
        total_files += rep.files_scanned;
        total_fns += rep.functions_analyzed;
        all_findings.extend(rep.findings);
    }

    let mut seen = BTreeSet::new();
    all_findings.retain(|f| {
        seen.insert((
            f.file.clone(),
            f.line,
            f.violation(),
            f.certificate.rule_tag.clone(),
        ))
    });
    all_findings.sort_by(|a, b| {
        a.file
            .cmp(&b.file)
            .then_with(|| a.line.cmp(&b.line))
            .then_with(|| a.violation().cmp(&b.violation()))
            .then_with(|| a.certificate.rule_tag.cmp(&b.certificate.rule_tag))
    });

    Ok(ScanReport {
        files_scanned: total_files,
        functions_analyzed: total_fns,
        elapsed_ms: t0.elapsed().as_millis() as u64,
        findings: all_findings,
    })
}

fn mint_file_findings(gf: &maple_core::GraphFile, raws: Vec<RawFinding>) -> Vec<Finding> {
    let mut out = Vec::with_capacity(raws.len());
    for rf in raws {
        out.push(mint_one(gf, rf));
    }
    out
}

fn mint_one(gf: &maple_core::GraphFile, rf: RawFinding) -> Finding {
    let line = rf
        .line_override
        .unwrap_or_else(|| gf.line_of(rf.span.start));
    let snippet = gf.line_text(line).to_string();
    CertificationMint::new_for_dewpds().mint(
        gf.path.clone(),
        line,
        snippet,
        ProofCertificate {
            layer: rf.layer,
            violation: rf.violation,
            rule_tag: rf.rule_tag,
            message: rf.message,
        },
    )
}

fn byte_offset_to_line_u32(source: &str, byte_offset: u32) -> u32 {
    let idx = (byte_offset as usize).min(source.len());
    (source.as_bytes()[..idx]
        .iter()
        .filter(|&&b| b == b'\n')
        .count()
        + 1) as u32
}

fn line_text_raw(source: &str, line_1based: u32) -> String {
    source
        .lines()
        .nth(line_1based.saturating_sub(1) as usize)
        .unwrap_or("")
        .to_string()
}
