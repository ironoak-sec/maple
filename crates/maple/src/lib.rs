//! Maple v4 — Dual-Approximation Epistemic WPDS (`DE-WPDS`), Hardened CSMI,
//! Whole-Workspace Compositional Bi-Abduction, 4-Axiom `EAP-RP`, and `Delta-WPDS` PR Diff Engine.

#![forbid(unsafe_code)]

use std::path::Path;

pub use maple_core::*;
pub use maple_dewpds::{analyze_graph, analyze_path, diff_memory, diff_repo};

/// Scans a file or repository on disk using Maple v4 (`DE-WPDS + CSMI + Tier-1`).
pub fn scan_path(root: &Path, cfg: &ScanConfig) -> Result<ScanReport, String> {
    analyze_path(root, cfg)
}

/// Scans in-memory `(path, language, source)` files using Maple v4 (`DE-WPDS + CSMI + Tier-1`).
pub fn scan_memory(inputs: Vec<(String, &'static str, String)>, cfg: &ScanConfig) -> ScanReport {
    let graph = build_from_memory(inputs, cfg);
    analyze_graph(&graph, cfg)
}
