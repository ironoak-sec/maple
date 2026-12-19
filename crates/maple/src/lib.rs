//! Maple — Constructive Witness `(E, pi, x)` SAST Engine on top of Ironoak.
//!
//! Public facade wiring [`maple_core`] (Ironoak workspace) -> [`maple_prover`] -> [`maple_oracle`]
//! so every reported [`maple_core::Finding`] carries a machine-checked
//! [`maple_core::VerifiedWitness`].

#![forbid(unsafe_code)]

use std::path::Path;

pub use maple_core::{
    CodeGraph, ConcreteVal, EntryKind, EntryPoint, Finding, GraphConfig, LangSpec, OracleProof,
    PathStep, Primitive, ProofObject, ScanReport, Severity, VerifiedWitness, ViolationKind,
    WitnessInput, build_from_memory, format_json, format_text,
};
pub use maple_oracle::verify_proof;

/// Scans a file or repository on disk using Maple's constructive witness prover.
pub fn scan_path(root: &Path, cfg: &GraphConfig) -> Result<ScanReport, String> {
    let graph = maple_core::build_from_path(root, cfg)?;
    Ok(maple_prover::prove_workspace(&graph))
}

/// Scans in-memory `(path, language, source)` files using Maple's constructive witness prover.
pub fn scan_memory(inputs: Vec<(String, &'static str, String)>, cfg: &GraphConfig) -> ScanReport {
    let graph = maple_core::build_from_memory(inputs, cfg);
    maple_prover::prove_workspace(&graph)
}
