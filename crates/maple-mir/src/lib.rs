//! Maple MIR — Unified Polyglot Low-Level CFG/SSA/Memory IR & Verifier.

#![forbid(unsafe_code)]

mod confidentiality;
pub mod engine;
pub mod ir;
pub mod lower;
pub mod state;
pub mod summary;
pub mod tomography;
pub mod twin;
mod twin_oracle;
mod twin_regex;

pub use engine::{
    MirAnalysisResult, MirFinding, MirTraceStep, analyze_workspace_mir, lower_file_to_mir,
};
