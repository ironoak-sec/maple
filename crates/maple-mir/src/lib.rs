//! Maple MIR — Unified Polyglot Low-Level CFG/SSA/Memory IR & Verifier.

#![forbid(unsafe_code)]

pub mod engine;
pub mod ir;
pub mod lower;
pub mod state;
pub mod summary;

pub use engine::{
    MirAnalysisResult, MirFinding, MirTraceStep, analyze_workspace_mir, lower_file_to_mir,
};
