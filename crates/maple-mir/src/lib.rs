//! Maple MIR — Unified Polyglot CFG Abstract Interpreter orchestrating:
//! - `maple-ir`: Polyglot MIR & HIR-to-MIR lowering
//! - `maple-dataflow` (Primitive 1): Dataflow, grammar noninterference, charset, twin & summaries
//! - `maple-typestate` (Primitive 2): Memory/resource lifecycle, obligations & protocol automata
//! - `maple-value` (Primitive 3): SMT micro-solver, numeric intervals & confidentiality lattice

#![forbid(unsafe_code)]

mod confidentiality;
pub mod engine;
pub mod state;

pub use maple_dataflow::{summary, tomography, twin};
pub use maple_ir::{ir, lower};

pub use engine::{
    MirAnalysisResult, MirFinding, MirTraceStep, analyze_workspace_mir, lower_file_to_mir,
};
