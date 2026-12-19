//! Under-approximating concrete MIR witness execution ("Proof-by-Execution").
//!
//! Executes lowered [`maple_ir::MirFn`] bodies deterministically over concrete
//! scalar values, modeled stack/heap regions, and strict ISO C / POSIX micro-models
//! within hard DoS bounds.
//!
//! - [`WitnessVerdict::Proven`] carries a concrete counterexample witness (or
//!   failure-injection trigger) that deterministically reproduced the fault.
//! - [`WitnessVerdict::Refuted`] is returned ONLY under sound refutation:
//!   zero-free-input clean concrete execution for direct memory/numeric faults,
//!   or differential failure-injection non-interference for `WrongReturnCheck`.
//! - [`WitnessVerdict::Inconclusive`] is returned conservatively otherwise.

#![forbid(unsafe_code)]

mod arith;
mod libc_io;
mod libc_models;
mod noninterf;
mod synth;
mod value;
mod verdict;
mod vm;
mod vm_mem;

#[cfg(test)]
mod tests;

use maple_ir::MirModule;

pub use value::{ConcreteHeap, ConcreteRegion, ConcreteVal, eval_binop, eval_cast, eval_unop};
pub use verdict::{fault_kind_for_rule, verify_candidate};
pub use vm::{
    FailureInjection, MAX_CALL_DEPTH, MAX_LOOP_ITERS, MAX_REGIONS, MAX_VM_STEPS, MirVm, RunReport,
};

// Canonical Maple rule IDs verified against `maple-lower/src/catalog.rs`
// and `maple-typestate/src/obligations.rs`.
pub const RULE_NULL_DEREF: u32 = 22;
pub const RULE_USE_AFTER_FREE: u32 = 23;
pub const RULE_DOUBLE_FREE: u32 = 24;
pub const RULE_BUFFER_OVERFLOW: u32 = 26;
pub const RULE_OOB_READ: u32 = 27;
pub const RULE_DIV_BY_ZERO: u32 = 28;
pub const RULE_INVALID_FREE_OFFSET: u32 = 30;
pub const RULE_INT_OVERFLOW: u32 = 31;
pub const RULE_WRONG_RETURN_CHECK: u32 = 34;
pub const RULE_UNINIT_VAR: u32 = 38;
pub const RULE_IMPROPER_INIT: u32 = 48;
pub const RULE_UNCHECKED_RETURN: u32 = 77;

/// Final verdict produced by concrete witness verification for one finding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WitnessVerdict {
    Proven { witness: String },
    Refuted { reason: String },
    Inconclusive,
}

/// Concrete runtime fault class observable during MIR execution.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum FaultKind {
    BufferOverflow,
    OobRead,
    NullDeref,
    UseAfterFree,
    DoubleFree,
    InvalidFree,
    DivByZero,
    IntOverflow,
    IntUnderflow,
    UninitRead,
    WrongReturnCheck,
}

/// Single concrete fault observed at `span` during a VM run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObservedFault {
    pub kind: FaultKind,
    pub span: (u32, u32),
    pub detail: String,
}

/// Candidate static finding submitted to [`verify_candidate`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CandidateFinding {
    pub file_id: u32,
    pub rule_id: u32,
    pub span: (u32, u32),
    pub message: String,
}

/// Combined verdict and all concrete faults observed while verifying a candidate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerificationOutcome {
    pub verdict: WitnessVerdict,
    pub observed: Vec<ObservedFault>,
}

/// Convenience helper checking whether `modules` contains any enclosing function
/// for `cand` before running verification.
pub fn has_enclosing_fn(modules: &[MirModule], cand: &CandidateFinding) -> bool {
    verdict::find_enclosing_fn(modules, cand.file_id, cand.span).is_some()
}
