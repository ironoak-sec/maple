//! **Hard Gate 1: Lean-Style Concrete HIR Proof Kernel (`maple-oracle`).**
//!
//! `maple-oracle` is the **sole minter** of [`maple_core::VerifiedWitness`].
//! Unlike an over-approximating rule engine or rubber-stamp verifier, this
//! kernel **never trusts the prover's reasoning**: it receives a concrete
//! [`maple_core::ProofObject`] `(entry, concrete_inputs, target_line, violation)`
//! and independently replays the **real program HIR** from scratch using only
//! exact language/OS/W3C/SQL/Bash/HTML axioms.
//!
//! - Unknown external calls or unmodeled branch conditions immediately HALT
//!   execution and **reject** the proof (zero guessing).
//! - Repo-defined helper/validator functions are executed directly from their
//!   real HIR (zero framework-name matching).
//! - P1 differential proofs replay the real HIR twice (`x_benign` vs `x_attack`)
//!   and verify structural mutation with Ironoak's pure-assembly parsers.

#![forbid(unsafe_code)]

mod kernel;
mod p1;
mod stepper;

use maple_core::CodeGraph;
use maple_core::{ProofObject, VerifiedWitness};

/// Independently verifies a [`ProofObject`] by concretely executing the real
/// program HIR in [`CodeGraph`].
///
/// Returns `Some(VerifiedWitness)` **if and only if** real HIR execution on the
/// concrete inputs reaches `proof.target_line` and triggers `proof.claimed_violation`.
pub fn verify_proof(graph: &CodeGraph, proof: &ProofObject) -> Option<VerifiedWitness> {
    kernel::verify_proof_object(graph, proof)
}
