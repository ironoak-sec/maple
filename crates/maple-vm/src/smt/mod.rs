//! Zero-dependency, `#![forbid(unsafe_code)]` combined SMT micro-solver for
//! Maple-MVM path feasibility and witness synthesis.
//!
//! Combines three cooperating decidable/semi-decidable theories over conjunctions
//! of [`SmtAtom`] constraints:
//! 1. **EUF / Congruence & Nullability Closure** (Union-Find over `VarAlias` and
//!    `StrVarEq`, `BoolPred` consistency, `IsNull` propagation, `VarNotAlias` and
//!    `StrVarNe` contradiction detection).
//! 2. **Exact Linear Integer Arithmetic (LIA)** over `i128` using checked arithmetic:
//!    GCD parity detection (`2*x == 3` -> `Unsat`), bounded Gaussian elimination
//!    with Euclidean row reduction and unit-coefficient substitution, multi-variable
//!    interval propagation, disequality boundary tightening, and Bellman-Ford
//!    Difference-Bound Matrix (DBM) negative-cycle detection with explicit
//!    verified negative-cycle proof extraction.
//! 3. **String + Length Theory** linked to LIA via `__len__<var>`: prefix/suffix
//!    compatibility, charset intersection, exact overlap lower bounds, fixed-length
//!    forced-overlap checks, and constructive string synthesis.
//!
//! ### Soundness Guarantee
//! - Every `Unsat` result is backed by an exact mathematical contradiction over
//!   the non-overflowing subset of input constraints (weakening a conjunction is
//!   strictly sound for `Unsat`).
//! - Every `Sat(model)` result is independently verified against **every** input
//!   [`SmtAtom`] before being returned.
//! - Arithmetic overflow or solver budget exhaustion returns [`SmtResult::Unknown`],
//!   never panics and never emits a false `Unsat`.

mod dbm;
mod linear;
mod solver;
mod string;
mod synthesis;
mod types;

#[cfg(test)]
mod tests;

pub use solver::{is_unsat, solve_conjunction};
pub use types::{CmpOp, LinearExpr, SmtAtom, SmtModel, SmtResult, SmtVar};
