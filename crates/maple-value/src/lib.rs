//! **Primitive 3 (Value)** — Formal value, numeric, SMT, and confidentiality domains:
//! - Combined SMT micro-solver (`smt`: linear arithmetic, DBM, string constraints, synthesis)
//! - Bit-width numeric intervals, float states, and overflow/underflow/truncation/div-by-zero (`numeric`)
//! - Denning-Dolev-Yao confidentiality lattice bitmasks & specification predicates (`confidentiality`)

#![forbid(unsafe_code)]

pub mod confidentiality;
pub mod numeric;
pub mod smt;

pub use numeric::{FloatState, NumInterval, NumericFault, PrimitiveBound};
