//! Formal, zero-hallucination verifiers `O_lang` for Primitives 1, 2, and 3.
//!
//! `maple-oracle` is the **sole minter** of [`maple_core::VerifiedWitness`].
//! Every candidate `(E, pi, x)` proposed by `maple-prover` MUST pass one of the
//! formal oracles here before a [`maple_core::Finding`] can exist:
//!
//! - [`p1`]: **Ironoak Assembly Parser Differential AST Oracles** (SQL, Bash,
//!   HTML, Python, JS) + **Algebraic Path Containment** + **RFC 3986 URL Origin**.
//! - [`p2`]: **Language-Spec Temporal Typestate State Machine** (`UAF`,
//!   `DoubleFree`, `NullDeref`, `UninitRead`) gated by `LangSpec`.
//! - [`p3`]: **Language-Spec Arithmetic & Bounds Evaluator** (`BufferOverflow`,
//!   `OutOfBoundsRead`, `SignedIntOverflow`, `DivisionByZero`) respecting exact
//!   per-language semantics (e.g., Python arbitrary-precision bigints and valid
//!   Python negative indexing `seq[-1]`).

#![forbid(unsafe_code)]

pub mod p1;
pub mod p2;
pub mod p3;
