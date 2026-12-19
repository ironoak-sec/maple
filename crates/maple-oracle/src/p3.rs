//! Primitive 3 Oracle: Exact Language-Spec Arithmetic & Bounds Evaluator.
//!
//! Enforces true language semantics so C-style assumptions never leak into
//! memory-safe or arbitrary-precision languages:
//! - Python / Ruby `int` is arbitrary-precision -> `SignedIntOverflow` is impossible.
//! - Python / Ruby negative indexing (`seq[-1]`) resolves `len + idx` -> valid!
//! - C/C++ fixed-width signed `i32`/`i64` overflow and `buf[idx]` OOB trap cleanly.

use maple_core::{
    EntryPoint, LangSpec, OracleMint, OracleProof, PathStep, VerifiedWitness, ViolationKind,
    WitnessInput,
};

/// Concrete Primitive 3 numeric or bounds operation submitted to `O_lang`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ValueCheck {
    /// Concrete index into a buffer/sequence of known length `capacity`.
    IndexAccess {
        var: String,
        capacity: usize,
        index: i64,
        is_write: bool,
    },
    /// Concrete fixed-width signed arithmetic (`bits` = 32 or 64).
    SignedArith {
        op: &'static str,
        bits: u8,
        lhs: i128,
        rhs: i128,
    },
    /// Concrete division or modulo by `divisor`.
    Division { dividend: i128, divisor: i128 },
}

/// Verifies a concrete Primitive 3 value/bounds operation under `spec`.
pub fn verify_p3_value(
    spec: LangSpec,
    entry: EntryPoint,
    path: Vec<PathStep>,
    input: WitnessInput,
    check: &ValueCheck,
) -> Option<VerifiedWitness> {
    match check {
        ValueCheck::IndexAccess {
            var,
            capacity,
            index,
            is_write,
        } => {
            let cap_i64 = *capacity as i64;
            let resolved = if *index < 0 && spec.allows_negative_indexing {
                cap_i64 + *index
            } else {
                *index
            };
            if resolved >= 0 && resolved < cap_i64 {
                // Strictly in bounds under this language's real indexing spec!
                return None;
            }
            let violation = if *is_write {
                ViolationKind::BufferOverflow
            } else {
                ViolationKind::OutOfBoundsRead
            };
            let proof = OracleProof {
                oracle_name: "Language-Spec-Bounds-Oracle",
                violation,
                language: spec.name,
                summary: format!(
                    "Concrete {} on `{var}[{index}]` (resolved={resolved}, capacity={capacity})",
                    if *is_write {
                        "out-of-bounds write"
                    } else {
                        "out-of-bounds read"
                    }
                ),
                benign_eval: None,
                attack_eval: Some(format!("{var}[{index}] with len={capacity}")),
            };
            Some(OracleMint::new_for_oracle().mint(entry, path, input, proof))
        }
        ValueCheck::SignedArith { op, bits, lhs, rhs } => {
            if !spec.has_signed_int_overflow {
                // Arbitrary-precision integer languages (Python, Ruby) NEVER overflow!
                return None;
            }
            let (min_v, max_v): (i128, i128) = if *bits <= 32 {
                (i32::MIN as i128, i32::MAX as i128)
            } else {
                (i64::MIN as i128, i64::MAX as i128)
            };
            let exact = match *op {
                "+" => lhs.checked_add(*rhs)?,
                "-" => lhs.checked_sub(*rhs)?,
                "*" => lhs.checked_mul(*rhs)?,
                _ => return None,
            };
            if exact >= min_v && exact <= max_v {
                return None;
            }
            let proof = OracleProof {
                oracle_name: "Language-Spec-Arith-Oracle",
                violation: ViolationKind::SignedIntOverflow,
                language: spec.name,
                summary: format!(
                    "Concrete signed {bits}-bit overflow: {lhs} {op} {rhs} = {exact} outside [{min_v}, {max_v}]"
                ),
                benign_eval: None,
                attack_eval: Some(format!("{lhs} {op} {rhs} = {exact}")),
            };
            Some(OracleMint::new_for_oracle().mint(entry, path, input, proof))
        }
        ValueCheck::Division { dividend, divisor } => {
            if !spec.has_div_by_zero_trap || *divisor != 0 {
                return None;
            }
            let proof = OracleProof {
                oracle_name: "Language-Spec-Arith-Oracle",
                violation: ViolationKind::DivisionByZero,
                language: spec.name,
                summary: format!("Concrete division by zero: {dividend} / 0"),
                benign_eval: None,
                attack_eval: Some(format!("{dividend} / 0")),
            };
            Some(OracleMint::new_for_oracle().mint(entry, path, input, proof))
        }
    }
}
