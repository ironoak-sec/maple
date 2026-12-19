//! Primitive 2 Oracle: Language-Spec Temporal Typestate State Machine.
//!
//! Deterministically executes a concrete sequence of object/memory lifecycle
//! events strictly under `LangSpec` (e.g., C/C++ raw pointers and `malloc`/`free`
//! vs. memory-safe languages where UAF and double-free cannot occur).

use std::collections::HashMap;

use maple_core::{
    EntryPoint, LangSpec, OracleMint, OracleProof, PathStep, VerifiedWitness, ViolationKind,
    WitnessInput,
};

/// Single concrete lifecycle event in a Primitive 2 witness trace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TypestateEvent {
    Alloc {
        var: String,
        line: u32,
    },
    AllocMaybeNull {
        var: String,
        line: u32,
        injected_null: bool,
    },
    DeclareUninit {
        var: String,
        line: u32,
    },
    Init {
        var: String,
        line: u32,
    },
    Free {
        var: String,
        line: u32,
    },
    Deref {
        var: String,
        line: u32,
    },
    Read {
        var: String,
        line: u32,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ObjState {
    Uninit,
    Live,
    Null,
    Freed(u32),
}

/// Verifies a concrete Primitive 2 lifecycle trace against `spec`.
///
/// Returns `Some(VerifiedWitness)` ONLY when an illegal state transition
/// actually occurs in `spec`'s real runtime semantics.
pub fn verify_p2_trace(
    spec: LangSpec,
    entry: EntryPoint,
    path: Vec<PathStep>,
    input: WitnessInput,
    events: &[TypestateEvent],
) -> Option<VerifiedWitness> {
    let mut states: HashMap<&str, ObjState> = HashMap::new();

    for ev in events {
        match ev {
            TypestateEvent::Alloc { var, .. } => {
                states.insert(var.as_str(), ObjState::Live);
            }
            TypestateEvent::AllocMaybeNull {
                var, injected_null, ..
            } => {
                states.insert(
                    var.as_str(),
                    if *injected_null {
                        ObjState::Null
                    } else {
                        ObjState::Live
                    },
                );
            }
            TypestateEvent::DeclareUninit { var, .. } => {
                states.insert(var.as_str(), ObjState::Uninit);
            }
            TypestateEvent::Init { var, .. } => {
                states.insert(var.as_str(), ObjState::Live);
            }
            TypestateEvent::Free { var, line } => {
                if !spec.has_manual_memory {
                    continue;
                }
                if let Some(ObjState::Freed(first_line)) = states.get(var.as_str()).copied() {
                    let proof = OracleProof {
                        oracle_name: "Typestate-Machine-Oracle",
                        violation: ViolationKind::DoubleFree,
                        language: spec.name,
                        summary: format!(
                            "Concrete double-free on `{var}`: freed at line {first_line}, freed again at line {line}"
                        ),
                        benign_eval: None,
                        attack_eval: Some(format!(
                            "free({var})@L{first_line} -> free({var})@L{line}"
                        )),
                    };
                    return Some(OracleMint::new_for_oracle().mint(entry, path, input, proof));
                }
                states.insert(var.as_str(), ObjState::Freed(*line));
            }
            TypestateEvent::Deref { var, line } => match states.get(var.as_str()).copied() {
                Some(ObjState::Freed(free_line)) if spec.has_manual_memory => {
                    let proof = OracleProof {
                        oracle_name: "Typestate-Machine-Oracle",
                        violation: ViolationKind::UseAfterFree,
                        language: spec.name,
                        summary: format!(
                            "Concrete use-after-free on `{var}`: freed at line {free_line}, dereferenced at line {line}"
                        ),
                        benign_eval: None,
                        attack_eval: Some(format!("free({var})@L{free_line} -> *{var}@L{line}")),
                    };
                    return Some(OracleMint::new_for_oracle().mint(entry, path, input, proof));
                }
                Some(ObjState::Null) if spec.null_deref_is_corruption => {
                    let proof = OracleProof {
                        oracle_name: "Typestate-Machine-Oracle",
                        violation: ViolationKind::NullDeref,
                        language: spec.name,
                        summary: format!(
                            "Concrete NULL pointer dereference on `{var}` at line {line}"
                        ),
                        benign_eval: None,
                        attack_eval: Some(format!("{var}=NULL -> *{var}@L{line}")),
                    };
                    return Some(OracleMint::new_for_oracle().mint(entry, path, input, proof));
                }
                _ => {}
            },
            TypestateEvent::Read { var, line } => {
                if spec.has_manual_memory
                    && matches!(states.get(var.as_str()), Some(ObjState::Uninit))
                {
                    let proof = OracleProof {
                        oracle_name: "Typestate-Machine-Oracle",
                        violation: ViolationKind::UninitRead,
                        language: spec.name,
                        summary: format!(
                            "Concrete read of uninitialized storage `{var}` at line {line}"
                        ),
                        benign_eval: None,
                        attack_eval: Some(format!("uninit({var}) -> read({var})@L{line}")),
                    };
                    return Some(OracleMint::new_for_oracle().mint(entry, path, input, proof));
                }
            }
        }
    }

    None
}
