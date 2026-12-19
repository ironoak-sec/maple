//! Whole-repo relational invariant mining ("bugs as deviant behavior") over
//! lowered polyglot [`MirModule`]s.
//!
//! Pure statistical and CFG-dominance inference with zero hardcoded library or
//! framework name lists:
//! - [`return_contracts`]: mined return-value checking contracts (`RULE_WRONG_RETURN_CHECK`)
//! - [`guard_dominance`]: mined access-guard / lock dominance invariants
//!   (`RULE_MISSING_AUTH`, `RULE_SHARED_STATE_RACE`)
//! - [`pair_lifecycle`]: mined acquire/release resource lifecycle pairing
//!   (`RULE_RESOURCE_LEAK`)

#![forbid(unsafe_code)]

pub mod guard_dominance;
pub mod pair_lifecycle;
pub mod return_contracts;

#[cfg(test)]
mod tests;

use std::collections::HashSet;
use std::fmt::Debug;

use maple_ir::{Callee, LocalId, MirFn, MirModule, Operand, Place, Rvalue};

/// Canonical rule ID matching `crates/maple-lower/src/catalog.rs`.
pub const RULE_WRONG_RETURN_CHECK: u32 = 34;
/// Canonical rule ID matching `crates/maple-lower/src/catalog.rs`.
pub const RULE_RESOURCE_LEAK: u32 = 41;
/// Canonical rule ID matching `crates/maple-lower/src/catalog.rs`.
pub const RULE_MISSING_AUTH: u32 = 56;
/// Canonical rule ID matching `crates/maple-lower/src/catalog.rs`.
pub const RULE_SHARED_STATE_RACE: u32 = 72;

/// Maximum basic blocks analyzed per function to keep mining strictly bounded.
pub(crate) const MAX_MINER_BLOCKS: usize = 256;

/// Deviant-behavior anomaly discovered by whole-repo MIR invariant mining.
#[derive(Clone, Debug, PartialEq)]
pub struct InvariantFinding {
    pub file_id: u32,
    pub rule_id: u32,
    pub span: (u32, u32),
    pub message: String,
    pub support: usize,
    pub violations: usize,
    pub confidence: f64,
}

/// Runs all whole-repo relational invariant miners across `modules`.
///
/// Returns findings deterministically sorted and deduplicated by
/// `(file_id, span, rule_id, message)`.
pub fn mine_workspace_invariants(modules: &[MirModule]) -> Vec<InvariantFinding> {
    if modules.is_empty() {
        return Vec::new();
    }
    let mut findings = Vec::new();
    findings.extend(return_contracts::mine_return_contracts(modules));
    findings.extend(guard_dominance::mine_guard_dominance(modules));
    findings.extend(pair_lifecycle::mine_pair_lifecycle(modules));

    findings.sort_by(|a, b| {
        (a.file_id, a.span.0, a.span.1, a.rule_id, a.message.as_str()).cmp(&(
            b.file_id,
            b.span.0,
            b.span.1,
            b.rule_id,
            b.message.as_str(),
        ))
    });
    findings.dedup_by(|a, b| {
        a.file_id == b.file_id
            && a.rule_id == b.rule_id
            && a.span == b.span
            && a.message == b.message
    });
    findings
}

/// Canonical callee identifier distinguishing free functions from methods.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct CalleeKey {
    pub(crate) is_method: bool,
    pub(crate) name: String,
}

impl CalleeKey {
    pub(crate) fn from_callee(callee: &Callee) -> Option<Self> {
        match callee {
            Callee::Direct(name) => {
                let trimmed = name.trim();
                (!trimmed.is_empty()).then(|| Self {
                    is_method: false,
                    name: trimmed.to_string(),
                })
            }
            Callee::Method { method, .. } => {
                let trimmed = method.trim();
                (!trimmed.is_empty()).then(|| Self {
                    is_method: true,
                    name: trimmed.to_string(),
                })
            }
            Callee::Indirect(_) => None,
        }
    }

    pub(crate) fn display(&self) -> &str {
        &self.name
    }
}

/// Iterative dominator computation over `func`'s CFG rooted at `BlockId(0)`.
///
/// Returns `(reachable, dom)` where `dom[b]` is the bitset (bool vec) of all
/// blocks dominating reachable block `b`. Unreachable blocks have empty `dom[b]`.
pub(crate) fn compute_dominators(func: &MirFn) -> (Vec<bool>, Vec<Vec<bool>>) {
    let n = func.blocks.len();
    if n == 0 {
        return (Vec::new(), Vec::new());
    }
    let rpo = func.rpo_order();
    let mut reachable = vec![false; n];
    for bb in &rpo {
        let idx = bb.index();
        if idx < n {
            reachable[idx] = true;
        }
    }

    let preds = func.predecessors();
    let mut dom = vec![vec![false; n]; n];
    for i in 0..n {
        if reachable[i] {
            dom[i] = vec![true; n];
        }
    }
    if reachable[0] {
        dom[0].fill(false);
        dom[0][0] = true;
    }

    let mut changed = true;
    let mut iters = 0usize;
    let max_iters = n.saturating_mul(2).saturating_add(4);
    while changed && iters < max_iters {
        changed = false;
        iters += 1;
        for bb in &rpo {
            let bi = bb.index();
            if bi == 0 || bi >= n || !reachable[bi] {
                continue;
            }
            let mut next = vec![true; n];
            let mut any_pred = false;
            for pred in &preds[bi] {
                let pi = pred.index();
                if pi < n && reachable[pi] {
                    any_pred = true;
                    for d in 0..n {
                        next[d] &= dom[pi][d];
                    }
                }
            }
            if !any_pred {
                continue;
            }
            next[bi] = true;
            if next != dom[bi] {
                dom[bi] = next;
                changed = true;
            }
        }
    }

    (reachable, dom)
}

/// Returns `true` for test, constructor, module-entry, or init/teardown routines
/// that legitimately mutate shared state without sibling guards.
pub(crate) fn is_test_or_init_fn(func: &MirFn) -> bool {
    if func.is_test || func.is_constructor || func.name == "<module>" {
        return true;
    }
    if func.annotations.iter().any(|ann| {
        let lower = ann.to_ascii_lowercase();
        lower.contains("test") || lower.contains("beforeeach") || lower.contains("aftereach")
    }) {
        return true;
    }
    let short = func
        .name
        .rsplit("::")
        .next()
        .unwrap_or(&func.name)
        .rsplit('.')
        .next()
        .unwrap_or(&func.name);
    let lower = short.to_ascii_lowercase();
    if matches!(
        lower.as_str(),
        "init"
            | "fini"
            | "ctor"
            | "dtor"
            | "constructor"
            | "destructor"
            | "setup"
            | "teardown"
            | "cleanup"
            | "destroy"
            | "dispose"
            | "new"
            | "default"
    ) {
        return true;
    }
    lower.starts_with("test_")
        || lower.ends_with("_test")
        || lower.starts_with("init_")
        || lower.ends_with("_init")
        || lower.starts_with("ctor_")
        || lower.ends_with("_ctor")
        || lower.starts_with("setup_")
        || lower.starts_with("teardown_")
        || lower.starts_with("destroy_")
        || lower.ends_with("_destroy")
        || lower.starts_with("cleanup_")
        || lower.ends_with("_cleanup")
        || lower.starts_with("free_")
}

/// Returns `true` for comparison operators without depending on `ironoak-hir`.
pub(crate) fn is_cmp_op(op: &impl Debug) -> bool {
    matches!(
        format!("{op:?}").as_str(),
        "Eq" | "Ne" | "Lt" | "Le" | "Gt" | "Ge" | "Is" | "IsNot" | "In" | "NotIn"
    )
}

/// Returns `true` for unary logical negation (`!x` / `not x`).
pub(crate) fn is_not_unary_op(op: &impl Debug) -> bool {
    matches!(format!("{op:?}").as_str(), "Not")
}

/// Returns `true` when `rv` reads local `target`.
pub(crate) fn rvalue_uses_local(rv: &Rvalue, target: LocalId) -> bool {
    match rv {
        Rvalue::Use(op)
        | Rvalue::UnaryOp { operand: op, .. }
        | Rvalue::Cast { operand: op, .. } => op.uses_local(target),
        Rvalue::BinaryOp { left, right, .. } => left.uses_local(target) || right.uses_local(target),
        Rvalue::AddrOf(place) => place.uses_local(target),
        Rvalue::Alloc { count, .. } => count.uses_local(target),
        Rvalue::StringConcat(ops) | Rvalue::ArrayLit(ops) => {
            ops.iter().any(|op| op.uses_local(target))
        }
        Rvalue::Format { fmt, args } => {
            fmt.uses_local(target) || args.iter().any(|op| op.uses_local(target))
        }
        Rvalue::MapLit(entries) => entries.iter().any(|(k, v)| {
            k.as_ref().is_some_and(|op| op.uses_local(target)) || v.uses_local(target)
        }),
        Rvalue::Closure { captures, .. } => captures.contains(&target),
        Rvalue::SizeOf(_) | Rvalue::RawExpr(_) => false,
    }
}

/// Extracts simple local copy/cast alias sets (`alias -> root`) within a block
/// or function without mutating CFG structure.
pub(crate) fn collect_simple_aliases(func: &MirFn, root: LocalId) -> HashSet<LocalId> {
    let mut aliases = HashSet::new();
    aliases.insert(root);
    let mut changed = true;
    while changed {
        changed = false;
        for bb in &func.blocks {
            for inst in &bb.insts {
                let pair = match &inst.kind {
                    maple_ir::MirInstKind::Assign {
                        dest,
                        rvalue:
                            Rvalue::Use(Operand::Copy(Place::Local(src)))
                            | Rvalue::Cast {
                                operand: Operand::Copy(Place::Local(src)),
                                ..
                            },
                    } => Some((*dest, *src)),
                    maple_ir::MirInstKind::Store {
                        place: Place::Local(dest),
                        value: Operand::Copy(Place::Local(src)),
                    } => Some((*dest, *src)),
                    _ => None,
                };
                if let Some((dest, src)) = pair
                    && aliases.contains(&src)
                    && aliases.insert(dest)
                {
                    changed = true;
                }
            }
        }
    }
    aliases
}
