//! Rival & Mauborgne Trace Partitioning over unmodified correlated branch predicates.
//!
//! Detects boolean/integer condition places (locals or globals) tested at `>= 2` distinct
//! [`MirTerm::Branch`] terminators without intermediate mutation or address escape, producing
//! a bounded (`<= 4`) partition plan pinning each condition place to `{true, false}`.

use std::collections::{HashMap, HashSet};

use ironoak_hir::{BinOp, UnaryOp};
use maple_value::smt::{CmpOp, LinearExpr, SmtAtom, SmtVar, is_unsat};

use crate::ir::{
    BlockId, GlobalId, LocalId, MirFn, MirInstKind, MirModule, MirTerm, MirType, Operand, Place,
    Rvalue,
};
use crate::state::{MirState, MirVal};

/// Maximum basic-block count eligible for trace partitioning.
pub(super) const MAX_PARTITION_BLOCKS: usize = 64;
/// Maximum correlated condition places partitioned per function (`<= 4` partitions total).
pub(super) const MAX_PARTITION_PLACES: usize = 2;

/// Single partition assumption pinning `cond_place` to `true` (`1`) or `false` (`0`).
#[derive(Clone, Debug, PartialEq)]
pub(super) struct PartitionSpec {
    pub cond_place: Place,
    pub assume_true: bool,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum CondKey {
    Local(LocalId),
    Global(GlobalId),
}

/// Scans `func`'s CFG for unmodified scalar condition places tested at `>= 2` distinct
/// [`MirTerm::Branch`] terminators, returning at most `4` partition plans (empty if none
/// or `func.blocks.len() > MAX_PARTITION_BLOCKS`).
pub(super) fn detect_correlated_partitions(func: &MirFn) -> Vec<Vec<PartitionSpec>> {
    if func.blocks.len() < 2 || func.blocks.len() > MAX_PARTITION_BLOCKS {
        return Vec::new();
    }

    let mut disqualified: HashSet<CondKey> = HashSet::new();
    let mut def_counts: HashMap<LocalId, usize> = HashMap::new();
    let mut temp_origin: HashMap<LocalId, CondKey> = HashMap::new();

    for bb in &func.blocks {
        for inst in &bb.insts {
            match &inst.kind {
                MirInstKind::Assign { dest, rvalue } => {
                    disqualified.insert(CondKey::Local(*dest));
                    *def_counts.entry(*dest).or_insert(0) += 1;
                    if func
                        .locals
                        .get(dest.index())
                        .is_some_and(|l| l.name.starts_with("_t"))
                        && let Some(orig) = extract_cond_origin(rvalue, &temp_origin)
                    {
                        temp_origin.insert(*dest, orig);
                    }
                    collect_rvalue_disqualifications(rvalue, &mut disqualified);
                }
                MirInstKind::Store { place, value } => {
                    if let Some(k) = direct_key(place) {
                        disqualified.insert(k);
                    }
                    collect_place_index_uses(place, &mut disqualified);
                    if let Operand::Copy(vp) = value {
                        collect_place_index_uses(vp, &mut disqualified);
                    }
                }
                MirInstKind::Call { dest, args, .. } => {
                    if let Some(d) = dest {
                        disqualified.insert(CondKey::Local(*d));
                        *def_counts.entry(*d).or_insert(0) += 1;
                    }
                    for a in args {
                        if let Operand::Copy(p) = a {
                            collect_place_index_uses(p, &mut disqualified);
                        }
                    }
                }
                MirInstKind::Nop => {}
            }
        }
    }

    temp_origin.retain(|id, _| def_counts.get(id).copied().unwrap_or(0) == 1);

    let mut branch_uses: HashMap<CondKey, HashSet<BlockId>> = HashMap::new();
    for bb in &func.blocks {
        if let MirTerm::Branch { cond, .. } = &bb.term
            && let Some(key) = resolve_cond_operand(cond, &temp_origin)
        {
            branch_uses.entry(key).or_default().insert(bb.id);
        }
    }

    let mut candidates: Vec<(usize, CondKey)> = branch_uses
        .into_iter()
        .filter_map(|(key, blocks)| {
            if blocks.len() < 2 || disqualified.contains(&key) {
                return None;
            }
            if let CondKey::Local(id) = key
                && !func.locals.get(id.index()).is_some_and(|loc| {
                    !loc.name.starts_with("_t")
                        && !loc.is_ref_param
                        && !loc.is_union
                        && loc.stack_array_len.is_none()
                        && matches!(
                            loc.ty,
                            MirType::Bool | MirType::Int { .. } | MirType::Unknown
                        )
                })
            {
                return None;
            }
            Some((blocks.len(), key))
        })
        .collect();

    if candidates.is_empty() {
        return Vec::new();
    }
    candidates.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    candidates.truncate(MAX_PARTITION_PLACES);

    let mut plans: Vec<Vec<PartitionSpec>> = vec![Vec::with_capacity(candidates.len())];
    for (_, key) in candidates {
        let place = match key {
            CondKey::Local(id) => Place::Local(id),
            CondKey::Global(gid) => Place::Global(gid),
        };
        plans = plans
            .into_iter()
            .flat_map(|plan| {
                let p_place = place.clone();
                [true, false].into_iter().map(move |assume_true| {
                    let mut p = plan.clone();
                    p.push(PartitionSpec {
                        cond_place: p_place.clone(),
                        assume_true,
                    });
                    p
                })
            })
            .collect();
    }
    plans
}

/// Pins each [`PartitionSpec`] to exact `1` (true) or `0` (false) on `state` before running
/// the CFG worklist. Returns `false` iff an assumption contradicts an already-known constant.
pub(super) fn apply_partition_assumptions(
    state: &mut MirState,
    specs: &[PartitionSpec],
    module: &MirModule,
) -> bool {
    for spec in specs {
        let (existing, smt_key) = match &spec.cond_place {
            Place::Local(id) => (
                state
                    .locals
                    .get(id.index())
                    .cloned()
                    .unwrap_or_else(|| MirVal::unknown(MirType::Bool)),
                format!("local_{}", id.0),
            ),
            Place::Global(gid) => {
                let g = module.globals.get(gid.index());
                let gname = g.map_or("global", |g| g.name.as_str());
                let val = state.globals.get(gname).cloned().unwrap_or_else(|| {
                    g.and_then(|g| g.init_const.as_ref()).map_or_else(
                        || MirVal::unknown(MirType::Bool),
                        |op| state.eval_operand(op, module).0,
                    )
                });
                (val, format!("global_{gname}"))
            }
            _ => continue,
        };

        if existing.definitely_null && spec.assume_true
            || existing
                .num
                .exact_val()
                .is_some_and(|c| (c != 0) != spec.assume_true)
            || existing
                .flt
                .as_ref()
                .and_then(|f| f.val)
                .is_some_and(|fv| (fv != 0.0 && !fv.is_nan()) != spec.assume_true)
        {
            return false;
        }

        if existing.ptr.is_some() || matches!(existing.ty, MirType::Ptr { .. }) {
            let mut updated = existing;
            updated.may_be_null = !spec.assume_true;
            updated.definitely_null = !spec.assume_true;
            let _ = state.write_place(&spec.cond_place, updated, (0, 0), module);
            state.push_path_atom(SmtAtom::IsNull {
                var: SmtVar(smt_key.clone()),
                is_null: !spec.assume_true,
            });
            state.push_path_atom(SmtAtom::BoolPred {
                key: smt_key,
                val: spec.assume_true,
            });
            continue;
        }

        let pin_ty = if matches!(existing.ty, MirType::Bool | MirType::Int { .. }) {
            existing.ty
        } else {
            MirType::Bool
        };
        let pin_int = i128::from(spec.assume_true);
        let sym = existing.num.sym.unwrap_or_else(|| smt_key.clone());
        let mut pinned = MirVal::from_int(pin_int, pin_ty);
        pinned.num.sym = Some(sym.clone());
        let _ = state.write_place(&spec.cond_place, pinned, (0, 0), module);
        state.push_path_atom(SmtAtom::BoolPred {
            key: smt_key,
            val: spec.assume_true,
        });
        state.push_path_atom(SmtAtom::LinearCmp {
            lhs: LinearExpr::from_var(SmtVar(sym)),
            op: CmpOp::Eq,
            rhs: pin_int,
        });
    }
    !is_unsat(&state.path_atoms)
}

fn direct_key(place: &Place) -> Option<CondKey> {
    match place {
        Place::Local(id) => Some(CondKey::Local(*id)),
        Place::Global(gid) => Some(CondKey::Global(*gid)),
        _ => None,
    }
}

fn resolve_cond_operand(op: &Operand, temps: &HashMap<LocalId, CondKey>) -> Option<CondKey> {
    let Operand::Copy(place) = op else {
        return None;
    };
    let mut cur = direct_key(place)?;
    for _ in 0..8 {
        match cur {
            CondKey::Local(id) if temps.contains_key(&id) => cur = temps[&id],
            _ => break,
        }
    }
    Some(cur)
}

fn is_bool_const(op: &Operand) -> bool {
    matches!(op, Operand::ConstBool(_) | Operand::ConstInt(0 | 1, _))
}

fn extract_cond_origin(rvalue: &Rvalue, temps: &HashMap<LocalId, CondKey>) -> Option<CondKey> {
    match rvalue {
        Rvalue::Use(op)
        | Rvalue::UnaryOp {
            op: UnaryOp::Not,
            operand: op,
            ..
        }
        | Rvalue::Cast {
            operand: op,
            dst_ty: MirType::Bool,
            ..
        } => resolve_cond_operand(op, temps),
        Rvalue::BinaryOp {
            op: BinOp::Eq | BinOp::Ne,
            left,
            right,
            ..
        } => {
            let op = if is_bool_const(right) {
                left
            } else if is_bool_const(left) {
                right
            } else {
                return None;
            };
            resolve_cond_operand(op, temps)
        }
        _ => None,
    }
}

fn collect_place_index_uses(place: &Place, out: &mut HashSet<CondKey>) {
    match place {
        Place::Index { base, index } => {
            if let Operand::Copy(p) = index.as_ref()
                && let Some(k) = direct_key(p)
            {
                out.insert(k);
            }
            collect_place_index_uses(base, out);
        }
        Place::Field { base, .. } | Place::Deref(base) | Place::UnionAlias(base) => {
            collect_place_index_uses(base, out);
        }
        Place::Local(_) | Place::Global(_) => {}
    }
}

fn collect_rvalue_disqualifications(rvalue: &Rvalue, out: &mut HashSet<CondKey>) {
    let mark_op = |op: &Operand, out: &mut HashSet<CondKey>| {
        if let Operand::Copy(p) = op
            && let Some(k) = direct_key(p)
        {
            out.insert(k);
        }
    };
    match rvalue {
        Rvalue::AddrOf(place) => {
            if let Some(id) = place.root_local() {
                out.insert(CondKey::Local(id));
            }
            if let Some(gid) = place.root_global() {
                out.insert(CondKey::Global(gid));
            }
        }
        Rvalue::BinaryOp {
            op, left, right, ..
        } if !matches!(op, BinOp::And | BinOp::Or)
            && !(matches!(op, BinOp::Eq | BinOp::Ne)
                && (is_bool_const(left) || is_bool_const(right))) =>
        {
            mark_op(left, out);
            mark_op(right, out);
        }
        Rvalue::UnaryOp { op, operand, .. } if *op != UnaryOp::Not => mark_op(operand, out),
        Rvalue::Alloc { count, .. } => mark_op(count, out),
        Rvalue::Use(Operand::Copy(p)) => collect_place_index_uses(p, out),
        _ => {}
    }
}
