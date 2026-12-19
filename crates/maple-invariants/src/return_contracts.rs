//! Mined return-value checking contracts (`RULE_WRONG_RETURN_CHECK = 34`).
//!
//! Scans every call site of every named callee across all lowered [`MirModule`]s
//! and classifies each site as `checked` (destination local is tested in a
//! `Branch`, comparison `BinaryOp`, logical `Not`, or directly returned before
//! any unchecked use) vs `unchecked` (destination ignored or used directly
//! without a check).
//!
//! Invariant law: if `total_sites >= 5`, `checked_ratio >= 0.85`, and
//! `1 <= unchecked_sites <= 2`, flags unchecked call sites where the return
//! value is used before being checked (or completely ignored).

use std::collections::{HashMap, HashSet, VecDeque};

use maple_ir::{Callee, LocalId, MirFn, MirInstKind, MirModule, MirTerm, Operand, Place, Rvalue};

use crate::{
    CalleeKey, InvariantFinding, MAX_MINER_BLOCKS, RULE_WRONG_RETURN_CHECK, is_cmp_op,
    is_not_unary_op, is_test_or_init_fn, rvalue_uses_local,
};

const MIN_TOTAL_SITES: usize = 5;
const MIN_CHECKED_RATIO: f64 = 0.85;
const MAX_UNCHECKED_SITES: usize = 2;
const MAX_SCAN_STEPS: usize = 64;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum SiteStatus {
    Checked,
    UncheckedUsed,
    UncheckedIgnored,
    UncheckedDead,
}

#[derive(Clone, Debug)]
struct CallSite {
    file_id: u32,
    span: (u32, u32),
    status: SiteStatus,
}

/// Mines repository-wide return-check contracts across `modules`.
pub fn mine_return_contracts(modules: &[MirModule]) -> Vec<InvariantFinding> {
    let mut by_callee: HashMap<CalleeKey, Vec<CallSite>> = HashMap::new();

    for module in modules {
        for func in &module.functions {
            if is_test_or_init_fn(func) || func.blocks.len() > MAX_MINER_BLOCKS {
                continue;
            }
            collect_fn_call_sites(module.file_id, func, &mut by_callee);
        }
    }

    let mut findings = Vec::new();
    let mut entries: Vec<(CalleeKey, Vec<CallSite>)> = by_callee.into_iter().collect();
    entries.sort_by(|(a, _), (b, _)| a.cmp(b));

    for (key, sites) in entries {
        let total = sites.len();
        if total < MIN_TOTAL_SITES {
            continue;
        }
        let checked = sites
            .iter()
            .filter(|s| s.status == SiteStatus::Checked)
            .count();
        let unchecked = total - checked;
        if unchecked == 0 || unchecked > MAX_UNCHECKED_SITES {
            continue;
        }
        let ratio = checked as f64 / total as f64;
        if ratio < MIN_CHECKED_RATIO {
            continue;
        }
        let pct = (ratio * 100.0).round() as usize;
        for site in &sites {
            if matches!(
                site.status,
                SiteStatus::UncheckedUsed | SiteStatus::UncheckedIgnored
            ) {
                findings.push(InvariantFinding {
                    file_id: site.file_id,
                    rule_id: RULE_WRONG_RETURN_CHECK,
                    span: site.span,
                    message: format!(
                        "Mined repo contract: callee '{}' return value is checked at {}/{} call sites ({}%), unchecked here",
                        key.display(),
                        checked,
                        total,
                        pct
                    ),
                    support: checked,
                    violations: unchecked,
                    confidence: ratio,
                });
            }
        }
    }

    findings
}

fn collect_fn_call_sites(file_id: u32, func: &MirFn, out: &mut HashMap<CalleeKey, Vec<CallSite>>) {
    for (bi, bb) in func.blocks.iter().enumerate() {
        for (ii, inst) in bb.insts.iter().enumerate() {
            let MirInstKind::Call {
                dest,
                callee,
                is_new,
                ..
            } = &inst.kind
            else {
                continue;
            };
            if *is_new {
                continue;
            }
            let Some(key) = CalleeKey::from_callee(callee) else {
                continue;
            };
            let status = match dest {
                None => SiteStatus::UncheckedIgnored,
                Some(dest_loc) => classify_dest_usage(func, bi, ii + 1, *dest_loc),
            };
            out.entry(key).or_default().push(CallSite {
                file_id,
                span: inst.span,
                status,
            });
        }
    }
}

/// Forward BFS from `(start_bb, start_inst)` tracking simple copy/cast/comparison
/// aliases of `dest_loc` to decide whether the return value is checked before use.
fn classify_dest_usage(
    func: &MirFn,
    start_bb: usize,
    start_inst: usize,
    dest_loc: LocalId,
) -> SiteStatus {
    let mut aliases: HashSet<LocalId> = HashSet::new();
    aliases.insert(dest_loc);
    let mut tracked_places: Vec<Place> = Vec::new();

    let mut saw_checked = false;
    let mut saw_unchecked_use = false;

    let mut queue: VecDeque<(usize, usize)> = VecDeque::new();
    let mut visited: HashSet<usize> = HashSet::new();
    queue.push_back((start_bb, start_inst));

    let mut steps = 0usize;
    while let Some((bi, inst_start)) = queue.pop_front() {
        if bi >= func.blocks.len() || steps >= MAX_SCAN_STEPS {
            break;
        }
        if inst_start == 0 && !visited.insert(bi) {
            continue;
        }
        steps += 1;

        let bb = &func.blocks[bi];
        let mut killed = false;

        for inst in bb.insts.iter().skip(inst_start) {
            match &inst.kind {
                MirInstKind::Assign { dest, rvalue } => {
                    if let Some(outcome) =
                        eval_assign_check_or_use(rvalue, &aliases, &tracked_places)
                    {
                        match outcome {
                            Outcome::Checked => {
                                saw_checked = true;
                                killed = true;
                                break;
                            }
                            Outcome::Alias => {
                                aliases.insert(*dest);
                            }
                            Outcome::UncheckedUse => {
                                saw_unchecked_use = true;
                            }
                        }
                    }
                    if aliases.contains(dest) && !is_alias_assign(rvalue, &aliases, &tracked_places)
                    {
                        aliases.remove(dest);
                        if aliases.is_empty() && tracked_places.is_empty() {
                            killed = true;
                            break;
                        }
                    }
                }
                MirInstKind::Store { place, value } => {
                    if let Place::Local(d) = place {
                        if op_uses_any(value, &aliases) {
                            if is_local_alias_store(value, &aliases) {
                                aliases.insert(*d);
                            } else {
                                saw_unchecked_use = true;
                            }
                        } else if aliases.remove(d)
                            && aliases.is_empty()
                            && tracked_places.is_empty()
                        {
                            killed = true;
                            break;
                        }
                    } else if matches!(place, Place::Global(_) | Place::Field { .. })
                        && is_local_alias_store(value, &aliases)
                    {
                        if !tracked_places.contains(place) {
                            tracked_places.push(place.clone());
                        }
                    } else if place_depends_on_any(place, &aliases) || op_uses_any(value, &aliases)
                    {
                        saw_unchecked_use = true;
                    }
                }
                MirInstKind::Call {
                    dest, callee, args, ..
                } => {
                    let used_in_recv = matches!(
                        callee,
                        Callee::Method { receiver, .. } | Callee::Indirect(receiver)
                            if op_uses_any(receiver, &aliases)
                    );
                    let used_in_args = args.iter().any(|arg| op_uses_any(arg, &aliases));
                    if used_in_recv || used_in_args {
                        saw_unchecked_use = true;
                    }
                    if let Some(d) = dest
                        && aliases.contains(d)
                    {
                        aliases.remove(d);
                        if aliases.is_empty() {
                            killed = true;
                            break;
                        }
                    }
                }
                MirInstKind::Nop => {}
            }
        }

        if saw_checked {
            return SiteStatus::Checked;
        }
        if killed {
            continue;
        }

        match &bb.term {
            MirTerm::Branch {
                cond,
                then_bb,
                else_bb,
                ..
            } => {
                if op_uses_any(cond, &aliases) {
                    return SiteStatus::Checked;
                }
                if !saw_unchecked_use {
                    let ti = then_bb.index();
                    let ei = else_bb.index();
                    if ti < func.blocks.len() && !visited.contains(&ti) {
                        queue.push_back((ti, 0));
                    }
                    if ei < func.blocks.len() && ei != ti && !visited.contains(&ei) {
                        queue.push_back((ei, 0));
                    }
                }
            }
            MirTerm::Return(Some(op), _) => {
                if op_uses_any(op, &aliases) && !saw_unchecked_use {
                    return SiteStatus::Checked;
                }
                if op_uses_any(op, &aliases) {
                    saw_unchecked_use = true;
                }
            }
            MirTerm::Goto(next) => {
                if !saw_unchecked_use {
                    let ni = next.index();
                    if ni < func.blocks.len() && !visited.contains(&ni) {
                        queue.push_back((ni, 0));
                    }
                }
            }
            MirTerm::Return(None, _) | MirTerm::Unreachable => {}
        }
    }

    if saw_checked {
        SiteStatus::Checked
    } else if saw_unchecked_use {
        SiteStatus::UncheckedUsed
    } else {
        SiteStatus::UncheckedDead
    }
}

enum Outcome {
    Checked,
    Alias,
    UncheckedUse,
}

fn eval_assign_check_or_use(
    rvalue: &Rvalue,
    aliases: &HashSet<LocalId>,
    tracked_places: &[Place],
) -> Option<Outcome> {
    let uses_local = aliases.iter().any(|&loc| rvalue_uses_local(rvalue, loc));
    let uses_place = !tracked_places.is_empty() && rvalue_reads_place(rvalue, tracked_places);
    if !uses_local && !uses_place {
        return None;
    }
    match rvalue {
        Rvalue::Use(Operand::Copy(Place::Local(src)))
        | Rvalue::Cast {
            operand: Operand::Copy(Place::Local(src)),
            ..
        } if aliases.contains(src) => Some(Outcome::Alias),
        Rvalue::Use(Operand::Copy(p))
        | Rvalue::Cast {
            operand: Operand::Copy(p),
            ..
        } if tracked_places.contains(p) => Some(Outcome::Alias),
        Rvalue::BinaryOp { op, .. } if is_cmp_op(op) => Some(Outcome::Checked),
        Rvalue::UnaryOp { op, .. } if is_not_unary_op(op) => Some(Outcome::Checked),
        _ => Some(Outcome::UncheckedUse),
    }
}

fn rvalue_reads_place(rvalue: &Rvalue, places: &[Place]) -> bool {
    let op_match = |op: &Operand| matches!(op, Operand::Copy(p) if places.contains(p));
    match rvalue {
        Rvalue::Use(op)
        | Rvalue::UnaryOp { operand: op, .. }
        | Rvalue::Cast { operand: op, .. } => op_match(op),
        Rvalue::BinaryOp { left, right, .. } => op_match(left) || op_match(right),
        _ => false,
    }
}

fn is_alias_assign(rvalue: &Rvalue, aliases: &HashSet<LocalId>, tracked_places: &[Place]) -> bool {
    matches!(
        rvalue,
        Rvalue::Use(Operand::Copy(Place::Local(src)))
            | Rvalue::Cast {
                operand: Operand::Copy(Place::Local(src)),
                ..
            } if aliases.contains(src)
    ) || matches!(
        rvalue,
        Rvalue::Use(Operand::Copy(p))
            | Rvalue::Cast {
                operand: Operand::Copy(p),
                ..
            } if tracked_places.contains(p)
    )
}

fn is_local_alias_store(value: &Operand, aliases: &HashSet<LocalId>) -> bool {
    matches!(value, Operand::Copy(Place::Local(src)) if aliases.contains(src))
}

fn op_uses_any(op: &Operand, locals: &HashSet<LocalId>) -> bool {
    locals.iter().any(|&l| op.uses_local(l))
}

fn place_depends_on_any(place: &Place, locals: &HashSet<LocalId>) -> bool {
    locals.iter().any(|&l| place.uses_local(l))
}
