//! Mined acquire/release resource lifecycle pairing (`RULE_RESOURCE_LEAK = 41`).
//!
//! Discovers `(acquire_fn, release_fn)` pairs directly from the repository's own
//! CFGs with zero hardcoded API names: when a handle returned by `A()` is passed
//! to a terminal void call `R(h)` along normal exit paths in `>= 4` distinct
//! functions (`release_ratio >= 0.80`), `(A, R)` is learned as a resource
//! lifecycle pair.
//!
//! Flags early-return / exit paths in functions that acquire via `A()` (on the
//! non-null branch) and return without calling `R()`, returning the handle, or
//! storing it into a global, struct field, or out-parameter.

use std::collections::{HashMap, HashSet, VecDeque};

use maple_ir::{Callee, LocalId, MirFn, MirInstKind, MirModule, MirTerm, Operand, Place, Rvalue};

use crate::{
    CalleeKey, InvariantFinding, MAX_MINER_BLOCKS, RULE_RESOURCE_LEAK, collect_simple_aliases,
    is_cmp_op, is_not_unary_op, rvalue_uses_local,
};

const MIN_PAIR_FUNCTIONS: usize = 4;
const MIN_RELEASE_RATIO: f64 = 0.80;

type FnKey = (u32, u32);
type PairKey = (CalleeKey, CalleeKey);
type FnAcquires<'a> = (&'a MirModule, &'a MirFn, Vec<(CalleeKey, AcquireSite)>);

#[derive(Clone, Debug)]
struct AcquireSite {
    file_id: u32,
    fn_key: (u32, u32),
    bb_idx: usize,
    inst_idx: usize,
    dest: LocalId,
    span: (u32, u32),
    aliases: HashSet<LocalId>,
    escaped_always: bool,
    released_by: Vec<CalleeKey>,
    terminal_releases: HashSet<CalleeKey>,
}

/// Mines repository-specific `(acquire_fn, release_fn)` resource lifecycles and
/// flags leaking return paths.
pub fn mine_pair_lifecycle(modules: &[MirModule]) -> Vec<InvariantFinding> {
    let mut acquires_by_fn: Vec<FnAcquires<'_>> = Vec::new();
    // acq -> non-escaping fn set
    let mut acq_fns: HashMap<CalleeKey, HashSet<FnKey>> = HashMap::new();
    // (acq, rel) -> fn set where rel terminates the handle along a normal path
    let mut pair_fns: HashMap<PairKey, HashSet<FnKey>> = HashMap::new();
    // (acq, rel) -> fn set where rel ignores return value
    let mut pair_void_fns: HashMap<PairKey, HashSet<FnKey>> = HashMap::new();

    for module in modules {
        for func in &module.functions {
            if func.is_test || func.blocks.len() > MAX_MINER_BLOCKS {
                continue;
            }
            let fn_acqs = scan_fn_acquires(module.file_id, func);
            if fn_acqs.is_empty() {
                continue;
            }
            for (acq_key, site) in &fn_acqs {
                if !site.escaped_always {
                    acq_fns
                        .entry(acq_key.clone())
                        .or_default()
                        .insert(site.fn_key);
                }
                for rel_key in &site.terminal_releases {
                    pair_fns
                        .entry((acq_key.clone(), rel_key.clone()))
                        .or_default()
                        .insert(site.fn_key);
                }
                for rel_key in &site.released_by {
                    pair_void_fns
                        .entry((acq_key.clone(), rel_key.clone()))
                        .or_default()
                        .insert(site.fn_key);
                }
            }
            acquires_by_fn.push((module, func, fn_acqs));
        }
    }

    // Phase 1: learn `(acquire_fn, release_fn)` pairs.
    let mut learned: Vec<(CalleeKey, CalleeKey, usize, usize, f64)> = Vec::new();
    let mut pair_entries: Vec<(PairKey, HashSet<FnKey>)> = pair_fns.into_iter().collect();
    pair_entries.sort_by(|(a, _), (b, _)| a.cmp(b));

    for ((acq, rel), fns) in pair_entries {
        if acq == rel {
            continue;
        }
        let pair_count = fns.len();
        if pair_count < MIN_PAIR_FUNCTIONS {
            continue;
        }
        let acq_count = acq_fns.get(&acq).map_or(0, HashSet::len).max(pair_count);
        let ratio = pair_count as f64 / acq_count as f64;
        if ratio < MIN_RELEASE_RATIO {
            continue;
        }
        let void_count = pair_void_fns
            .get(&(acq.clone(), rel.clone()))
            .map_or(0, HashSet::len);
        if (void_count as f64 / pair_count as f64) < MIN_RELEASE_RATIO {
            continue;
        }
        learned.push((acq, rel, pair_count, acq_count, ratio));
    }

    // Phase 2: flag leaking return paths for each learned pair.
    let mut findings = Vec::new();
    for (acq, rel, pair_count, acq_count, ratio) in learned {
        let pct = (ratio * 100.0).round() as usize;
        let mut pair_leaks: Vec<(u32, (u32, u32))> = Vec::new();

        for (_module, func, fn_acqs) in &acquires_by_fn {
            for (acq_key, site) in fn_acqs {
                if acq_key != &acq {
                    continue;
                }
                let leaks = find_leaking_returns(func, site, &rel);
                for span in leaks {
                    pair_leaks.push((site.file_id, span));
                }
            }
        }

        let violation_count = pair_leaks.len();
        for (file_id, span) in pair_leaks {
            findings.push(InvariantFinding {
                file_id,
                rule_id: RULE_RESOURCE_LEAK,
                span,
                message: format!(
                    "Mined repo lifecycle: handle acquired by '{}' is released by '{}' in {}/{} functions ({}%), leaked on return path here",
                    acq.display(),
                    rel.display(),
                    pair_count,
                    acq_count,
                    pct
                ),
                support: pair_count,
                violations: violation_count,
                confidence: ratio,
            });
        }
    }

    findings
}

fn scan_fn_acquires(file_id: u32, func: &MirFn) -> Vec<(CalleeKey, AcquireSite)> {
    let mut out = Vec::new();
    let fn_key = (file_id, func.id.0);

    for (bi, bb) in func.blocks.iter().enumerate() {
        for (ii, inst) in bb.insts.iter().enumerate() {
            let MirInstKind::Call {
                dest: Some(dest),
                callee,
                ..
            } = &inst.kind
            else {
                continue;
            };
            let Some(acq_key) = CalleeKey::from_callee(callee) else {
                continue;
            };
            let aliases = collect_simple_aliases(func, *dest);
            let escaped_always = handle_always_escapes(func, bi, ii + 1, &aliases);

            let (terminal_releases, void_releases) =
                find_terminal_releases(func, bi, ii + 1, &aliases, &acq_key);

            out.push((
                acq_key,
                AcquireSite {
                    file_id,
                    fn_key,
                    bb_idx: bi,
                    inst_idx: ii,
                    dest: *dest,
                    span: inst.span,
                    aliases,
                    escaped_always,
                    released_by: void_releases.into_iter().collect(),
                    terminal_releases,
                },
            ));
        }
    }

    out
}

/// Returns `true` if every reachable `Return` either returns an alias of the
/// handle or is preceded by a store escaping the handle to a global/field/out-param.
fn handle_always_escapes(
    func: &MirFn,
    start_bb: usize,
    start_inst: usize,
    aliases: &HashSet<LocalId>,
) -> bool {
    let mut saw_escape = false;
    let mut saw_non_escape_ret = false;

    let mut visited_entry: HashSet<usize> = HashSet::new();
    let mut queue: VecDeque<(usize, usize, bool)> = VecDeque::new();
    queue.push_back((start_bb, start_inst, false));

    while let Some((bi, inst_start, mut escaped)) = queue.pop_front() {
        if bi >= func.blocks.len() {
            continue;
        }
        if inst_start == 0 && !visited_entry.insert(bi) {
            continue;
        }
        let bb = &func.blocks[bi];
        for inst in bb.insts.iter().skip(inst_start) {
            if inst_escapes_handle(&inst.kind, aliases) {
                escaped = true;
                saw_escape = true;
            }
        }
        match &bb.term {
            MirTerm::Return(ret_op, _) => {
                let returned_handle = ret_op.as_ref().is_some_and(|op| op_uses_any(op, aliases));
                if returned_handle {
                    saw_escape = true;
                } else if !escaped {
                    saw_non_escape_ret = true;
                }
            }
            MirTerm::Goto(next) => {
                let ni = next.index();
                if ni < func.blocks.len() {
                    queue.push_back((ni, 0, escaped));
                }
            }
            MirTerm::Branch {
                cond,
                then_bb,
                else_bb,
                ..
            } => {
                let (skip_then, skip_else) = branch_null_edges(bb, cond, aliases);
                let ti = then_bb.index();
                let ei = else_bb.index();
                if !skip_then && ti < func.blocks.len() {
                    queue.push_back((ti, 0, escaped));
                }
                if !skip_else && ei < func.blocks.len() && ei != ti {
                    queue.push_back((ei, 0, escaped));
                }
            }
            MirTerm::Unreachable => {}
        }
    }

    saw_escape && !saw_non_escape_ret
}

/// Discovers candidate release calls `R(h)` reachable from `(start_bb, start_inst)`
/// such that `h` is NOT used again after `R(h)` along normal exit paths.
fn find_terminal_releases(
    func: &MirFn,
    start_bb: usize,
    start_inst: usize,
    aliases: &HashSet<LocalId>,
    acq_key: &CalleeKey,
) -> (HashSet<CalleeKey>, HashSet<CalleeKey>) {
    let mut terminal = HashSet::new();
    let mut void_calls = HashSet::new();

    let mut queue: VecDeque<(usize, usize)> = VecDeque::new();
    let mut visited: HashSet<usize> = HashSet::new();
    queue.push_back((start_bb, start_inst));

    while let Some((bi, inst_start)) = queue.pop_front() {
        if bi >= func.blocks.len() {
            continue;
        }
        if inst_start == 0 && !visited.insert(bi) {
            continue;
        }
        let bb = &func.blocks[bi];
        for (offset, inst) in bb.insts.iter().skip(inst_start).enumerate() {
            let ii = inst_start + offset;
            if let MirInstKind::Call {
                dest, callee, args, ..
            } = &inst.kind
                && let Some(rel_key) = CalleeKey::from_callee(callee)
                && &rel_key != acq_key
                && call_consumes_handle(callee, args, aliases)
            {
                if dest.is_none() {
                    void_calls.insert(rel_key.clone());
                }
                if !handle_used_after(func, bi, ii + 1, aliases) {
                    terminal.insert(rel_key);
                }
            }
        }
        for succ in bb.term.successors() {
            let si = succ.index();
            if si < func.blocks.len() && !visited.contains(&si) {
                queue.push_back((si, 0));
            }
        }
    }

    (terminal, void_calls)
}

fn handle_used_after(
    func: &MirFn,
    start_bb: usize,
    start_inst: usize,
    aliases: &HashSet<LocalId>,
) -> bool {
    let mut queue: VecDeque<(usize, usize)> = VecDeque::new();
    let mut visited: HashSet<usize> = HashSet::new();
    queue.push_back((start_bb, start_inst));

    while let Some((bi, inst_start)) = queue.pop_front() {
        if bi >= func.blocks.len() {
            continue;
        }
        if inst_start == 0 && !visited.insert(bi) {
            continue;
        }
        let bb = &func.blocks[bi];
        for inst in bb.insts.iter().skip(inst_start) {
            match &inst.kind {
                MirInstKind::Call { callee, args, .. }
                    if call_consumes_handle(callee, args, aliases) =>
                {
                    return true;
                }
                MirInstKind::Store { place, value }
                    if aliases.iter().any(|&l| place.uses_local(l))
                        || op_uses_any(value, aliases) =>
                {
                    return true;
                }
                MirInstKind::Assign { rvalue, .. }
                    if aliases.iter().any(|&l| rvalue_uses_local(rvalue, l)) =>
                {
                    return true;
                }
                _ => {}
            }
        }
        match &bb.term {
            MirTerm::Return(Some(op), _) if op_uses_any(op, aliases) => return true,
            MirTerm::Branch { cond, .. } if op_uses_any(cond, aliases) => return true,
            _ => {
                for succ in bb.term.successors() {
                    let si = succ.index();
                    if si < func.blocks.len() && !visited.contains(&si) {
                        queue.push_back((si, 0));
                    }
                }
            }
        }
    }

    false
}

/// Finds all return spans reachable from `site` while the acquired handle is
/// live (non-null branch, not released by `rel`, not returned, and not escaped).
fn find_leaking_returns(func: &MirFn, site: &AcquireSite, rel: &CalleeKey) -> Vec<(u32, u32)> {
    let mut leaks: Vec<(u32, u32)> = Vec::new();
    let mut seen_ret_blocks: HashSet<usize> = HashSet::new();

    let mut queue: VecDeque<(usize, usize)> = VecDeque::new();
    let mut visited_entry: HashSet<usize> = HashSet::new();
    queue.push_back((site.bb_idx, site.inst_idx + 1));

    while let Some((bi, inst_start)) = queue.pop_front() {
        if bi >= func.blocks.len() {
            continue;
        }
        if inst_start == 0 && !visited_entry.insert(bi) {
            continue;
        }
        let bb = &func.blocks[bi];
        let mut live = true;

        for inst in bb.insts.iter().skip(inst_start) {
            if inst_escapes_handle(&inst.kind, &site.aliases) {
                live = false;
                break;
            }
            if let MirInstKind::Call { callee, args, .. } = &inst.kind
                && CalleeKey::from_callee(callee).as_ref() == Some(rel)
                && call_consumes_handle(callee, args, &site.aliases)
            {
                live = false;
                break;
            }
            if let MirInstKind::Assign { dest, rvalue } = &inst.kind
                && *dest == site.dest
                && !aliases_preserve(rvalue, &site.aliases)
            {
                live = false;
                break;
            }
            if let MirInstKind::Store {
                place: Place::Local(dest),
                value,
            } = &inst.kind
                && *dest == site.dest
                && !matches!(value, Operand::Copy(Place::Local(src)) if site.aliases.contains(src))
            {
                live = false;
                break;
            }
        }

        if !live {
            continue;
        }

        match &bb.term {
            MirTerm::Return(ret_op, ret_span) => {
                let returns_handle = ret_op
                    .as_ref()
                    .is_some_and(|op| op_uses_any(op, &site.aliases));
                if !returns_handle && seen_ret_blocks.insert(bi) {
                    let span = if *ret_span != (0, 0) {
                        *ret_span
                    } else {
                        site.span
                    };
                    leaks.push(span);
                }
            }
            MirTerm::Goto(next) => {
                let ni = next.index();
                if ni < func.blocks.len() && !visited_entry.contains(&ni) {
                    queue.push_back((ni, 0));
                }
            }
            MirTerm::Branch {
                cond,
                then_bb,
                else_bb,
                ..
            } => {
                let (skip_then, skip_else) = branch_null_edges(bb, cond, &site.aliases);
                let ti = then_bb.index();
                let ei = else_bb.index();
                if !skip_then && ti < func.blocks.len() && !visited_entry.contains(&ti) {
                    queue.push_back((ti, 0));
                }
                if !skip_else && ei < func.blocks.len() && ei != ti && !visited_entry.contains(&ei)
                {
                    queue.push_back((ei, 0));
                }
            }
            MirTerm::Unreachable => {}
        }
    }

    leaks
}

/// Identifies branch edges proving the acquired handle is null/zero/invalid
/// (e.g., `if (!h) return -1;` or `if (h == NULL) return -1;`).
fn branch_null_edges(
    bb: &maple_ir::BasicBlock,
    cond: &Operand,
    aliases: &HashSet<LocalId>,
) -> (bool, bool) {
    let Operand::Copy(Place::Local(cond_loc)) = cond else {
        return (false, false);
    };
    if aliases.contains(cond_loc) {
        // `if (h)` -> else edge is null.
        return (false, true);
    }
    let Some(def) = bb
        .insts
        .iter()
        .rev()
        .find(|i| matches!(i.kind, MirInstKind::Assign { dest, .. } if dest == *cond_loc))
    else {
        return (false, false);
    };
    let MirInstKind::Assign { rvalue, .. } = &def.kind else {
        return (false, false);
    };
    match rvalue {
        Rvalue::UnaryOp { op, operand, .. }
            if is_not_unary_op(op) && op_uses_any(operand, aliases) =>
        {
            // `if (!h)` -> then edge is null.
            (true, false)
        }
        Rvalue::BinaryOp {
            op, left, right, ..
        } if is_cmp_op(op) => {
            let op_name = format!("{op:?}");
            let is_handle_cmp = (op_uses_any(left, aliases) && is_null_or_zero(right))
                || (op_uses_any(right, aliases) && is_null_or_zero(left));
            if !is_handle_cmp {
                return (false, false);
            }
            match op_name.as_str() {
                "Eq" | "Is" => (true, false),
                "Ne" | "IsNot" => (false, true),
                _ => (false, false),
            }
        }
        _ => (false, false),
    }
}

fn is_null_or_zero(op: &Operand) -> bool {
    matches!(
        op,
        Operand::ConstNull | Operand::ConstInt(0, _) | Operand::ConstBool(false)
    )
}

fn call_consumes_handle(callee: &Callee, args: &[Operand], aliases: &HashSet<LocalId>) -> bool {
    let in_recv = matches!(
        callee,
        Callee::Method { receiver, .. } if op_uses_any(receiver, aliases)
    );
    in_recv || args.iter().any(|arg| op_uses_any(arg, aliases))
}

fn inst_escapes_handle(kind: &MirInstKind, aliases: &HashSet<LocalId>) -> bool {
    let MirInstKind::Store { place, value } = kind else {
        return false;
    };
    if !op_uses_any(value, aliases) {
        return false;
    }
    matches!(
        place,
        Place::Global(_) | Place::Field { .. } | Place::Index { .. } | Place::Deref(_)
    )
}

fn aliases_preserve(rvalue: &Rvalue, aliases: &HashSet<LocalId>) -> bool {
    matches!(
        rvalue,
        Rvalue::Use(Operand::Copy(Place::Local(src)))
            | Rvalue::Cast {
                operand: Operand::Copy(Place::Local(src)),
                ..
            } if aliases.contains(src)
    )
}

fn op_uses_any(op: &Operand, locals: &HashSet<LocalId>) -> bool {
    locals.iter().any(|&l| op.uses_local(l))
}
