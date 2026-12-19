//! Mined access-guard / lock dominance invariants
//! (`RULE_MISSING_AUTH = 56`, `RULE_SHARED_STATE_RACE = 72`).
//!
//! For every sensitive state target `X` (global write, struct/class field write,
//! or mutation helper call) accessed across at least 5 distinct non-test,
//! non-init/non-constructor functions, computes the set of guard callees `G`
//! that strictly dominate every access to `X` in each function's MIR CFG.
//!
//! Invariant law: if a specific guard callee `G` dominates accesses to `X` in
//! `>= 85%` of functions (`support >= 4`, `1 <= violations <= 2`), flags the
//! first unguarded access in each violating function.

use std::collections::{HashMap, HashSet};

use maple_ir::{LocalId, MirFn, MirInstKind, MirModule, MirTerm, Operand, Place, Rvalue};

use crate::{
    CalleeKey, InvariantFinding, MAX_MINER_BLOCKS, RULE_MISSING_AUTH, RULE_SHARED_STATE_RACE,
    compute_dominators, is_cmp_op, is_not_unary_op, is_test_or_init_fn,
};

const MIN_TARGET_FNS: usize = 5;
const MIN_SUPPORT_FNS: usize = 4;
const MIN_GUARD_RATIO: f64 = 0.85;
const MAX_VIOLATION_FNS: usize = 2;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum TargetKey {
    Global(String),
    Field(String),
    Call(CalleeKey),
}

impl TargetKey {
    fn display(&self) -> &str {
        match self {
            Self::Global(s) | Self::Field(s) => s,
            Self::Call(k) => k.display(),
        }
    }
}

#[derive(Clone, Debug)]
struct AccessSite {
    file_id: u32,
    span: (u32, u32),
    dom_guards: HashSet<CalleeKey>,
}

#[derive(Clone, Debug)]
struct FnTargetRecord {
    accesses: Vec<AccessSite>,
}

type FnKey = (u32, u32);
type TargetMap = HashMap<TargetKey, HashMap<FnKey, FnTargetRecord>>;

/// Mines repository-wide guard/lock dominance invariants across `modules`.
pub fn mine_guard_dominance(modules: &[MirModule]) -> Vec<InvariantFinding> {
    // Separate C/C++ translation units that each define their own `main()` entry point
    // are independent programs rather than callers sharing a repository-wide invariant.
    let c_main_count = modules
        .iter()
        .filter(|m| {
            matches!(m.language, "c" | "cpp")
                && m.functions.iter().any(|f| !f.is_test && f.name == "main")
        })
        .count();
    let mut findings = Vec::new();
    if c_main_count >= 2 {
        let mut non_c_main = Vec::new();
        for m in modules {
            let has_c_main = matches!(m.language, "c" | "cpp")
                && m.functions.iter().any(|f| !f.is_test && f.name == "main");
            if has_c_main {
                findings.extend(mine_guard_dominance_group(std::slice::from_ref(m)));
            } else {
                non_c_main.push(m);
            }
        }
        if !non_c_main.is_empty() {
            findings.extend(mine_guard_dominance_refs(&non_c_main));
        }
        return findings;
    }
    mine_guard_dominance_group(modules)
}

fn mine_guard_dominance_group(modules: &[MirModule]) -> Vec<InvariantFinding> {
    let refs: Vec<&MirModule> = modules.iter().collect();
    mine_guard_dominance_refs(&refs)
}

fn mine_guard_dominance_refs(modules: &[&MirModule]) -> Vec<InvariantFinding> {
    let mut by_target: TargetMap = HashMap::new();

    for module in modules {
        for func in &module.functions {
            if is_test_or_init_fn(func) || func.blocks.len() > MAX_MINER_BLOCKS {
                continue;
            }
            collect_fn_target_accesses(module, func, &mut by_target);
        }
    }

    let mut findings = Vec::new();
    let mut targets: Vec<(TargetKey, HashMap<FnKey, FnTargetRecord>)> =
        by_target.into_iter().collect();
    targets.sort_by(|(a, _), (b, _)| a.cmp(b));

    for (target, fn_map) in targets {
        let total_fns = fn_map.len();
        if total_fns < MIN_TARGET_FNS {
            continue;
        }

        // Gather candidate guards that dominate all accesses in at least one function.
        let mut guard_support: HashMap<CalleeKey, usize> = HashMap::new();
        for rec in fn_map.values() {
            if rec.accesses.is_empty() {
                continue;
            }
            let mut common = rec.accesses[0].dom_guards.clone();
            for acc in rec.accesses.iter().skip(1) {
                common.retain(|g| acc.dom_guards.contains(g));
                if common.is_empty() {
                    break;
                }
            }
            for g in common {
                if let TargetKey::Call(ref tk) = target
                    && tk == &g
                {
                    continue;
                }
                *guard_support.entry(g).or_default() += 1;
            }
        }

        let mut guards: Vec<(CalleeKey, usize)> = guard_support.into_iter().collect();
        guards.sort_by(|(a, _), (b, _)| a.cmp(b));

        for (guard, support) in guards {
            let violations = total_fns - support;
            if support < MIN_SUPPORT_FNS || violations == 0 || violations > MAX_VIOLATION_FNS {
                continue;
            }
            let ratio = support as f64 / total_fns as f64;
            if ratio < MIN_GUARD_RATIO {
                continue;
            }
            let pct = (ratio * 100.0).round() as usize;
            let rule_id = classify_guard_rule(&guard);

            let mut fn_entries: Vec<(&(u32, u32), &FnTargetRecord)> = fn_map.iter().collect();
            fn_entries.sort_by_key(|(fk, _)| **fk);

            for (_, rec) in fn_entries {
                if let Some(unguarded) =
                    rec.accesses.iter().find(|a| !a.dom_guards.contains(&guard))
                {
                    findings.push(InvariantFinding {
                        file_id: unguarded.file_id,
                        rule_id,
                        span: unguarded.span,
                        message: format!(
                            "Mined repo invariant: mutations to '{}' are dominated by guard '{}' in {}/{} functions ({}%), unguarded here",
                            target.display(),
                            guard.display(),
                            support,
                            total_fns,
                            pct
                        ),
                        support,
                        violations,
                        confidence: ratio,
                    });
                }
            }
        }
    }

    findings
}

fn classify_guard_rule(guard: &CalleeKey) -> u32 {
    let lower = guard.display().to_ascii_lowercase();
    if lower.contains("lock")
        || lower.contains("mutex")
        || lower.contains("semaphore")
        || lower.contains("rwlock")
        || lower.contains("critical")
    {
        RULE_SHARED_STATE_RACE
    } else {
        RULE_MISSING_AUTH
    }
}

enum GuardTarget<'a> {
    Store(&'a Place),
    Call(&'a [Operand]),
}

struct BlockCall {
    inst_idx: usize,
    key: CalleeKey,
    dest: Option<LocalId>,
    is_branch_guard: bool,
    is_lock: bool,
}

fn collect_fn_target_accesses(
    module: &MirModule,
    func: &MirFn,
    out: &mut HashMap<TargetKey, HashMap<(u32, u32), FnTargetRecord>>,
) {
    let (reachable, dom) = compute_dominators(func);
    if reachable.is_empty() {
        return;
    }

    // Record call-site guard metadata for every call in reachable blocks.
    let mut block_calls: Vec<Vec<BlockCall>> = (0..func.blocks.len()).map(|_| Vec::new()).collect();
    let branch_tested_locals = collect_branch_tested_locals(func);

    for (bi, bb) in func.blocks.iter().enumerate() {
        if !reachable[bi] {
            continue;
        }
        for (ii, inst) in bb.insts.iter().enumerate() {
            if let MirInstKind::Call { dest, callee, .. } = &inst.kind
                && let Some(key) = CalleeKey::from_callee(callee)
            {
                let is_branch_guard = dest.is_some_and(|d| branch_tested_locals.contains(&d));
                let is_lock = classify_guard_rule(&key) == RULE_SHARED_STATE_RACE;
                block_calls[bi].push(BlockCall {
                    inst_idx: ii,
                    key,
                    dest: *dest,
                    is_branch_guard,
                    is_lock,
                });
            }
        }
    }

    let fn_key = (module.file_id, func.id.0);

    for (bi, bb) in func.blocks.iter().enumerate() {
        if !reachable[bi] {
            continue;
        }
        for (ii, inst) in bb.insts.iter().enumerate() {
            match &inst.kind {
                MirInstKind::Store { place, .. } => {
                    let Some(target) = classify_store_target(module, func, place) else {
                        continue;
                    };
                    // Require a branch-conditioned guard (e.g. `if (!auth()) return;`) or a
                    // lock/mutex acquisition; exclude factory calls producing `place`'s base.
                    let dom_guards = collect_dominating_callees(
                        &dom[bi],
                        bi,
                        ii,
                        &block_calls,
                        func,
                        GuardTarget::Store(place),
                    );
                    out.entry(target)
                        .or_default()
                        .entry(fn_key)
                        .or_insert_with(|| FnTargetRecord {
                            accesses: Vec::new(),
                        })
                        .accesses
                        .push(AccessSite {
                            file_id: module.file_id,
                            span: inst.span,
                            dom_guards,
                        });
                }
                MirInstKind::Call {
                    callee,
                    args,
                    is_new,
                    ..
                } if !*is_new => {
                    let Some(callee_key) = CalleeKey::from_callee(callee) else {
                        continue;
                    };
                    if is_non_security_libc_callee(callee_key.display()) {
                        continue;
                    }
                    let mut consumed: Vec<Operand> = args.to_vec();
                    if let maple_ir::Callee::Method { receiver, .. }
                    | maple_ir::Callee::Indirect(receiver) = callee
                    {
                        consumed.push(receiver.clone());
                    }
                    let dom_guards = collect_dominating_callees(
                        &dom[bi],
                        bi,
                        ii,
                        &block_calls,
                        func,
                        GuardTarget::Call(&consumed),
                    );
                    out.entry(TargetKey::Call(callee_key))
                        .or_default()
                        .entry(fn_key)
                        .or_insert_with(|| FnTargetRecord {
                            accesses: Vec::new(),
                        })
                        .accesses
                        .push(AccessSite {
                            file_id: module.file_id,
                            span: inst.span,
                            dom_guards,
                        });
                }
                _ => {}
            }
        }
    }
}

fn collect_dominating_callees(
    dom_row: &[bool],
    cur_bi: usize,
    cur_ii: usize,
    block_calls: &[Vec<BlockCall>],
    func: &MirFn,
    target: GuardTarget<'_>,
) -> HashSet<CalleeKey> {
    let allow_void_guard = matches!(target, GuardTarget::Store(_));
    let mut guards = HashSet::new();
    for (di, &is_dom) in dom_row.iter().enumerate() {
        if !is_dom || di >= block_calls.len() {
            continue;
        }
        for bc in &block_calls[di] {
            if di == cur_bi && bc.inst_idx >= cur_ii {
                continue;
            }
            let is_void_guard = allow_void_guard && bc.dest.is_none();
            if !bc.is_branch_guard && !bc.is_lock && !is_void_guard {
                continue;
            }
            if !bc.is_lock && is_non_security_libc_callee(bc.key.display()) {
                continue;
            }
            // Data-dependency exclusion: a call whose returned handle is the base object
            // being mutated or an argument/receiver of the target call is a factory/producer
            // (e.g. `fp = fopen(...); fstat(fp);`), not an access guard.
            if let Some(d) = bc.dest {
                let aliases = crate::collect_simple_aliases(func, d);
                let produces_target = match target {
                    GuardTarget::Store(p) => aliases.iter().any(|&a| p.root_local() == Some(a)),
                    GuardTarget::Call(ops) => ops
                        .iter()
                        .any(|op| aliases.iter().any(|&a| op.uses_local(a))),
                };
                if produces_target {
                    continue;
                }
            }
            guards.insert(bc.key.clone());
        }
    }
    guards
}

fn is_non_security_libc_callee(name: &str) -> bool {
    let tail = name.rsplit("::").next().unwrap_or(name);
    let tail = tail.rsplit('.').next().unwrap_or(tail);
    let lower = tail.to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "malloc"
            | "calloc"
            | "realloc"
            | "free"
            | "strdup"
            | "strndup"
            | "isalnum"
            | "isalpha"
            | "isblank"
            | "iscntrl"
            | "isdigit"
            | "isgraph"
            | "islower"
            | "isprint"
            | "ispunct"
            | "isspace"
            | "isupper"
            | "isxdigit"
            | "tolower"
            | "toupper"
            | "strlen"
            | "strnlen"
            | "strcmp"
            | "strncmp"
            | "strchr"
            | "strrchr"
            | "strstr"
            | "strcspn"
            | "strspn"
            | "memcpy"
            | "memmove"
            | "memset"
            | "memcmp"
            | "printf"
            | "fprintf"
            | "sprintf"
            | "snprintf"
            | "puts"
            | "fputs"
            | "putchar"
            | "getchar"
            | "atoi"
            | "atol"
            | "atoll"
            | "atof"
            | "strtol"
            | "strtoul"
            | "strtoll"
            | "strtod"
            | "abs"
            | "labs"
            | "fabs"
    )
}

fn classify_store_target(module: &MirModule, func: &MirFn, place: &Place) -> Option<TargetKey> {
    if let Some((base, field)) = outermost_field(place) {
        let prefix = match base {
            Place::Global(gid) => module.globals.get(gid.index()).map(|g| g.name.as_str()),
            Place::Local(lid) => func.locals.get(lid.index()).and_then(|loc| {
                loc.type_name
                    .as_deref()
                    .or(if matches!(loc.name.as_str(), "this" | "self") {
                        func.class_name.as_deref()
                    } else {
                        None
                    })
            }),
            _ => None,
        };
        let key = match prefix {
            Some(p) if !p.is_empty() => format!("{p}.{field}"),
            _ => field.to_string(),
        };
        return Some(TargetKey::Field(key));
    }
    if let Some(gid) = place.root_global() {
        let name = module.globals.get(gid.index())?.name.clone();
        if !name.is_empty() {
            return Some(TargetKey::Global(name));
        }
    }
    None
}

fn outermost_field(place: &Place) -> Option<(&Place, &str)> {
    match place {
        Place::Field { base, field } => Some((strip_deref_and_alias(base), field.as_str())),
        Place::Index { base, .. } | Place::Deref(base) | Place::UnionAlias(base) => {
            outermost_field(base)
        }
        Place::Local(_) | Place::Global(_) => None,
    }
}

fn strip_deref_and_alias(mut place: &Place) -> &Place {
    loop {
        match place {
            Place::Deref(inner) | Place::UnionAlias(inner) => place = inner,
            _ => return place,
        }
    }
}

/// Identifies locals whose value flows into a comparison/not/branch condition,
/// indicating a branch-conditioned guard callee (`if (!guard()) return;`).
fn collect_branch_tested_locals(func: &MirFn) -> HashSet<LocalId> {
    let mut tested = HashSet::new();
    for bb in &func.blocks {
        if let MirTerm::Branch {
            cond: Operand::Copy(Place::Local(loc)),
            ..
        } = &bb.term
        {
            tested.insert(*loc);
        }
        // Propagate backwards across simple `cond = cmp(x, ...)` / `cond = !x` / `cond = x`.
        for inst in bb.insts.iter().rev() {
            if let MirInstKind::Assign { dest, rvalue } = &inst.kind
                && tested.contains(dest)
            {
                match rvalue {
                    Rvalue::Use(op) | Rvalue::Cast { operand: op, .. } => {
                        if let Operand::Copy(Place::Local(src)) = op {
                            tested.insert(*src);
                        }
                    }
                    Rvalue::UnaryOp {
                        op,
                        operand: Operand::Copy(Place::Local(src)),
                        ..
                    } if is_not_unary_op(op) => {
                        tested.insert(*src);
                    }
                    Rvalue::BinaryOp {
                        op, left, right, ..
                    } if is_cmp_op(op) => {
                        if let Operand::Copy(Place::Local(src)) = left {
                            tested.insert(*src);
                        }
                        if let Operand::Copy(Place::Local(src)) = right {
                            tested.insert(*src);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    tested
}
