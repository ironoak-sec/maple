//! Path-sensitive execution state (`ExecState`), bounded CFG worklist,
//! branch refinement, and place/instruction execution.

use std::collections::{HashMap, HashSet, VecDeque};

use maple_lower::catalog;
use maple_vm::smt::{CmpOp, LinearExpr, SmtAtom, SmtVar};

use crate::ir::{
    AllocKind, BlockId, Callee, LocalId, MirInst, MirInstKind, MirModule, MirTerm, MirType,
    Operand, Place, Rvalue,
};
use crate::state::{
    InitState, MemFault, MirState, MirVal, NumInterval, PtrVal, RegionId, RegionLife, StrDomain,
};

use super::helpers::{
    combine_ptr_idx, i64_type, lookup_numeric_limit_const, lookup_source_expr_flex,
    parse_wide_or_raw_c_string, tainted_val_from_mask, u64_type, unwrap_value_place,
};
use super::{
    BinOpSpec, FnAnalyzer, IndexAccessCtx, MAX_LOOP_UNROLL, MAX_LOOP_WIDEN, MAX_STATES_PER_BLOCK,
    MAX_TOTAL_STEPS, MirTraceStep, RULE_HARDCODED_SECRET, RULE_TLS_BYPASS,
};

/// Maximum alias-resolution hops followed through [`ExecState::addr_aliases`] in a single
/// place read or write (prevents cyclic pointer-to-pointer chains like `p = &(*p)->next`).
const MAX_ADDR_ALIAS_DEPTH: usize = 8;

/// Stack-allocated cycle-detection trail of visited `addr_aliases` [`RegionId`]s.
#[derive(Copy, Clone, Default)]
struct AliasTrail {
    regions: [RegionId; MAX_ADDR_ALIAS_DEPTH],
    len: usize,
}

impl AliasTrail {
    fn push(&mut self, rid: RegionId) -> bool {
        if self.len >= MAX_ADDR_ALIAS_DEPTH || self.regions[..self.len].contains(&rid) {
            return false;
        }
        self.regions[self.len] = rid;
        self.len += 1;
        true
    }

    fn pop(&mut self) {
        self.len = self.len.saturating_sub(1);
    }
}

/// Cross-file deallocation provenance recording both the callee `free` location and the caller callsite.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(super) struct FreeOrigin {
    pub(super) file_id: u32,
    pub(super) callee_span: (u32, u32),
    pub(super) call_span: (u32, u32),
}

pub(super) struct CallInst<'a> {
    pub(super) dest: Option<LocalId>,
    pub(super) callee: &'a Callee,
    pub(super) args: &'a [Operand],
    pub(super) arg_names: &'a [Option<String>],
    pub(super) is_new: bool,
    pub(super) span: (u32, u32),
}

/// Complete path-sensitive execution state combining [`MirState`] with exact
/// address-of aliasing, copy-alias refinement links, relational linear expressions,
/// negation links, and cross-file provenance metadata.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct ExecState {
    pub(super) mir: MirState,
    /// Maps pointer-cell `RegionId` created by `AddrOf(place)` to the exact target `Place`.
    pub(super) addr_aliases: HashMap<RegionId, Place>,
    /// Tracks value-copy links `Local(dst) == src_place` for propagating branch refinements.
    pub(super) copy_aliases: HashMap<LocalId, Place>,
    /// Exact affine linear expressions `sum(c_i * x_i) + k` for locals (used by SMT bounds checks).
    pub(super) linear_exprs: HashMap<LocalId, LinearExpr>,
    /// Tracks `dest = !inner` so branch refinement inverts bare boolean/untyped guards cleanly.
    pub(super) negated_operands: HashMap<LocalId, Operand>,
    /// Tracks `dest = abs(place)` (unwrapping casts/copies) for `PredOrigin::AbsCmp` refinement.
    pub(super) abs_of: HashMap<LocalId, Place>,
    /// Tracks `dest = (T)place` so `abs((long)data)` unwraps back to `Place::Local(data)`.
    pub(super) cast_sources: HashMap<LocalId, Place>,
    /// Qualified class names recorded at `Rvalue::Alloc` (e.g. `"java.util.Random"`).
    pub(super) region_raw_class: HashMap<RegionId, String>,
    /// Cross-file deallocation provenance for freed heap regions.
    pub(super) region_free_origin: HashMap<RegionId, FreeOrigin>,
    /// Cross-file allocation provenance `(callee_file_id, callee_alloc_span)`.
    pub(super) region_alloc_origin: HashMap<RegionId, (u32, (u32, u32))>,
    /// Tracks regions created inside the current function that have escaped via return/global/field/out-param.
    pub(super) escaped_regions: HashSet<RegionId>,
    /// Tracks exact per-loop-header back-edge unroll counts before Cousot-Cousot widening kicks in.
    pub(super) loop_iters: HashMap<BlockId, u8>,
}

impl ExecState {
    pub(super) fn from_mir(mir: MirState) -> Self {
        Self {
            mir,
            addr_aliases: HashMap::new(),
            copy_aliases: HashMap::new(),
            linear_exprs: HashMap::new(),
            negated_operands: HashMap::new(),
            abs_of: HashMap::new(),
            cast_sources: HashMap::new(),
            region_raw_class: HashMap::new(),
            region_free_origin: HashMap::new(),
            region_alloc_origin: HashMap::new(),
            escaped_regions: HashSet::new(),
            loop_iters: HashMap::new(),
        }
    }

    /// Sound lattice join of two execution states at a CFG merge point.
    pub(super) fn join(&self, other: &Self) -> Self {
        let mir = self.mir.join(&other.mir);

        let mut addr_aliases = self.addr_aliases.clone();
        for (&rid, place) in &other.addr_aliases {
            addr_aliases.entry(rid).or_insert_with(|| place.clone());
        }

        // Only copy aliases valid on BOTH incoming paths survive a merge.
        let copy_aliases = self
            .copy_aliases
            .iter()
            .filter(|(k, v)| other.copy_aliases.get(*k) == Some(*v))
            .map(|(&k, v)| (k, v.clone()))
            .collect();

        // Only identical linear expressions survive a merge.
        let linear_exprs = self
            .linear_exprs
            .iter()
            .filter(|(k, v)| other.linear_exprs.get(*k) == Some(*v))
            .map(|(&k, v)| (k, v.clone()))
            .collect();

        let negated_operands = self
            .negated_operands
            .iter()
            .filter(|(k, v)| other.negated_operands.get(*k) == Some(*v))
            .map(|(&k, v)| (k, v.clone()))
            .collect();

        let abs_of = self
            .abs_of
            .iter()
            .filter(|(k, v)| other.abs_of.get(*k) == Some(*v))
            .map(|(&k, v)| (k, v.clone()))
            .collect();

        let cast_sources = self
            .cast_sources
            .iter()
            .filter(|(k, v)| other.cast_sources.get(*k) == Some(*v))
            .map(|(&k, v)| (k, v.clone()))
            .collect();

        let mut region_raw_class = self.region_raw_class.clone();
        for (&rid, cls) in &other.region_raw_class {
            region_raw_class.entry(rid).or_insert_with(|| cls.clone());
        }

        let mut region_free_origin = self.region_free_origin.clone();
        for (&rid, &orig) in &other.region_free_origin {
            region_free_origin.entry(rid).or_insert(orig);
        }

        let mut region_alloc_origin = self.region_alloc_origin.clone();
        for (&rid, &orig) in &other.region_alloc_origin {
            region_alloc_origin.entry(rid).or_insert(orig);
        }

        let mut escaped_regions = self.escaped_regions.clone();
        escaped_regions.extend(other.escaped_regions.iter().copied());

        let mut loop_iters = self.loop_iters.clone();
        for (&bb, &cnt) in &other.loop_iters {
            loop_iters
                .entry(bb)
                .and_modify(|e| *e = (*e).max(cnt))
                .or_insert(cnt);
        }

        Self {
            mir,
            addr_aliases,
            copy_aliases,
            linear_exprs,
            negated_operands,
            abs_of,
            cast_sources,
            region_raw_class,
            region_free_origin,
            region_alloc_origin,
            escaped_regions,
            loop_iters,
        }
    }

    /// Cousot-Cousot widening applied on loop back-edges so induction variables converge
    /// in 2 iterations and are immediately tightened by the loop header condition.
    pub(super) fn widen_with(&self, incoming: &Self) -> Self {
        let mut joined = self.join(incoming);
        for (i, val) in joined.mir.locals.iter_mut().enumerate() {
            let (Some(old), Some(new_v)) = (self.mir.locals.get(i), incoming.mir.locals.get(i))
            else {
                continue;
            };
            if old.num.is_known && new_v.num.is_known {
                let (ty_min, ty_max) = val
                    .ty
                    .int_bounds()
                    .unwrap_or((i64::MIN as i128, i64::MAX as i128));
                if new_v.num.hi > old.num.hi {
                    val.num.hi = ty_max;
                }
                if new_v.num.lo < old.num.lo {
                    val.num.lo = ty_min;
                }
            }
        }
        joined
    }

    /// Clears stale copy-alias, linear-expr, abs, cast-source, and indirect `addr_aliases`
    /// entries whenever `target` is overwritten.
    pub(super) fn invalidate_on_write(&mut self, target: &Place) {
        if let Place::Local(id) = target {
            self.copy_aliases.remove(id);
            self.linear_exprs.remove(id);
            self.negated_operands.remove(id);
            self.abs_of.remove(id);
            self.cast_sources.remove(id);
            self.copy_aliases
                .retain(|_, src| src.root_local() != Some(*id));
            self.abs_of.retain(|_, src| src.root_local() != Some(*id));
            self.cast_sources
                .retain(|_, src| src.root_local() != Some(*id));
            self.addr_aliases
                .retain(|_, aliased| !aliased.addr_depends_on_local(*id));
        } else if let Place::Global(gid) = target {
            self.copy_aliases
                .retain(|_, src| src.root_global() != Some(*gid));
            self.abs_of.retain(|_, src| src.root_global() != Some(*gid));
            self.cast_sources
                .retain(|_, src| src.root_global() != Some(*gid));
            self.addr_aliases
                .retain(|_, aliased| !aliased.addr_depends_on_global(*gid));
        }
    }

    /// Purges stale SMT `path_atoms` and `active_guards` referencing `id` once `id` is
    /// overwritten (required for soundness in non-SSA loops with exact unrolling).
    pub(super) fn purge_local_constraints(&mut self, id: LocalId) {
        let var_name = format!("local_{}", id.0);
        let len_var = format!("__len__local_{}", id.0);
        self.mir
            .path_atoms
            .retain(|a| !atom_mentions_var(a, &var_name, &len_var));
        self.mir
            .active_guards
            .retain(|g| !pred_mentions_local(g, id));
    }

    /// Marks any region referenced by `val` as escaped from the current function.
    pub(super) fn mark_escaped(&mut self, val: &MirVal) {
        if let Some(ptr) = &val.ptr {
            self.escaped_regions.insert(ptr.region);
        }
    }

    /// Computes a linear expression for `op` if available.
    pub(super) fn operand_linear_expr(
        &self,
        op: &Operand,
        module: &MirModule,
    ) -> Option<LinearExpr> {
        match op {
            Operand::ConstInt(v, _) => Some(LinearExpr::from_const(*v)),
            Operand::ConstBool(b) => Some(LinearExpr::from_const(i128::from(*b))),
            Operand::Copy(Place::Local(id)) => {
                if let Some(expr) = self.linear_exprs.get(id) {
                    return Some(expr.clone());
                }
                let val = self.mir.locals.get(id.index())?;
                if let Some(c) = val.num.exact_val() {
                    return Some(LinearExpr::from_const(c));
                }
                let sym = val
                    .num
                    .sym
                    .clone()
                    .unwrap_or_else(|| format!("local_{}", id.0));
                Some(LinearExpr::from_var(SmtVar(sym)))
            }
            Operand::Copy(Place::Global(gid)) => {
                let gname = module
                    .globals
                    .get(gid.index())
                    .map(|g| g.name.as_str())
                    .unwrap_or("global");
                if let Some(val) = self.mir.globals.get(gname)
                    && let Some(c) = val.num.exact_val()
                {
                    return Some(LinearExpr::from_const(c));
                }
                Some(LinearExpr::from_var(SmtVar(format!("global_{gname}"))))
            }
            _ => None,
        }
    }
}

impl<'a> FnAnalyzer<'a> {
    /// Runs the bounded path-sensitive worklist over `self.func`'s explicit CFG.
    pub(super) fn run(&mut self) {
        let num_blocks = self.func.blocks.len();
        let mut seen_states: Vec<Vec<ExecState>> = vec![Vec::new(); num_blocks];
        let mut loop_visits: Vec<usize> = vec![0; num_blocks];
        let mut worklist: VecDeque<(BlockId, ExecState)> = VecDeque::new();

        let entry = self.build_entry_state();
        seen_states[0].push(entry.clone());
        worklist.push_back((BlockId(0), entry));

        let mut steps = 0usize;
        while let Some((bb_id, mut state)) = worklist.pop_front() {
            if steps >= MAX_TOTAL_STEPS {
                break;
            }
            steps += 1;

            let bb = &self.func.blocks[bb_id.index()];
            for inst in &bb.insts {
                self.exec_inst(inst, &mut state);
            }

            match &bb.term {
                MirTerm::Goto(target) => {
                    self.enqueue_edge(
                        bb_id,
                        *target,
                        state,
                        &mut seen_states,
                        &mut loop_visits,
                        &mut worklist,
                    );
                }
                MirTerm::Branch {
                    cond,
                    then_bb,
                    else_bb,
                    span,
                } => {
                    // Check loop-bound resource exhaustion BEFORE branching when at a loop header.
                    if self.is_loop_branch(bb_id, *then_bb, *else_bb) {
                        self.check_loop_resource_exhaustion(cond, *span, &state);
                    }

                    if let Some(then_state) = self.refine_branch(&state, cond, true) {
                        self.enqueue_edge(
                            bb_id,
                            *then_bb,
                            then_state,
                            &mut seen_states,
                            &mut loop_visits,
                            &mut worklist,
                        );
                    }
                    if let Some(else_state) = self.refine_branch(&state, cond, false) {
                        self.enqueue_edge(
                            bb_id,
                            *else_bb,
                            else_state,
                            &mut seen_states,
                            &mut loop_visits,
                            &mut worklist,
                        );
                    }
                }
                MirTerm::Return(ret_op, span) => {
                    if let Some(op) = ret_op {
                        let (ret_val, fault) = self.eval_operand(op, &state, *span);
                        if let Some(f) = fault {
                            self.emit_mem_fault(f, *span, &state);
                        }
                        state.mark_escaped(&ret_val);
                    }
                    self.check_memory_leaks(&state, *span);
                }
                MirTerm::Unreachable => {}
            }
        }
    }

    pub(super) fn is_loop_branch(
        &self,
        bb_id: BlockId,
        then_bb: BlockId,
        else_bb: BlockId,
    ) -> bool {
        let u = bb_id.index();
        if self.loop_headers.get(u).copied().unwrap_or(false) {
            return true;
        }
        let ru = self.rpo_rank.get(u).copied().unwrap_or(usize::MAX);
        let rt = self
            .rpo_rank
            .get(then_bb.index())
            .copied()
            .unwrap_or(usize::MAX);
        let re = self
            .rpo_rank
            .get(else_bb.index())
            .copied()
            .unwrap_or(usize::MAX);
        rt <= ru || re <= ru
    }

    pub(super) fn enqueue_edge(
        &self,
        from_bb: BlockId,
        target_bb: BlockId,
        mut incoming: ExecState,
        seen_states: &mut [Vec<ExecState>],
        loop_visits: &mut [usize],
        worklist: &mut VecDeque<(BlockId, ExecState)>,
    ) {
        let ti = target_bb.index();
        if ti >= seen_states.len() {
            return;
        }
        let is_back_edge = self.rpo_rank.get(ti).copied().unwrap_or(usize::MAX)
            <= self
                .rpo_rank
                .get(from_bb.index())
                .copied()
                .unwrap_or(usize::MAX);

        if is_back_edge {
            let iter = incoming
                .loop_iters
                .get(&target_bb)
                .copied()
                .unwrap_or(0)
                .saturating_add(1);
            if iter <= MAX_LOOP_UNROLL {
                // Exact small-loop unrolling: preserve exact intervals, LinearExpr, and PathCond.
                incoming.loop_iters.insert(target_bb, iter);
                let bucket = &mut seen_states[ti];
                if bucket.iter().any(|s| s == &incoming) {
                    return;
                }
                if bucket.len() < MAX_STATES_PER_BLOCK + usize::from(MAX_LOOP_UNROLL) {
                    bucket.push(incoming.clone());
                    worklist.push_back((target_bb, incoming));
                } else {
                    let last = bucket.last_mut().expect("non-empty bucket");
                    let merged = last.join(&incoming);
                    if merged != *last {
                        *last = merged.clone();
                        worklist.push_back((target_bb, merged));
                    }
                }
                return;
            }

            // Cap `loop_iters[target_bb]` during widening so fixed-point `widened == *prev` converges.
            incoming
                .loop_iters
                .insert(target_bb, MAX_LOOP_UNROLL.saturating_add(1));
            if loop_visits[ti] >= MAX_LOOP_WIDEN {
                return;
            }
            loop_visits[ti] += 1;

            if let Some(prev) = seen_states[ti].last_mut() {
                let widened = prev.widen_with(&incoming);
                if widened == *prev {
                    return;
                }
                *prev = widened.clone();
                worklist.push_back((target_bb, widened));
                return;
            }
        }

        let bucket = &mut seen_states[ti];
        if bucket.iter().any(|s| s == &incoming) {
            return;
        }

        if bucket.len() < MAX_STATES_PER_BLOCK {
            bucket.push(incoming.clone());
            worklist.push_back((target_bb, incoming));
        } else {
            // Join into the last slot to keep path explosion strictly bounded.
            let last = bucket.last_mut().expect("non-empty bucket");
            let merged = last.join(&incoming);
            if merged != *last {
                *last = merged.clone();
                worklist.push_back((target_bb, merged));
            }
        }
    }

    /// Refines `state` along branch edge `take_true`, unwrapping `UnaryOp::Not` links
    /// and propagating refinements across `copy_aliases`.
    pub(super) fn refine_branch(
        &self,
        state: &ExecState,
        cond: &Operand,
        take_true: bool,
    ) -> Option<ExecState> {
        // Unwrap chained `!x` negations so bare untyped/bool flags invert cleanly.
        let mut eff_cond = cond.clone();
        let mut eff_true = take_true;
        for _ in 0..8 {
            if let Operand::Copy(Place::Local(id)) = &eff_cond
                && let Some(inner) = state.negated_operands.get(id)
            {
                eff_cond = inner.clone();
                eff_true = !eff_true;
                continue;
            }
            break;
        }

        let refined_mir = state.mir.refine_edge(&eff_cond, eff_true, self.module)?;
        let mut next = state.clone();
        next.mir = refined_mir;

        // Propagate branch refinements across live value-copy aliases (`arg = data`).
        let mut updated_locals: Vec<(LocalId, MirVal)> = Vec::new();
        for (idx, new_val) in next.mir.locals.iter().enumerate() {
            if let Some(old_val) = state.mir.locals.get(idx)
                && old_val != new_val
            {
                updated_locals.push((LocalId(idx as u32), new_val.clone()));
            }
        }
        for (src_id, refined_val) in updated_locals {
            // Forward: `alias = src_id` -> update `alias`
            let forward_targets: Vec<LocalId> = next
                .copy_aliases
                .iter()
                .filter_map(|(&alias_id, src_place)| {
                    (*src_place == Place::Local(src_id)).then_some(alias_id)
                })
                .collect();
            for alias_id in forward_targets {
                if alias_id.index() < next.mir.locals.len() {
                    next.mir.locals[alias_id.index()] = refined_val.clone();
                }
            }
            // Reverse: `src_id = orig_place` -> update `orig_place`
            if let Some(orig_place) = next.copy_aliases.get(&src_id).cloned()
                && let Place::Local(orig_id) = orig_place
                && orig_id.index() < next.mir.locals.len()
            {
                next.mir.locals[orig_id.index()] = refined_val;
            }
        }

        Some(next)
    }

    // =========================================================================
    // 5. Place Read / Write & Instruction Execution
    // =========================================================================

    pub(super) fn eval_operand(
        &self,
        op: &Operand,
        state: &ExecState,
        span: (u32, u32),
    ) -> (MirVal, Option<MemFault>) {
        self.eval_operand_inner(op, state, span, &mut AliasTrail::default())
    }

    fn eval_operand_inner(
        &self,
        op: &Operand,
        state: &ExecState,
        span: (u32, u32),
        trail: &mut AliasTrail,
    ) -> (MirVal, Option<MemFault>) {
        match op {
            Operand::Copy(place) => self.read_place_exec_inner(place, state, span, trail),
            _ => state.mir.eval_operand(op, self.module),
        }
    }

    /// Reads a [`Place`] with full source-expr detection, cycle-safe `addr_aliases` resolution,
    /// and relational SMT index bounds checking.
    pub(super) fn read_place_exec(
        &self,
        place: &Place,
        state: &ExecState,
        span: (u32, u32),
    ) -> (MirVal, Option<MemFault>) {
        self.read_place_exec_inner(place, state, span, &mut AliasTrail::default())
    }

    fn read_place_exec_inner(
        &self,
        place: &Place,
        state: &ExecState,
        span: (u32, u32),
        trail: &mut AliasTrail,
    ) -> (MirVal, Option<MemFault>) {
        // Check standard language numeric limit constants (`Integer.MAX_VALUE`, `INT_MAX`, `i32::MAX`, etc.).
        if let Some(path) = self.place_expr_path(place) {
            if let Some(const_v) = lookup_numeric_limit_const(&path) {
                return (const_v, None);
            }
            // Check boundary source expression paths (`$_GET`, `req.query`, `Request.QueryString`, `sys.argv`, ...).
            if let Some(mask) = lookup_source_expr_flex(self.module.language, &path) {
                return (tainted_val_from_mask(mask, Some(path), Some(span)), None);
            }
        }

        match place {
            Place::Deref(inner) => {
                let (ptr_val, fault) = self.read_place_exec_inner(inner, state, span, trail);
                if fault.is_some() {
                    return (MirVal::unknown(ptr_val.ty.pointee_type()), fault);
                }
                if ptr_val.definitely_null || ptr_val.may_be_null {
                    return (
                        MirVal::unknown(ptr_val.ty.pointee_type()),
                        Some(MemFault::NullDeref {
                            span,
                            desc: "null pointer dereference".to_string(),
                        }),
                    );
                }
                if let Some(ptr) = &ptr_val.ptr
                    && ptr.offset_elems.exact_val() == Some(0)
                    && let Some(aliased) = state.addr_aliases.get(&ptr.region)
                    && trail.push(ptr.region)
                {
                    if let Some(reg) = state.mir.regions.get(ptr.region.index())
                        && reg.life == RegionLife::Freed
                    {
                        trail.pop();
                        return (
                            MirVal::unknown(ptr_val.ty.pointee_type()),
                            Some(MemFault::UseAfterFree {
                                span,
                                free_span: reg.free_span,
                                desc: format!("dereference of freed region #{}", reg.id.0),
                            }),
                        );
                    }
                    let res = self.read_place_exec_inner(aliased, state, span, trail);
                    trail.pop();
                    return res;
                }
                state.mir.read_place(place, self.module)
            }
            Place::Index { base, index } => {
                let (base_val, base_fault) = self.read_place_exec_inner(base, state, span, trail);
                if base_fault.is_some() {
                    return (MirVal::unknown(base_val.ty.pointee_type()), base_fault);
                }
                let (idx_val, idx_fault) = self.eval_operand_inner(index, state, span, trail);
                if idx_fault.is_some() {
                    return (MirVal::unknown(base_val.ty.pointee_type()), idx_fault);
                }
                if base_val.definitely_null || base_val.may_be_null {
                    return (
                        MirVal::unknown(base_val.ty.pointee_type()),
                        Some(MemFault::NullDeref {
                            span,
                            desc: "null array/pointer index read".to_string(),
                        }),
                    );
                }
                if let Some(ptr) = &base_val.ptr
                    && let Some(reg) = state.mir.regions.get(ptr.region.index())
                {
                    if let Some(ref key_str) = idx_val.str_dom.exact_lit {
                        if let Some(fv) = reg.read_field(key_str) {
                            return (fv.clone(), None);
                        }
                        if let Some(ref unk) = reg.any_elem {
                            return ((**unk).clone(), None);
                        }
                        return (MirVal::unknown(MirType::Unknown), None);
                    }
                    let bounds_fault = self.check_index_access(
                        IndexAccessCtx {
                            reg,
                            ptr,
                            index_op: index,
                            idx_val: &idx_val,
                            is_write: false,
                            span,
                        },
                        state,
                    );
                    let eff_idx = combine_ptr_idx(&ptr.offset_elems, &idx_val.num);
                    let elem = reg.read_elem(&eff_idx).unwrap_or_else(|| {
                        if base_val.str_dom.source_bits != 0 {
                            base_val.clone()
                        } else {
                            MirVal::unknown(base_val.ty.pointee_type())
                        }
                    });
                    return (elem, bounds_fault);
                }
                // Propagate taint through indexing on an opaque tainted container (`$_GET['id']`, `argv[1]`).
                if base_val.str_dom.source_bits != 0 {
                    return (base_val, None);
                }
                (MirVal::unknown(base_val.ty.pointee_type()), None)
            }
            Place::Field { base, field } => {
                let (base_val, base_fault) = self.read_place_exec_inner(base, state, span, trail);
                if base_fault.is_some() {
                    return (MirVal::unknown(MirType::Unknown), base_fault);
                }
                if base_val.definitely_null || base_val.may_be_null {
                    return (
                        MirVal::unknown(MirType::Unknown),
                        Some(MemFault::NullDeref {
                            span,
                            desc: format!("null dereference reading field `{field}`"),
                        }),
                    );
                }
                if let Some(ptr) = &base_val.ptr
                    && let Some(reg) = state.mir.regions.get(ptr.region.index())
                {
                    match reg.life {
                        RegionLife::Freed => {
                            return (
                                MirVal::unknown(MirType::Unknown),
                                Some(MemFault::UseAfterFree {
                                    span,
                                    free_span: reg.free_span,
                                    desc: format!("field `{field}` read on freed object"),
                                }),
                            );
                        }
                        RegionLife::MaybeNull => {
                            return (
                                MirVal::unknown(MirType::Unknown),
                                Some(MemFault::NullDeref {
                                    span,
                                    desc: format!("nullable object dereference on `{field}`"),
                                }),
                            );
                        }
                        RegionLife::Alive => {}
                    }
                    if let Some(fv) = reg.read_field(field) {
                        return (fv.clone(), None);
                    }
                    if matches!(field.as_str(), "length" | "Length" | "Count")
                        && let Some(len_val) = state.mir.region_length_val(ptr)
                    {
                        return (len_val, None);
                    }
                }
                if base_val.str_dom.source_bits != 0 {
                    return (base_val, None);
                }
                (MirVal::unknown(MirType::Unknown), None)
            }
            _ => {
                let (val, fault) = state.mir.read_place(place, self.module);
                // Filter out noisy UninitializedRead for non-C/C++, compiler temporaries, or non-scalars.
                let filtered_fault = match fault {
                    Some(MemFault::UninitializedRead { var_name, .. }) => {
                        self.filter_uninit_fault(place, var_name, span)
                    }
                    other => other,
                };
                (val, filtered_fault)
            }
        }
    }

    pub(super) fn filter_uninit_fault(
        &self,
        place: &Place,
        _var_name: String,
        span: (u32, u32),
    ) -> Option<MemFault> {
        if !matches!(self.module.language, "c" | "cpp") {
            return None;
        }
        if let Place::Local(id) = place
            && let Some(loc) = self.func.locals.get(id.index())
        {
            if loc.name.starts_with("_t")
                || loc.is_param
                || loc.is_union
                || loc.stack_array_len.is_some()
            {
                return None;
            }
            // Only emit `RULE_UNINIT_VAR` on scalar locals (`Int | Float | Bool | Ptr`)
            // — never on opaque C structs (`va_list`, `struct sockaddr_in`, `WSADATA`, etc.).
            if !matches!(
                loc.ty,
                MirType::Int { .. } | MirType::Float { .. } | MirType::Bool | MirType::Ptr { .. }
            ) {
                return None;
            }
            return Some(MemFault::UninitializedRead {
                span,
                var_name: loc.name.clone(),
            });
        }
        None
    }

    /// Checks liveness + exact interval/SMT bounds for indexing `reg` at `ptr.offset + index`.
    pub(super) fn check_index_access(
        &self,
        ctx: IndexAccessCtx<'_>,
        state: &ExecState,
    ) -> Option<MemFault> {
        let IndexAccessCtx {
            reg,
            ptr,
            index_op,
            idx_val,
            is_write,
            span,
        } = ctx;
        match reg.life {
            RegionLife::Freed => {
                return Some(MemFault::UseAfterFree {
                    span,
                    free_span: reg.free_span,
                    desc: format!("access to freed region #{}", reg.id.0),
                });
            }
            RegionLife::MaybeNull => {
                return Some(MemFault::NullDeref {
                    span,
                    desc: format!("dereference of nullable region #{}", reg.id.0),
                });
            }
            RegionLife::Alive => {}
        }

        let cap = reg.effective_cap_elems()?;
        if !cap.is_known || cap.hi <= 0 {
            return None;
        }

        let eff_idx = combine_ptr_idx(&ptr.offset_elems, &idx_val.num);
        if eff_idx.is_known && eff_idx.lo >= 0 && eff_idx.hi < cap.lo {
            return None;
        }

        // Try exact relational linear expression via SMT (`data[dataLen + recvResult]` or `arr[i]` with `i < arr.length`).
        let base_expr = ptr
            .offset_elems
            .exact_val()
            .map(LinearExpr::from_const)
            .or_else(|| {
                ptr.offset_elems
                    .sym
                    .as_ref()
                    .map(|s| LinearExpr::from_var(SmtVar(s.clone())))
            });
        let idx_expr = state.operand_linear_expr(index_op, self.module);
        if let (Some(be), Some(ie)) = (base_expr, idx_expr)
            && let Some(total) = be.add(&ie)
        {
            if let Some(exact_cap) = cap.exact_val() {
                return state
                    .mir
                    .check_index_bounds_smt(&total, exact_cap, is_write, span);
            }
            let cap_sym = cap
                .sym
                .clone()
                .unwrap_or_else(|| format!("__cap__r{}", reg.id.0));
            if let Some(diff) = total.sub(&LinearExpr::from_var(SmtVar(cap_sym))) {
                let underflow_atom = SmtAtom::LinearCmp {
                    lhs: total,
                    op: CmpOp::Lt,
                    rhs: 0,
                };
                let overflow_atom = SmtAtom::LinearCmp {
                    lhs: diff,
                    op: CmpOp::Ge,
                    rhs: 0,
                };
                if !state.mir.is_fault_feasible(&[underflow_atom])
                    && !state.mir.is_fault_feasible(&[overflow_atom])
                {
                    return None;
                }
            }
        }

        let out_of_bounds = (eff_idx.is_known && (eff_idx.lo < 0 || eff_idx.hi >= cap.hi))
            || (!eff_idx.is_known && eff_idx.external);
        if out_of_bounds {
            let desc = format!(
                "index [{}, {}] out of bounds for capacity [{}, {}]",
                eff_idx.lo, eff_idx.hi, cap.lo, cap.hi
            );
            return if is_write {
                Some(MemFault::BufferOverflow { span, desc })
            } else {
                Some(MemFault::OobRead { span, desc })
            };
        }
        None
    }

    /// Writes `val` to `place`, synchronizing `addr_aliases` cycle-safely, updating `str_len` on
    /// stack array string initialization, and checking bounds/UAF/null-deref.
    pub(super) fn write_place_exec(
        &self,
        place: &Place,
        val: MirVal,
        span: (u32, u32),
        state: &mut ExecState,
    ) -> Option<MemFault> {
        self.write_place_exec_inner(place, val, span, state, &mut AliasTrail::default())
    }

    fn write_place_exec_inner(
        &self,
        place: &Place,
        val: MirVal,
        span: (u32, u32),
        state: &mut ExecState,
        trail: &mut AliasTrail,
    ) -> Option<MemFault> {
        state.invalidate_on_write(place);

        // Escape tracking for globals, fields, and deref writes to param regions.
        match place {
            Place::Global(_) | Place::Field { .. } => state.mark_escaped(&val),
            Place::Deref(inner) => {
                if let Some(root) = inner.root_local()
                    && self
                        .func
                        .locals
                        .get(root.index())
                        .is_some_and(|l| l.is_param)
                {
                    state.mark_escaped(&val);
                }
            }
            _ => {}
        }

        match place {
            Place::Deref(inner) => {
                let (ptr_val, fault) = self.read_place_exec_inner(inner, state, span, trail);
                if fault.is_some() {
                    return fault;
                }
                if ptr_val.definitely_null || ptr_val.may_be_null {
                    return Some(MemFault::NullDeref {
                        span,
                        desc: "null pointer dereference write".to_string(),
                    });
                }
                if let Some(ptr) = &ptr_val.ptr {
                    // Sync C/C++ stack array string literal initialization (`char s[11] = "AAA"`).
                    if let Some(lit) = &val.str_dom.exact_lit
                        && let Some(reg) = state.mir.regions.get_mut(ptr.region.index())
                    {
                        reg.set_const_string(lit);
                    }
                    // Sync back through `AddrOf(aliased_place)` for C++ `T&` and C `*p = v`.
                    if ptr.offset_elems.exact_val() == Some(0)
                        && let Some(aliased) = state.addr_aliases.get(&ptr.region).cloned()
                        && trail.push(ptr.region)
                    {
                        let _ =
                            self.write_place_exec_inner(&aliased, val.clone(), span, state, trail);
                        trail.pop();
                    }
                }
                state.mir.write_place(place, val, span, self.module)
            }
            Place::Index { base, index } => {
                let (base_val, base_fault) = self.read_place_exec_inner(base, state, span, trail);
                if base_fault.is_some() {
                    return base_fault;
                }
                let (idx_val, idx_fault) = self.eval_operand_inner(index, state, span, trail);
                if idx_fault.is_some() {
                    return idx_fault;
                }
                if base_val.definitely_null || base_val.may_be_null {
                    return Some(MemFault::NullDeref {
                        span,
                        desc: "null array/pointer index write".to_string(),
                    });
                }
                if let Some(ptr) = &base_val.ptr
                    && ptr.region.index() < state.mir.regions.len()
                {
                    if let Some(ref key_str) = idx_val.str_dom.exact_lit {
                        state.mir.regions[ptr.region.index()].write_field(key_str.clone(), val);
                        return None;
                    }
                    let bounds_fault = self.check_index_access(
                        IndexAccessCtx {
                            reg: &state.mir.regions[ptr.region.index()],
                            ptr,
                            index_op: index,
                            idx_val: &idx_val,
                            is_write: true,
                            span,
                        },
                        state,
                    );
                    let eff_idx = combine_ptr_idx(&ptr.offset_elems, &idx_val.num);
                    state.mir.regions[ptr.region.index()].write_elem(&eff_idx, val);
                    return bounds_fault;
                }
                state.mir.write_place(place, val, span, self.module)
            }
            Place::Local(id) => {
                state.purge_local_constraints(*id);
                state.mir.write_place(place, val, span, self.module)
            }
            _ => state.mir.write_place(place, val, span, self.module),
        }
    }

    pub(super) fn exec_inst(&mut self, inst: &MirInst, state: &mut ExecState) {
        let span = inst.span;
        match &inst.kind {
            MirInstKind::Assign { dest, rvalue } => {
                self.exec_assign(*dest, rvalue, state, span);
            }
            MirInstKind::Store { place, value } => {
                self.exec_store(place, value, state, span);
            }
            MirInstKind::Call {
                dest,
                callee,
                args,
                arg_names,
                is_new,
            } => {
                self.exec_call(
                    CallInst {
                        dest: *dest,
                        callee,
                        args,
                        arg_names,
                        is_new: *is_new,
                        span,
                    },
                    state,
                );
            }
            MirInstKind::Nop => {}
        }
    }

    pub(super) fn exec_assign(
        &mut self,
        dest: LocalId,
        rvalue: &Rvalue,
        state: &mut ExecState,
        span: (u32, u32),
    ) {
        state.invalidate_on_write(&Place::Local(dest));

        let mut val = match rvalue {
            Rvalue::Use(op) => {
                let (v, fault) = self.eval_operand(op, state, span);
                if let Some(f) = fault {
                    self.emit_mem_fault(f, span, state);
                }
                if let Operand::Copy(src_place) = op {
                    if let Place::Local(src_id) = src_place {
                        if let Some(lexpr) = state.linear_exprs.get(src_id).cloned() {
                            state.linear_exprs.insert(dest, lexpr);
                        }
                        if let Some(neg) = state.negated_operands.get(src_id).cloned() {
                            state.negated_operands.insert(dest, neg);
                        }
                        if let Some(abs_p) = state.abs_of.get(src_id).cloned() {
                            state.abs_of.insert(dest, abs_p);
                        }
                        if let Some(cast_p) = state.cast_sources.get(src_id).cloned() {
                            state.cast_sources.insert(dest, cast_p);
                        }
                    }
                    state.copy_aliases.insert(dest, src_place.clone());
                } else if let Operand::ConstInt(c, _) = op {
                    state.linear_exprs.insert(dest, LinearExpr::from_const(*c));
                }
                v
            }

            Rvalue::BinaryOp {
                op,
                left,
                right,
                ty,
            } => self.eval_binary_op(
                dest,
                BinOpSpec {
                    op: *op,
                    left,
                    right,
                    ty,
                    span,
                },
                state,
            ),

            Rvalue::UnaryOp { op, operand, ty } => {
                self.eval_unary_op(dest, *op, operand, ty, state, span)
            }

            Rvalue::Cast {
                operand, dst_ty, ..
            } => {
                let (inner, fault) = self.eval_operand(operand, state, span);
                if let Some(f) = fault {
                    self.emit_mem_fault(f, span, state);
                }
                let (mut cast_val, num_fault) = inner.cast_to(dst_ty.clone());
                // ISO C/C++ typed pointer cast `(T *)malloc(n * sizeof(T))`: rescale `elem_bytes` & `cap_elems`
                // from raw byte allocation (`elem_bytes == 1`) to exact `T` element count!
                if let Some(ref ptr) = cast_val.ptr
                    && let Some(new_eb) = dst_ty.pointee_type().byte_width().filter(|&b| b > 1)
                    && let Some(reg) = state.mir.regions.get_mut(ptr.region.index())
                    && reg.elem_bytes == 1
                {
                    reg.elem_bytes = new_eb;
                    if let Some(ref cb) = reg.cap_bytes {
                        reg.cap_elems = Some(NumInterval::range(
                            cb.lo / i128::from(new_eb),
                            cb.hi / i128::from(new_eb),
                            u64_type(),
                            cb.external,
                        ));
                    }
                }
                if inner.str_dom.source_bits != 0 && dst_ty.is_int() {
                    cast_val.num.external = true;
                }
                if let Some(nf) = num_fault {
                    let is_ext_or_def = nf.is_definite()
                        || inner.num.external
                        || inner.flt.as_ref().is_some_and(|f| f.external)
                        || inner.str_dom.source_bits != 0;
                    self.emit_numeric_fault(nf, span, state, is_ext_or_def);
                }
                if let Some(le) = state.operand_linear_expr(operand, self.module)
                    && dst_ty.is_int()
                {
                    state.linear_exprs.insert(dest, le);
                }
                if let Some(orig_place) = unwrap_value_place(operand, state) {
                    state.cast_sources.insert(dest, orig_place);
                }
                cast_val
            }

            Rvalue::AddrOf(target_place) => self.eval_addr_of(target_place, state, span),

            // Strictly unevaluated `sizeof(T)` per ISO C/C++ §6.5.3.4 — ZERO deref, ZERO fault!
            Rvalue::SizeOf(ty) => {
                let width = i128::from(ty.byte_width().unwrap_or(8));
                state
                    .linear_exprs
                    .insert(dest, LinearExpr::from_const(width));
                MirVal::from_int(width, u64_type())
            }

            Rvalue::Alloc {
                kind,
                count,
                elem_bytes,
                class_name,
            } => self.eval_alloc(
                *kind,
                count,
                *elem_bytes,
                class_name.as_deref(),
                state,
                span,
            ),

            Rvalue::StringConcat(ops) => {
                let mut parts = Vec::with_capacity(ops.len());
                for op in ops {
                    let (v, fault) = self.eval_operand(op, state, span);
                    if let Some(f) = fault {
                        self.emit_mem_fault(f, span, state);
                    }
                    parts.push(state.mir.resolve_str_domain(&v));
                }
                let mut res = MirVal::unknown(MirType::Str);
                res.str_dom = StrDomain::concat(&parts);
                res
            }

            Rvalue::Format { fmt, args } => self.eval_format(fmt, args, state, span),

            Rvalue::ArrayLit(ops) => {
                let mut elem_vals = Vec::with_capacity(ops.len());
                for op in ops {
                    let (v, fault) = self.eval_operand(op, state, span);
                    if let Some(f) = fault {
                        self.emit_mem_fault(f, span, state);
                    }
                    elem_vals.push(v);
                }
                let cap = NumInterval::exact(elem_vals.len() as i128, u64_type());
                if let Some(rid) =
                    state
                        .mir
                        .alloc_region(AllocKind::Object, 1, Some(cap), None, None, span)
                {
                    for (i, ev) in elem_vals.into_iter().enumerate() {
                        let idx = NumInterval::exact(i as i128, i64_type());
                        state.mir.regions[rid.index()].write_elem(&idx, ev);
                    }
                    state.mir.regions[rid.index()].life = RegionLife::Alive;
                    state.mir.regions[rid.index()].init = InitState::Init;
                    let mut out = MirVal::from_ptr(PtrVal::new(rid), MirType::Aggregate);
                    out.may_be_null = false;
                    out.definitely_null = false;
                    out
                } else {
                    MirVal::unknown(MirType::Aggregate)
                }
            }

            Rvalue::MapLit(entries) => {
                let mut evaluated = Vec::with_capacity(entries.len());
                for (k_opt, v_op) in entries {
                    let kv = k_opt.as_ref().map(|k| self.eval_operand(k, state, span).0);
                    let (vv, fault) = self.eval_operand(v_op, state, span);
                    if let Some(f) = fault {
                        self.emit_mem_fault(f, span, state);
                    }
                    // Check TLS disable KV pairs (`verify: false`, `rejectUnauthorized: false`).
                    if let Some(ref k_val) = kv
                        && let Some(ref key_str) = k_val.str_dom.exact_lit
                    {
                        let bool_v = if matches!(vv.ty, MirType::Bool) {
                            vv.num.exact_val().map(|n| n != 0)
                        } else {
                            None
                        };
                        let int_v = vv.num.exact_val().and_then(|n| i64::try_from(n).ok());
                        if catalog::is_tls_disable_kv(key_str, bool_v, int_v)
                            && state.mir.is_fault_feasible(&[])
                        {
                            self.emit_finding(
                                RULE_TLS_BYPASS,
                                span,
                                format!("TLS verification disabled via `{key_str}`."),
                                format!("key `{key_str}` disables TLS certificate verification"),
                                true,
                                vec![MirTraceStep {
                                    file_id: self.module.file_id,
                                    span,
                                    label: format!("TLS verification disabled (`{key_str}`)"),
                                }],
                            );
                        }
                    }
                    evaluated.push((kv, vv));
                }
                if let Some(rid) =
                    state
                        .mir
                        .alloc_region(AllocKind::Object, 1, None, None, None, span)
                {
                    for (k_opt, vv) in evaluated {
                        if let Some(k_val) = k_opt {
                            if let Some(ks) = k_val.str_dom.exact_lit {
                                state.mir.regions[rid.index()].write_field(ks, vv);
                            } else {
                                state.mir.regions[rid.index()].write_elem(&k_val.num, vv);
                            }
                        } else {
                            let idx = NumInterval::unknown();
                            state.mir.regions[rid.index()].write_elem(&idx, vv);
                        }
                    }
                    state.mir.regions[rid.index()].life = RegionLife::Alive;
                    state.mir.regions[rid.index()].init = InitState::Init;
                    let mut out = MirVal::from_ptr(PtrVal::new(rid), MirType::Aggregate);
                    out.may_be_null = false;
                    out.definitely_null = false;
                    out
                } else {
                    MirVal::unknown(MirType::Aggregate)
                }
            }

            Rvalue::Closure { fn_name, .. } => MirVal::from_fn_ref(fn_name.clone()),

            Rvalue::RawExpr(text) => {
                if let Some(mask) = lookup_source_expr_flex(self.module.language, text) {
                    tainted_val_from_mask(mask, Some(text.clone()), Some(span))
                } else if let Some(lit) = parse_wide_or_raw_c_string(text) {
                    MirVal::from_string(lit)
                } else {
                    MirVal::unknown(MirType::Unknown)
                }
            }
        };

        // Static numeric type theorem: in statically-typed languages (Rust/Java/C#/Go/C/C++/Kotlin/Swift),
        // storing into a local declared with a runtime-enforced numeric/boolean type (`let id: u64 = ...`)
        // enforces numeric safety and clears string injection provenance while preserving external bounds.
        if !matches!(
            self.module.language,
            "python" | "typescript" | "javascript" | "php" | "php_only" | "ruby" | "bash"
        ) && val.ptr.is_none()
            && let Some(loc) = self.func.locals.get(dest.index())
            && !loc.name.starts_with("_t")
            && (loc.ty.is_numeric() || matches!(loc.ty, MirType::Bool))
        {
            if val.str_dom.source_bits != 0 {
                val.num.external = true;
            }
            val.ty = loc.ty.clone();
            if val.str_dom.exact_lit.is_none() {
                val.str_dom = StrDomain::numeric_clean();
            }
        }

        // Ensure scalar locals carry a stable SMT symbol name for relational constraints.
        if val.num.sym.is_none() {
            val.num.sym = Some(format!("local_{}", dest.0));
        }
        // Check hardcoded secret assignment on local declarations.
        if let Some(loc) = self.func.locals.get(dest.index())
            && !loc.name.starts_with("_t")
            && let Some(ref lit) = val.str_dom.exact_lit
            && catalog::is_hardcoded_secret_assignment(&loc.name, lit)
            && state.mir.is_fault_feasible(&[])
        {
            self.emit_finding(
                RULE_HARDCODED_SECRET,
                span,
                format!("Hardcoded credential assigned to `{}`.", loc.name),
                format!("secret literal assigned to `{}`", loc.name),
                true,
                vec![MirTraceStep {
                    file_id: self.module.file_id,
                    span,
                    label: format!("hardcoded secret assigned to `{}`", loc.name),
                }],
            );
        }

        state.purge_local_constraints(dest);
        state
            .addr_aliases
            .retain(|_, aliased| !aliased.addr_depends_on_local(dest));
        let _ = state
            .mir
            .write_place(&Place::Local(dest), val, span, self.module);
    }
}

fn atom_mentions_var(atom: &SmtAtom, var_name: &str, len_var: &str) -> bool {
    let matches_v = |v: &SmtVar| v.0 == var_name || v.0 == len_var;
    match atom {
        SmtAtom::LinearCmp { lhs, .. } => lhs.terms.keys().any(matches_v),
        SmtAtom::StrEq(v, _)
        | SmtAtom::StrNe(v, _)
        | SmtAtom::StrPrefix(v, _)
        | SmtAtom::StrSuffix(v, _)
        | SmtAtom::StrContains(v, _)
        | SmtAtom::StrLenCmp { var: v, .. }
        | SmtAtom::StrCharset { var: v, .. }
        | SmtAtom::IsNull { var: v, .. } => matches_v(v),
        SmtAtom::StrVarEq(a, b)
        | SmtAtom::StrVarNe(a, b)
        | SmtAtom::VarAlias { a, b }
        | SmtAtom::VarNotAlias { a, b } => matches_v(a) || matches_v(b),
        SmtAtom::BoolPred { key, .. } => key == var_name || key == len_var,
    }
}

fn pred_mentions_local(pred: &crate::state::PredOrigin, id: LocalId) -> bool {
    use crate::state::PredOrigin;
    match pred {
        PredOrigin::Cmp { lhs, rhs_place, .. } => {
            lhs.as_ref().is_some_and(|p| p.root_local() == Some(id))
                || rhs_place
                    .as_ref()
                    .is_some_and(|p| p.root_local() == Some(id))
        }
        PredOrigin::StrStartsWith {
            place,
            prefix_place,
            ..
        } => {
            place.root_local() == Some(id)
                || prefix_place
                    .as_ref()
                    .is_some_and(|p| p.root_local() == Some(id))
        }
        PredOrigin::NullCheck { place, .. }
        | PredOrigin::StrEq { place, .. }
        | PredOrigin::StrInAllowlist { place, .. }
        | PredOrigin::StrContains { place, .. }
        | PredOrigin::RegexMatch { place, .. }
        | PredOrigin::AbsCmp { place, .. } => place.root_local() == Some(id),
        PredOrigin::And(a, b) | PredOrigin::Or(a, b) => {
            pred_mentions_local(a, id) || pred_mentions_local(b, id)
        }
        PredOrigin::Not(inner) => pred_mentions_local(inner, id),
    }
}
