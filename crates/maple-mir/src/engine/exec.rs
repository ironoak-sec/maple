//! Bounded CFG worklist, branch refinement, and place/instruction execution.

use std::collections::VecDeque;

use maple_lower::catalog;
use maple_value::smt::{CmpOp, LinearExpr, SmtAtom, SmtVar};

use crate::ir::{
    AllocKind, BlockId, LocalId, MirInst, MirInstKind, MirTerm, MirType, Operand, Place, Rvalue,
};
use crate::state::{
    ChannelKind, InitState, MemFault, MirState, MirVal, NumInterval, PtrVal, RegionId, RegionLife,
    StrDomain,
};

pub(crate) use super::exec_state::ExecState;
pub(super) use super::exec_state::{CallInst, FreeOrigin};
use super::helpers::{
    combine_ptr_idx, i64_type, lookup_numeric_limit_const, lookup_source_expr_flex,
    parse_wide_or_raw_c_string_tagged, tainted_val_from_mask, u64_type, unwrap_value_place,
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

impl<'a> FnAnalyzer<'a> {
    /// Runs the bounded path-sensitive worklist over `self.func`'s explicit CFG,
    /// applying Rival & Mauborgne trace partitioning when unmodified predicates guard `>= 2` branches.
    pub(super) fn run(&mut self) {
        let plans = super::partition::detect_correlated_partitions(self.func);
        if plans.is_empty() {
            let entry = self.build_entry_state();
            self.run_worklist_from(entry);
        } else {
            for specs in &plans {
                let mut entry = self.build_entry_state();
                if super::partition::apply_partition_assumptions(&mut entry.mir, specs, self.module)
                {
                    self.run_worklist_from(entry);
                }
            }
        }
    }

    fn run_worklist_from(&mut self, entry: ExecState) {
        let num_blocks = self.func.blocks.len();
        let mut seen_states: Vec<Vec<ExecState>> = vec![Vec::new(); num_blocks];
        let mut loop_visits: Vec<usize> = vec![0; num_blocks];
        let mut worklist: VecDeque<(BlockId, ExecState)> = VecDeque::new();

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
            if !state.mir.is_fault_feasible(&[]) {
                continue;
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
                        self.check_route_return_output(&ret_val, *span, &state);
                    }
                    self.check_memory_leaks(&state, *span);
                    self.check_resource_leaks(&state, *span);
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
        preserve_channel_handles_after_refine(&state.mir, &mut next.mir);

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
            if refined_val.num.is_known && refined_val.num.lo > 0 {
                let sym = format!("local_{}", src_id.0);
                for r in &mut next.mir.regions {
                    r.advance_init_from_sym_bound(&sym, refined_val.num.lo);
                }
            }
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

    pub(crate) fn eval_operand(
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
                if let Some(f) = state.obligations.check_deref(
                    Some(inner.as_ref()),
                    &ptr_val,
                    state,
                    span,
                    "dereferenced without NULL check",
                ) {
                    return (
                        MirVal::unknown(ptr_val.ty.pointee_type()),
                        Some(MemFault::NullDeref { span, desc: f.3 }),
                    );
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
                        if base_val.channel == ChannelKind::OutputHttp {
                            return (
                                MirVal::unknown(MirType::Unknown)
                                    .with_channel(ChannelKind::OutputHttp),
                                None,
                            );
                        }
                        if let Some(ch_val) =
                            super::channels::propagate_input_channel_access(&base_val, span)
                        {
                            return (ch_val, None);
                        }
                        if base_val.str_dom.source_bits != 0 {
                            return (base_val, None);
                        }
                        return (MirVal::unknown(MirType::Unknown), None);
                    }
                    let mut bounds_fault = None;
                    for rid in ptr.all_regions() {
                        if let Some(r) = state.mir.regions.get(rid.index())
                            && let Some(f) = self.check_index_access(
                                IndexAccessCtx {
                                    reg: r,
                                    ptr,
                                    index_op: index,
                                    idx_val: &idx_val,
                                    is_write: false,
                                    span,
                                },
                                state,
                            )
                        {
                            bounds_fault = Some(f);
                            break;
                        }
                    }
                    let bounds_fault = bounds_fault.or_else(|| {
                        state
                            .obligations
                            .check_deref(
                                Some(base.as_ref()),
                                &base_val,
                                state,
                                span,
                                "indexed without NULL check",
                            )
                            .map(|f| MemFault::NullDeref { span, desc: f.3 })
                    });
                    let eff_idx = combine_ptr_idx(&ptr.offset_elems, &idx_val.num);
                    let bounds_fault = bounds_fault.or_else(|| reg.check_elem_init(&eff_idx, span));
                    let elem = reg.read_elem(&eff_idx).unwrap_or_else(|| {
                        if base_val.carries_str_or_conf() {
                            base_val.clone()
                        } else {
                            MirVal::unknown(base_val.ty.pointee_type())
                        }
                    });
                    return (elem, bounds_fault);
                }
                // Propagate monotonic InputHttp channel & taint through indexing (`$_GET['id']`, `cookies[:k]`).
                if base_val.channel == crate::state::ChannelKind::OutputHttp {
                    return (
                        MirVal::unknown(MirType::Unknown)
                            .with_channel(crate::state::ChannelKind::OutputHttp),
                        None,
                    );
                }
                if let Some(ch_val) =
                    super::channels::propagate_input_channel_access(&base_val, span)
                {
                    return (ch_val, None);
                }
                if base_val.carries_str_or_conf() {
                    return (base_val, None);
                }
                (MirVal::unknown(base_val.ty.pointee_type()), None)
            }
            Place::Field { base, field } => {
                let (base_val, base_fault) = self.read_place_exec_inner(base, state, span, trail);
                if base_fault.is_some() {
                    return (MirVal::unknown(MirType::Unknown), base_fault);
                }
                if let Some(f) = state.obligations.check_deref(
                    Some(base.as_ref()),
                    &base_val,
                    state,
                    span,
                    "indexed without NULL check",
                ) {
                    return (
                        MirVal::unknown(base_val.ty.pointee_type()),
                        Some(MemFault::NullDeref { span, desc: f.3 }),
                    );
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
                if base_val.channel == crate::state::ChannelKind::OutputHttp {
                    return (
                        MirVal::unknown(MirType::Unknown).with_channel(base_val.channel),
                        None,
                    );
                }
                if let Some(ch) = super::channels::propagate_input_channel_access(&base_val, span) {
                    return (ch, None);
                }
                if matches!(field.as_str(), "length" | "Length" | "Count") {
                    return (MirVal::linear_length_of(&base_val), None);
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

        let eff_idx = combine_ptr_idx(&ptr.offset_elems, &idx_val.num);
        let is_widened_top_int = eff_idx
            .ty
            .int_bounds()
            .is_some_and(|(tmin, tmax)| eff_idx.lo == tmin && eff_idx.hi == tmax);
        if eff_idx.is_known && eff_idx.lo < 0 && (!is_widened_top_int || eff_idx.external) {
            return Some(if is_write {
                MemFault::BufferOverflow {
                    span,
                    desc: format!(
                        "negative index [{}, {}] on region #{}",
                        eff_idx.lo, eff_idx.hi, reg.id.0
                    ),
                }
            } else {
                MemFault::OobRead {
                    span,
                    desc: format!(
                        "negative index [{}, {}] on region #{}",
                        eff_idx.lo, eff_idx.hi, reg.id.0
                    ),
                }
            });
        }

        let cap = reg.effective_cap_elems()?;
        if !cap.is_known {
            return None;
        }
        if cap.hi <= 0 {
            if reg.cap_bytes.is_some() && reg.elem_access_exceeds_bytes(&eff_idx) {
                return Some(if is_write {
                    MemFault::BufferOverflow {
                        span,
                        desc: format!(
                            "element access [{}, {}] exceeds byte capacity of region #{}",
                            eff_idx.lo, eff_idx.hi, reg.id.0
                        ),
                    }
                } else {
                    MemFault::OobRead {
                        span,
                        desc: format!(
                            "element read [{}, {}] exceeds byte capacity of region #{}",
                            eff_idx.lo, eff_idx.hi, reg.id.0
                        ),
                    }
                });
            }
            return None;
        }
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
                if let Some(f) = state.obligations.check_deref(
                    Some(inner.as_ref()),
                    &ptr_val,
                    state,
                    span,
                    "dereferenced without NULL check",
                ) {
                    return Some(MemFault::NullDeref { span, desc: f.3 });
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
                    let mut bounds_fault = None;
                    for rid in ptr.all_regions() {
                        if let Some(r) = state.mir.regions.get(rid.index())
                            && let Some(f) = self.check_index_access(
                                IndexAccessCtx {
                                    reg: r,
                                    ptr,
                                    index_op: index,
                                    idx_val: &idx_val,
                                    is_write: true,
                                    span,
                                },
                                state,
                            )
                        {
                            bounds_fault = Some(f);
                            break;
                        }
                    }
                    let bounds_fault = bounds_fault.or_else(|| {
                        state
                            .obligations
                            .check_deref(
                                Some(base.as_ref()),
                                &base_val,
                                state,
                                span,
                                "indexed without NULL check",
                            )
                            .map(|f| MemFault::NullDeref { span, desc: f.3 })
                    });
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
                        state.obligations.propagate_copy(dest, *src_id);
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
                if let Operand::Copy(Place::Local(src_id)) = operand {
                    state.obligations.propagate_copy(dest, *src_id);
                }
                if let Operand::Copy(src_place) = operand {
                    let keep_named = matches!(src_place, Place::Local(sid)
                        if self.func.locals.get(sid.index()).is_some_and(|l| !l.name.starts_with("_t")));
                    if keep_named {
                        state.cast_sources.insert(dest, src_place.clone());
                    } else if let Some(orig_place) = unwrap_value_place(operand, state) {
                        state.cast_sources.insert(dest, orig_place);
                    }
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
                let mut res = MirVal::unknown(MirType::Str);
                for op in ops {
                    let (v, fault) = self.eval_operand(op, state, span);
                    if let Some(f) = fault {
                        self.emit_mem_fault(f, span, state);
                    }
                    parts.push(state.mir.resolve_str_domain(&v));
                    res.propagate_conf_from(&[&res.clone(), &v]);
                }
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
                    let mut next_idx: i128 = 0;
                    for (k_opt, vv) in evaluated {
                        if let Some(k_val) = k_opt {
                            if let Some(ks) = k_val.str_dom.exact_lit {
                                state.mir.regions[rid.index()].write_field(ks, vv);
                            } else {
                                if let Some(c) = k_val.num.exact_val() {
                                    next_idx = next_idx.max(c + 1);
                                }
                                state.mir.regions[rid.index()].write_elem(&k_val.num, vv);
                            }
                        } else {
                            let idx = NumInterval::exact(next_idx, i64_type());
                            next_idx += 1;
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

            Rvalue::Closure { fn_name, captures } => {
                state.record_closure_env(fn_name, captures, self.func);
                MirVal::from_fn_ref(fn_name.clone())
            }

            Rvalue::RawExpr(text) => {
                if let Some(mask) = lookup_source_expr_flex(self.module.language, text) {
                    tainted_val_from_mask(mask, Some(text.clone()), Some(span))
                } else if let Some((lit, is_wide)) = parse_wide_or_raw_c_string_tagged(text) {
                    let mut v = MirVal::from_string(lit);
                    if is_wide {
                        v.typestate |= crate::state::val::TS_CHAR_WIDE;
                    }
                    v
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
            if matches!(loc.ty, MirType::Float { bits: 32 })
                && let Some(ref f) = val.flt
            {
                let (nf, nfault) = f.cast_to_float(&val.ty, loc.ty.clone());
                let is_ext = f.external || val.num.external || val.str_dom.source_bits != 0;
                if let Some(fault) = nfault {
                    self.emit_numeric_fault(fault, span, state, is_ext);
                }
                val.flt = Some(nf);
            }
            val.ty = loc.ty.clone();
            if val.ty.is_int() {
                val.num = val.num.clamp_to_type(val.ty.clone());
            }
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

/// Preserves monotonic `InputHttp` / `OutputHttp` channel provenance when branch refinement
/// (`MirState::refine_edge` -> `write_place`) materializes synthetic object regions for nested
/// field/index predicates such as `if (req.QueryString["id"] != null)`.
fn preserve_channel_handles_after_refine(old: &MirState, new: &mut MirState) {
    let old_reg_len = old.regions.len();
    let mut synth_roots: Vec<(RegionId, ChannelKind, StrDomain)> = Vec::new();

    for (idx, old_val) in old.locals.iter().enumerate() {
        if old_val.channel == ChannelKind::None {
            continue;
        }
        if let Some(new_val) = new.locals.get_mut(idx) {
            restore_channel_root(old_val, new_val, old_reg_len, &mut synth_roots);
        }
    }
    for (name, old_val) in &old.globals {
        if old_val.channel == ChannelKind::None {
            continue;
        }
        if let Some(new_val) = new.globals.get_mut(name) {
            restore_channel_root(old_val, new_val, old_reg_len, &mut synth_roots);
        }
    }

    let mut visited = 0usize;
    while let Some((rid, ch, src_dom)) = synth_roots.pop() {
        if visited >= 16 || rid.index() < old_reg_len || rid.index() >= new.regions.len() {
            continue;
        }
        visited += 1;
        let reg = &mut new.regions[rid.index()];
        for fv in reg
            .fields
            .values_mut()
            .chain(reg.elems.values_mut())
            .chain(reg.any_elem.as_deref_mut())
        {
            if let Some(sub_ptr) = &fv.ptr
                && sub_ptr.region.index() >= old_reg_len
            {
                fv.channel = ch;
                if ch == ChannelKind::InputHttp {
                    fv.num.external = true;
                    if fv.str_dom.source_bits == 0 {
                        fv.str_dom = src_dom.clone();
                    }
                }
                synth_roots.push((sub_ptr.region, ch, src_dom.clone()));
            } else if ch == ChannelKind::InputHttp
                && !fv.definitely_null
                && fv.str_dom.source_bits == 0
                && fv.str_dom.exact_lit.is_none()
                && fv.str_dom.allowlist.is_none()
            {
                let saved_cs = fv.str_dom.charset;
                let saved_excl = std::mem::take(&mut fv.str_dom.excluded_substrings);
                let saved_canon = fv.str_dom.canonicalized;
                fv.str_dom = src_dom.clone();
                fv.str_dom.intersect_charset(saved_cs);
                for ex in saved_excl {
                    fv.str_dom.exclude_substring(ex);
                }
                fv.str_dom.canonicalized |= saved_canon;
                fv.channel = ChannelKind::InputHttp;
                fv.num.external = true;
            } else if ch == ChannelKind::OutputHttp && fv.channel == ChannelKind::None {
                fv.channel = ChannelKind::OutputHttp;
            }
        }
    }
}

fn restore_channel_root(
    old_val: &MirVal,
    new_val: &mut MirVal,
    old_reg_len: usize,
    synth_roots: &mut Vec<(RegionId, ChannelKind, StrDomain)>,
) {
    if old_val.ptr.is_none()
        && let Some(ref ptr) = new_val.ptr
        && ptr.region.index() >= old_reg_len
    {
        if new_val.channel == ChannelKind::None {
            new_val.channel = old_val.channel;
        }
        if old_val.channel == ChannelKind::InputHttp {
            new_val.num.external |= old_val.num.external;
            if new_val.str_dom.source_bits == 0 && old_val.str_dom.source_bits != 0 {
                new_val.str_dom = old_val.str_dom.clone();
            }
        }
        synth_roots.push((ptr.region, old_val.channel, old_val.str_dom.clone()));
    }
}

#[cfg(test)]
mod tests {
    use super::super::{
        RULE_INT_OVERFLOW, RULE_RESOURCE_EXHAUSTION, RULE_UNCONTROLLED_ALLOC,
        analyze_workspace_mir, lower_file_to_mir,
    };

    fn rules(lang: &'static str, src: &str) -> Vec<u32> {
        let mut p = ironoak::Parser::new(ironoak::Language::by_name(lang).expect("lang"));
        let tree = p.parse(src).expect("parse");
        let m = lower_file_to_mir(0, lang, "sample", &tree, src);
        analyze_workspace_mir(&[m], &[None], 1)
            .findings
            .into_iter()
            .map(|f| f.rule_id)
            .collect()
    }

    #[test]
    fn csharp_loop_bound_const_alloc_random_and_f32_ulp_truncation() {
        let loop_bad = "class C{public void Bad(HttpRequest req,HttpResponse resp){int count=int.MinValue;if(req.QueryString[\"id\"]!=null){try{count=int.Parse(req.QueryString[\"id\"]);}catch(FormatException e){}}for(int i=0;i<count;i++){IO.WriteLine(\"Hi\");}}}";
        let loop_safe = "class C{public void Good(HttpRequest req,HttpResponse resp){int count=int.MinValue;if(req.QueryString[\"id\"]!=null){try{count=int.Parse(req.QueryString[\"id\"]);}catch(FormatException e){}}if(count>0&&count<=20){for(int i=0;i<count;i++){IO.WriteLine(\"Hi\");}}}}";
        let loop_const = "class C{public void Const(){int count=2;for(int i=0;i<count;i++){IO.WriteLine(\"Hi\");}}}";
        assert!(rules("csharp", loop_bad).contains(&RULE_RESOURCE_EXHAUSTION));
        assert!(!rules("csharp", loop_safe).contains(&RULE_RESOURCE_EXHAUSTION));
        assert!(!rules("csharp", loop_const).contains(&RULE_RESOURCE_EXHAUSTION));

        let cs_list_huge = "class C{void F(){var a=new ArrayList(int.MaxValue);}}";
        let cs_arr_huge = "class C{void F(){int[] a=new int[int.MaxValue];}}";
        let cs_arr_ok = "class C{void F(){byte[] a=new byte[65536];var b=new ArrayList(1024);}}";
        let java_arr_huge = "class C{void f(){int[] a=new int[Integer.MAX_VALUE];}}";
        let java_list_huge = "class C{void f(){ArrayList a=new ArrayList(Integer.MAX_VALUE);}}";
        let java_ok = "class C{void f(){int[] a=new int[1024];ArrayList b=new ArrayList(1024);}}";
        assert!(rules("csharp", cs_list_huge).contains(&RULE_UNCONTROLLED_ALLOC));
        assert!(rules("csharp", cs_arr_huge).contains(&RULE_UNCONTROLLED_ALLOC));
        assert!(!rules("csharp", cs_arr_ok).contains(&RULE_UNCONTROLLED_ALLOC));
        assert!(rules("java", java_arr_huge).contains(&RULE_UNCONTROLLED_ALLOC));
        assert!(rules("java", java_list_huge).contains(&RULE_UNCONTROLLED_ALLOC));
        assert!(!rules("java", java_ok).contains(&RULE_UNCONTROLLED_ALLOC));

        let rnd_ovf = "class C{void F(){byte d=(byte)(new Random()).Next();byte r=(byte)(d+1);}}";
        let rnd_safe = "class C{void F(){byte d=(byte)(new Random()).Next();if(d<byte.MaxValue){byte r=(byte)(d+1);}}}";
        let rng_bytes = "class C{void F(){byte[] b=new byte[4];new RNGCryptoServiceProvider().GetBytes(b);int d=BitConverter.ToInt32(b,0);int r=d+1;}}";
        let rnd_next_bytes = "class C{void F(){byte[] b=new byte[4];new Random().NextBytes(b);byte d=b[0];byte r=(byte)(d+1);}}";
        let rng_int32 =
            "class C{void F(){int d=RandomNumberGenerator.GetInt32(int.MaxValue);int r=d*2;}}";
        assert!(rules("csharp", rnd_ovf).contains(&RULE_INT_OVERFLOW));
        assert!(!rules("csharp", rnd_safe).contains(&RULE_INT_OVERFLOW));
        let rng_f = rules("csharp", rng_bytes);
        assert!(rng_f.contains(&RULE_INT_OVERFLOW) && !rng_f.contains(&18));
        assert!(rules("csharp", rnd_next_bytes).contains(&RULE_INT_OVERFLOW));
        let rng32_f = rules("csharp", rng_int32);
        assert!(rng32_f.contains(&RULE_INT_OVERFLOW) && !rng32_f.contains(&18));

        let flt_add = "class C{void F(){double data=float.MaxValue+5;IO.WriteLine((float)data);}}";
        let flt_dbl = "class C{void F(){double data=Double.MaxValue;IO.WriteLine((float)data);}}";
        let flt_neg = "class C{void F(){double data=-float.MaxValue-5;IO.WriteLine((float)data);}}";
        let flt_ok = "class C{void F(){double data=2.0;IO.WriteLine((float)data);}}";
        let flt_guarded = "class C{void F(){double data=double.Parse(Environment.GetEnvironmentVariable(\"V\"));if(Math.Abs(data)<=float.MaxValue){IO.WriteLine((float)data);}}}";
        assert!(rules("csharp", flt_add).contains(&RULE_INT_OVERFLOW));
        assert!(rules("csharp", flt_dbl).contains(&RULE_INT_OVERFLOW));
        assert!(rules("csharp", flt_neg).contains(&RULE_INT_OVERFLOW));
        assert!(!rules("csharp", flt_ok).contains(&RULE_INT_OVERFLOW));
        assert!(!rules("csharp", flt_guarded).contains(&RULE_INT_OVERFLOW));
    }
}
