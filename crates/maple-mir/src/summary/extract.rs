//! Per-function RPO bi-abductive MIR summary extractor.
//!
//! Propagates [`AbsEnv`] across basic blocks in reverse post-order, performing
//! constant-branch pruning (strictly on `is_const == true` globals), null/zero/bound
//! edge refinement, mutable global control-flag guard recording, numeric/float range
//! tracking, and pointer-base provenance tracking.

use std::collections::HashMap;

use ironoak_hir::{BinOp, UnaryOp};
use maple_abi::ALL_INJECTION_HAZ;
use maple_lower::charset;

use crate::ir::{
    AllocKind, BlockId, LocalId, MirFn, MirInst, MirInstKind, MirModule, MirTerm, MirType, Operand,
    Place, Rvalue,
};

use super::compose::{StringTransform, probe_behavioral_sanitizer, simple_type_name};
use super::env::AbsEnv;
use super::helpers::{
    eval_cast, eval_unary, lookup_numeric_limit_range, lookup_source_expr_flex, parse_field_key,
    tainted_from_mask,
};
use super::{
    FieldWrite, GlobalWrite, MAX_PER_BLOCK_CFG, MAX_SUMMARY_INSTS, MirFnSummary, NumRangeEffect,
    NumericFaultTemplate, OutParamWrite, ParamFaultTemplate, ParamFree, SinkTrigger, SymFnKey,
    ValueEffect, WorkspaceSummaries, fn_explicit_params, fn_this_local,
};

/// Maximum `env.addr_of` resolution hops in a single summary place read/write.
const MAX_SUMMARY_ADDR_DEPTH: usize = 8;

/// Stack-allocated cycle-detection trail of visited `env.addr_of` [`LocalId`]s.
#[derive(Copy, Clone, Default)]
pub(super) struct LocalTrail {
    locals: [LocalId; MAX_SUMMARY_ADDR_DEPTH],
    len: usize,
}

impl LocalTrail {
    pub(super) fn push(&mut self, id: LocalId) -> bool {
        if self.len >= MAX_SUMMARY_ADDR_DEPTH || self.locals[..self.len].contains(&id) {
            return false;
        }
        self.locals[self.len] = id;
        self.len += 1;
        true
    }

    pub(super) fn pop(&mut self) {
        self.len = self.len.saturating_sub(1);
    }
}

struct WritePayload {
    eff: ValueEffect,
    nr: Option<NumRangeEffect>,
    obj: Option<u32>,
}

/// Shared extraction context for a single `MirFn`.
pub(super) struct FnExtractor<'a> {
    pub(super) module: &'a MirModule,
    pub(super) func: &'a MirFn,
    pub(super) ws: Option<&'a WorkspaceSummaries>,
    pub(super) modules: &'a [MirModule],
    pub(super) this_local: Option<LocalId>,
    pub(super) local_to_param: HashMap<LocalId, usize>,
    pub(super) next_obj_id: u32,
    pub(super) inst_budget: usize,

    // Accumulated summary outputs
    pub(super) ret_acc: Option<ValueEffect>,
    pub(super) ret_num_range: Option<NumRangeEffect>,
    pub(super) ret_transforms: Vec<StringTransform>,
    pub(super) out_param_writes: Vec<OutParamWrite>,
    pub(super) out_param_num_ranges: Vec<(usize, NumRangeEffect)>,
    pub(super) this_field_writes: Vec<FieldWrite>,
    pub(super) this_field_num_writes: Vec<(String, NumRangeEffect)>,
    pub(super) global_writes: Vec<GlobalWrite>,
    pub(super) global_num_writes: Vec<(String, NumRangeEffect)>,
    pub(super) param_frees: Vec<ParamFree>,
    pub(super) sink_triggers: Vec<SinkTrigger>,
    pub(super) fault_templates: Vec<ParamFaultTemplate>,
    pub(super) numeric_fault_templates: Vec<NumericFaultTemplate>,
    pub(super) sink_guards: HashMap<(u32, u32), (String, bool)>,
    pub(super) direct_callees: Vec<(String, Option<String>)>,
}

pub(super) struct BinOpArgs<'a> {
    pub(super) op: BinOp,
    pub(super) left: &'a Operand,
    pub(super) right: &'a Operand,
    pub(super) ty: &'a MirType,
}

pub(super) fn extract_fn_summary(
    module: &MirModule,
    func: &MirFn,
    ws: Option<&WorkspaceSummaries>,
    modules: &[MirModule],
) -> MirFnSummary {
    let this_local = fn_this_local(func);
    let mut local_to_param = HashMap::new();
    for (p_idx, &loc_id) in fn_explicit_params(func).iter().enumerate() {
        local_to_param.insert(loc_id, p_idx);
    }

    let mut ext = FnExtractor {
        module,
        func,
        ws,
        modules,
        this_local,
        local_to_param,
        next_obj_id: 1, // 0 reserved for `this`
        inst_budget: MAX_SUMMARY_INSTS,
        ret_acc: None,
        ret_num_range: None,
        ret_transforms: Vec::new(),
        out_param_writes: Vec::new(),
        out_param_num_ranges: Vec::new(),
        this_field_writes: Vec::new(),
        this_field_num_writes: Vec::new(),
        global_writes: Vec::new(),
        global_num_writes: Vec::new(),
        param_frees: Vec::new(),
        sink_triggers: Vec::new(),
        fault_templates: Vec::new(),
        numeric_fault_templates: Vec::new(),
        sink_guards: HashMap::new(),
        direct_callees: Vec::new(),
    };

    ext.run();
    ext.into_summary()
}

impl<'a> FnExtractor<'a> {
    fn run(&mut self) {
        let rpo = self.func.rpo_order();
        if rpo.is_empty() {
            return;
        }

        let init_env = AbsEnv::new(self.func, self.module, self.ws);

        if self.func.blocks.len() <= MAX_PER_BLOCK_CFG {
            let preds = self.func.predecessors();
            let mut exit_envs: Vec<Option<AbsEnv>> = vec![None; self.func.blocks.len()];

            for &bb_id in &rpo {
                if self.inst_budget == 0 {
                    break;
                }
                let bi = bb_id.index();
                let mut env = if bi == 0 {
                    init_env.clone()
                } else {
                    let mut merged: Option<AbsEnv> = None;
                    for &pred in &preds[bi] {
                        if let Some(ref p_env) = exit_envs[pred.index()] {
                            let mut branch_env = p_env.clone();
                            if !self.refine_branch_edge(pred, bb_id, &mut branch_env) {
                                continue;
                            }
                            match &mut merged {
                                None => merged = Some(branch_env),
                                Some(acc) => acc.join_from(&branch_env),
                            }
                        }
                    }
                    let Some(m) = merged else {
                        continue;
                    };
                    m
                };

                self.transfer_block(bb_id, &mut env);
                exit_envs[bi] = Some(env);
            }
        } else {
            let mut env = init_env;
            for &bb_id in &rpo {
                if self.inst_budget == 0 {
                    break;
                }
                self.transfer_block(bb_id, &mut env);
            }
        }
    }

    /// Applies constant-branch pruning (strictly on constants / `is_const == true` globals),
    /// non-const global control-flag guard recording, and null/zero/bound edge refinement.
    /// Returns `false` when the branch edge is provably infeasible under constant folding.
    fn refine_branch_edge(&self, pred_bb: BlockId, target_bb: BlockId, env: &mut AbsEnv) -> bool {
        let bb = &self.func.blocks[pred_bb.index()];
        let MirTerm::Branch {
            cond,
            then_bb,
            else_bb,
            ..
        } = &bb.term
        else {
            return true;
        };
        let is_then = target_bb == *then_bb;
        let is_else = target_bb == *else_bb;
        if !is_then && !is_else {
            return true;
        }

        // Prune dead edges ONLY when the branch condition folds to a compile-time constant
        // (non-const globals remain `GlobalRead`, never folded to their initial `0`/`false`).
        let cond_eff = self.eval_operand_readonly(cond, env);
        let const_truth = match cond_eff {
            ValueEffect::ConstBool(b) => Some(b),
            ValueEffect::ConstInt(n, _) => Some(n != 0),
            _ => None,
        };
        if let Some(b) = const_truth
            && ((is_then && !b) || (is_else && b))
        {
            return false;
        }

        // Record non-const global / class-field control-flag guard (`if (flag)` / `if (!flag)`).
        if let Some((flag_name, polarity)) = self.extract_cond_flag(cond, &cond_eff, env) {
            let expected = if is_then { polarity } else { !polarity };
            env.active_global_guard = Some((flag_name, expected));
        }

        if is_then {
            match &cond_eff {
                ValueEffect::GlobalRead(g) => {
                    env.zero_checked_globals.insert(g.clone());
                }
                ValueEffect::ThisFieldRead(f) => {
                    env.zero_checked_fields.insert(f.clone());
                }
                _ => {}
            }
        }

        if let Operand::Copy(Place::Local(loc)) = cond {
            if let Some(&p_idx) = self.local_to_param.get(loc)
                && is_then
            {
                env.null_checked_params.insert(p_idx);
                return true;
            }
            if let Some(MirInst {
                kind:
                    MirInstKind::Assign {
                        rvalue:
                            Rvalue::BinaryOp {
                                op, left, right, ..
                            },
                        ..
                    },
                ..
            }) = bb
                .insts
                .iter()
                .rev()
                .find(|i| matches!(i.kind, MirInstKind::Assign { dest, .. } if dest == *loc))
            {
                self.refine_comparison_guard(*op, left, right, is_then, env);
            }
        }
        true
    }

    /// Extracts `(flag_name, polarity)` when `cond` tests a non-const global or class field.
    pub(super) fn extract_cond_flag(
        &self,
        cond: &Operand,
        cond_eff: &ValueEffect,
        env: &AbsEnv,
    ) -> Option<(String, bool)> {
        if let Operand::Copy(Place::Local(loc)) = cond
            && let Some((name, pol)) = env.cond_flags.get(loc)
        {
            return Some((name.clone(), *pol));
        }
        match cond_eff {
            ValueEffect::GlobalRead(g) => Some((g.clone(), true)),
            ValueEffect::ThisFieldRead(f) => Some((f.clone(), true)),
            _ => None,
        }
    }

    fn refine_comparison_guard(
        &self,
        op: BinOp,
        left: &Operand,
        right: &Operand,
        is_then: bool,
        env: &mut AbsEnv,
    ) {
        let effective_op = if is_then {
            op
        } else {
            match op {
                BinOp::Eq => BinOp::Ne,
                BinOp::Ne => BinOp::Eq,
                BinOp::Lt => BinOp::Ge,
                BinOp::Le => BinOp::Gt,
                BinOp::Gt => BinOp::Le,
                BinOp::Ge => BinOp::Lt,
                other => other,
            }
        };

        let lv = self.eval_operand_readonly(left, env);
        let rv = self.eval_operand_readonly(right, env);

        let is_zero_or_null = |op_ref: &Operand, eff: &ValueEffect| {
            matches!(
                op_ref,
                Operand::ConstNull | Operand::ConstInt(0, _) | Operand::ConstBool(false)
            ) || matches!(op_ref, Operand::ConstFloat(v, _) if *v == 0.0)
                || matches!(
                    eff,
                    ValueEffect::Null | ValueEffect::ConstInt(0, _) | ValueEffect::ConstBool(false)
                )
        };

        let left_zero = is_zero_or_null(left, &lv);
        let right_zero = is_zero_or_null(right, &rv);

        if matches!(effective_op, BinOp::Ne | BinOp::Gt | BinOp::Lt) {
            if right_zero {
                self.mark_non_zero_guard(&lv, env);
            } else if left_zero {
                self.mark_non_zero_guard(&rv, env);
            }
        }

        match effective_op {
            BinOp::Lt | BinOp::Le => {
                if !matches!(rv, ValueEffect::Unknown) {
                    self.mark_upper_guard(&lv, env);
                }
                if !matches!(lv, ValueEffect::Unknown) {
                    self.mark_lower_guard(&rv, env);
                }
            }
            BinOp::Gt | BinOp::Ge => {
                if !matches!(rv, ValueEffect::Unknown) {
                    self.mark_lower_guard(&lv, env);
                }
                if !matches!(lv, ValueEffect::Unknown) {
                    self.mark_upper_guard(&rv, env);
                }
            }
            _ => {}
        }
    }

    fn mark_non_zero_guard(&self, eff: &ValueEffect, env: &mut AbsEnv) {
        match eff {
            ValueEffect::Param(p)
            | ValueEffect::ParamTransformed { param_idx: p, .. }
            | ValueEffect::DerefParam(p) => {
                env.null_checked_params.insert(*p);
            }
            ValueEffect::GlobalRead(g) => {
                env.zero_checked_globals.insert(g.clone());
            }
            ValueEffect::ThisFieldRead(f) => {
                env.zero_checked_fields.insert(f.clone());
            }
            _ => {}
        }
    }

    fn mark_upper_guard(&self, eff: &ValueEffect, env: &mut AbsEnv) {
        match eff {
            ValueEffect::Param(p)
            | ValueEffect::ParamTransformed { param_idx: p, .. }
            | ValueEffect::DerefParam(p) => {
                env.upper_guarded_params.insert(*p);
            }
            ValueEffect::GlobalRead(g) => {
                env.upper_guarded_globals.insert(g.clone());
            }
            ValueEffect::ThisFieldRead(f) => {
                env.upper_guarded_fields.insert(f.clone());
            }
            _ => {}
        }
    }

    fn mark_lower_guard(&self, eff: &ValueEffect, env: &mut AbsEnv) {
        match eff {
            ValueEffect::Param(p)
            | ValueEffect::ParamTransformed { param_idx: p, .. }
            | ValueEffect::DerefParam(p) => {
                env.lower_guarded_params.insert(*p);
            }
            ValueEffect::GlobalRead(g) => {
                env.lower_guarded_globals.insert(g.clone());
            }
            ValueEffect::ThisFieldRead(f) => {
                env.lower_guarded_fields.insert(f.clone());
            }
            _ => {}
        }
    }

    fn transfer_block(&mut self, bb_id: BlockId, env: &mut AbsEnv) {
        let bb = &self.func.blocks[bb_id.index()];
        for inst in &bb.insts {
            if self.inst_budget == 0 {
                return;
            }
            self.inst_budget -= 1;
            self.transfer_inst(inst, env);
        }
        if let MirTerm::Return(Some(ref op), span) = bb.term {
            let eff = self.eval_operand(op, env, span);
            if let Some(nr) = self.eval_operand_num_range(op, env) {
                self.ret_num_range = Some(match self.ret_num_range.take() {
                    None => nr,
                    Some(prev) => prev.join(&nr),
                });
            }
            if let Operand::Copy(Place::Local(loc)) = op
                && let Some(xforms) = env.local_transforms.get(loc)
                && !xforms.is_empty()
                && self.ret_transforms.is_empty()
            {
                self.ret_transforms = xforms.clone();
            }
            self.ret_acc = Some(match self.ret_acc.take() {
                None => eff,
                Some(prev) => prev.join(&eff),
            });
        }
    }

    fn transfer_inst(&mut self, inst: &MirInst, env: &mut AbsEnv) {
        let span = inst.span;
        match &inst.kind {
            MirInstKind::Assign { dest, rvalue } => {
                self.transfer_assign(*dest, rvalue, env, span);
            }
            MirInstKind::Store { place, value } => {
                self.transfer_store(place, value, env, span);
            }
            MirInstKind::Call {
                dest,
                callee,
                args,
                is_new,
                ..
            } => {
                self.transfer_call(*dest, callee, args, *is_new, env, span);
            }
            MirInstKind::Nop => {}
        }
    }

    fn transfer_assign(
        &mut self,
        dest: LocalId,
        rvalue: &Rvalue,
        env: &mut AbsEnv,
        span: (u32, u32),
    ) {
        env.param_scales.remove(&dest);
        env.addr_of.remove(&dest);
        env.addr_of.retain(|_, p| !p.addr_depends_on_local(dest));
        env.ptr_base.remove(&dest);
        env.fn_refs.remove(&dest);
        env.local_objs.remove(&dest);
        env.local_transforms.remove(&dest);
        env.local_num_ranges.remove(&dest);
        env.cond_flags.remove(&dest);

        let eff = match rvalue {
            Rvalue::Use(op) => {
                self.propagate_operand_meta(dest, op, env);
                if let Some(nr) = self.eval_operand_num_range(op, env) {
                    env.local_num_ranges.insert(dest, nr);
                }
                let val = self.eval_operand(op, env, span);
                self.record_cond_flag_for_val(dest, op, &val, env);
                val
            }
            Rvalue::BinaryOp {
                op,
                left,
                right,
                ty,
            } => self.eval_binop(
                dest,
                BinOpArgs {
                    op: *op,
                    left,
                    right,
                    ty,
                },
                env,
                span,
            ),
            Rvalue::UnaryOp { op, operand, ty } => {
                let inner = self.eval_operand(operand, env, span);
                if *op == UnaryOp::Not {
                    let inner_flag = self.extract_cond_flag(operand, &inner, env);
                    if let Some((fname, pol)) = inner_flag {
                        env.cond_flags.insert(dest, (fname, !pol));
                    }
                }
                if let Some(mut nr) = self.eval_operand_num_range(operand, env) {
                    if *op == UnaryOp::Neg {
                        let new_lo = nr.hi.saturating_neg();
                        let new_hi = nr.lo.saturating_neg();
                        nr.lo = new_lo;
                        nr.hi = new_hi;
                    }
                    env.local_num_ranges.insert(dest, nr);
                }
                eval_unary(*op, inner, ty)
            }
            Rvalue::Cast {
                operand,
                src_ty,
                dst_ty,
            } => {
                let inner = self.eval_operand(operand, env, span);
                self.propagate_operand_meta(dest, operand, env);
                if let Operand::Copy(Place::Local(src)) = operand
                    && !env.ptr_base.contains_key(&dest)
                    && self.is_pointer_or_buffer_local(*src, env)
                {
                    env.ptr_base.insert(dest, Place::Local(*src));
                }
                self.check_narrowing_cast_fault(operand, &inner, src_ty, dst_ty, env, span);
                if let Some(mut nr) = self.eval_operand_num_range(operand, env) {
                    if dst_ty.is_numeric() {
                        nr.ty = dst_ty.clone();
                    }
                    env.local_num_ranges.insert(dest, nr);
                }
                eval_cast(inner, dst_ty)
            }
            Rvalue::AddrOf(place) => {
                if !place.addr_depends_on_local(dest) {
                    env.addr_of.insert(dest, place.clone());
                }
                if self.module.language == "rust" {
                    self.eval_place_readonly(place, env)
                } else {
                    ValueEffect::Unknown
                }
            }
            Rvalue::SizeOf(ty) => {
                if let Some(bytes) = ty.byte_width() {
                    ValueEffect::ConstInt(
                        i128::from(bytes),
                        MirType::Int {
                            bits: 64,
                            signed: false,
                        },
                    )
                } else {
                    ValueEffect::Unknown
                }
            }
            Rvalue::Alloc {
                kind,
                count,
                elem_bytes,
                class_name,
            } => {
                let count_eff = self.eval_operand(count, env, span);
                self.check_alloc_size_fault(&count_eff, env, span);
                let (cap_elems, cap_param) = match count_eff {
                    ValueEffect::ConstInt(n, _) if n >= 0 => (Some(n), None),
                    ValueEffect::Param(p) => (None, Some((p, 1))),
                    _ => {
                        let scaled = match count {
                            Operand::Copy(Place::Local(loc)) => env.param_scales.get(loc).copied(),
                            _ => None,
                        };
                        (None, scaled)
                    }
                };
                if *kind == AllocKind::Object {
                    let oid = self.alloc_obj_id();
                    env.local_objs.insert(dest, oid);
                    if let Some(cls) = class_name {
                        let simple = simple_type_name(cls).to_string();
                        env.obj_class.insert(oid, simple.clone());
                        if let Some(ws) = self.ws {
                            for ((c, f), val) in &ws.class_field_inits {
                                if c == &simple {
                                    let (fname, fidx) = parse_field_key(f);
                                    env.obj_fields
                                        .insert((oid, fname.to_string(), fidx), val.clone());
                                }
                            }
                        }
                    }
                }
                ValueEffect::Alloc {
                    kind: *kind,
                    elem_bytes: *elem_bytes,
                    cap_elems,
                    cap_param,
                    class_name: class_name.clone(),
                }
            }
            Rvalue::StringConcat(parts) => self.eval_string_concat(parts, env, span),
            Rvalue::Format { fmt, args } => {
                let mut all = Vec::with_capacity(args.len() + 1);
                all.push(fmt.clone());
                all.extend(args.iter().cloned());
                self.eval_string_concat(&all, env, span)
            }
            Rvalue::ArrayLit(elems) => {
                let oid = self.alloc_obj_id();
                env.local_objs.insert(dest, oid);
                let mut joined = ValueEffect::Unknown;
                for (i, el) in elems.iter().enumerate() {
                    let e_eff = self.eval_operand(el, env, span);
                    env.obj_fields
                        .insert((oid, "*".to_string(), Some(i as i64)), e_eff.clone());
                    joined = joined.join(&e_eff);
                }
                joined
            }
            Rvalue::MapLit(entries) => {
                let oid = self.alloc_obj_id();
                env.local_objs.insert(dest, oid);
                let mut joined = ValueEffect::Unknown;
                for (k_opt, v) in entries {
                    let v_eff = self.eval_operand(v, env, span);
                    if let Some(k) = k_opt {
                        match self.eval_operand(k, env, span) {
                            ValueEffect::ConstStr(ks) => {
                                env.obj_fields.insert((oid, ks, None), v_eff.clone());
                            }
                            ValueEffect::ConstInt(ki, _) => {
                                env.obj_fields
                                    .insert((oid, "*".to_string(), Some(ki as i64)), v_eff.clone());
                            }
                            _ => {}
                        }
                    }
                    joined = joined.join(&v_eff);
                }
                joined
            }
            Rvalue::Closure { fn_name, .. } => {
                env.fn_refs.insert(dest, fn_name.clone());
                ValueEffect::Unknown
            }
            Rvalue::RawExpr(text) => {
                if let Some((eff_opt, nr)) = lookup_numeric_limit_range(text.trim()) {
                    env.local_num_ranges.insert(dest, nr);
                    eff_opt.unwrap_or(ValueEffect::Unknown)
                } else if let Some(mask) = lookup_source_expr_flex(self.module.language, text) {
                    tainted_from_mask(mask)
                } else {
                    ValueEffect::Unknown
                }
            }
        };

        if dest.index() < env.locals.len() {
            env.locals[dest.index()] = eff;
        }
    }

    fn record_cond_flag_for_val(
        &self,
        dest: LocalId,
        op: &Operand,
        val: &ValueEffect,
        env: &mut AbsEnv,
    ) {
        if let Operand::Copy(Place::Local(src)) = op
            && let Some(fl) = env.cond_flags.get(src).cloned()
        {
            env.cond_flags.insert(dest, fl);
            return;
        }
        match val {
            ValueEffect::GlobalRead(g) => {
                env.cond_flags.insert(dest, (g.clone(), true));
            }
            ValueEffect::ThisFieldRead(f) => {
                env.cond_flags.insert(dest, (f.clone(), true));
            }
            _ => {}
        }
    }

    fn transfer_store(
        &mut self,
        place: &Place,
        value: &Operand,
        env: &mut AbsEnv,
        span: (u32, u32),
    ) {
        let val_eff = self.eval_operand(value, env, span);
        let val_nr = self.eval_operand_num_range(value, env);

        self.check_store_sinks(place, &val_eff, env, span);
        let val_obj = self.operand_obj_id(value, env);

        if let Place::Local(dest) = place {
            env.param_scales.remove(dest);
            env.addr_of.remove(dest);
            env.addr_of.retain(|_, p| !p.addr_depends_on_local(*dest));
            env.ptr_base.remove(dest);
            env.fn_refs.remove(dest);
            env.local_transforms.remove(dest);
            env.local_num_ranges.remove(dest);
            env.cond_flags.remove(dest);
            self.propagate_operand_meta(*dest, value, env);
            self.record_cond_flag_for_val(*dest, value, &val_eff, env);
        } else if let Place::Global(gid) = place {
            let gname = self.module.globals[gid.index()].name.clone();
            match value {
                Operand::FnRef(target) => {
                    env.global_fn_refs.insert(gname, target.clone());
                }
                Operand::Copy(Place::Local(src)) => {
                    if let Some(target) = env.fn_refs.get(src).cloned() {
                        env.global_fn_refs.insert(gname, target);
                    } else {
                        env.global_fn_refs.remove(&gname);
                    }
                }
                _ => {
                    env.global_fn_refs.remove(&gname);
                }
            }
        }

        self.write_place_with_num(place, val_eff, val_nr, val_obj, env, span);
    }

    pub(super) fn write_place(
        &mut self,
        place: &Place,
        val_eff: ValueEffect,
        val_obj: Option<u32>,
        env: &mut AbsEnv,
        span: (u32, u32),
    ) {
        self.write_place_with_num(place, val_eff, None, val_obj, env, span);
    }

    fn write_place_with_num(
        &mut self,
        place: &Place,
        val_eff: ValueEffect,
        val_nr: Option<NumRangeEffect>,
        val_obj: Option<u32>,
        env: &mut AbsEnv,
        span: (u32, u32),
    ) {
        self.write_place_with_num_inner(
            place,
            WritePayload {
                eff: val_eff,
                nr: val_nr,
                obj: val_obj,
            },
            env,
            span,
            &mut LocalTrail::default(),
        );
    }

    fn write_place_with_num_inner(
        &mut self,
        place: &Place,
        payload: WritePayload,
        env: &mut AbsEnv,
        span: (u32, u32),
        trail: &mut LocalTrail,
    ) {
        let WritePayload {
            eff: val_eff,
            nr: val_nr,
            obj: val_obj,
        } = payload;
        match place {
            Place::UnionAlias(inner) => {
                self.write_place_with_num_inner(
                    inner,
                    WritePayload {
                        eff: val_eff,
                        nr: val_nr,
                        obj: val_obj,
                    },
                    env,
                    span,
                    trail,
                );
            }
            Place::Local(loc) => {
                if loc.index() < env.locals.len() {
                    env.locals[loc.index()] = val_eff;
                }
                if let Some(nr) = val_nr {
                    env.local_num_ranges.insert(*loc, nr);
                } else {
                    env.local_num_ranges.remove(loc);
                }
                if let Some(oid) = val_obj {
                    env.local_objs.insert(*loc, oid);
                } else {
                    env.local_objs.remove(loc);
                }
            }
            Place::Global(gid) => {
                let gname = self.module.globals[gid.index()].name.clone();
                env.local_globals.insert(gname.clone(), val_eff.clone());
                if let Some(nr) = val_nr {
                    env.local_global_num_ranges
                        .insert(gname.clone(), nr.clone());
                    self.record_global_num_write(gname.clone(), nr);
                }
                if let Some(oid) = val_obj {
                    env.global_objs.insert(gname.clone(), oid);
                } else {
                    env.global_objs.remove(&gname);
                }
                self.record_global_write(gname, val_eff, span);
            }
            Place::Deref(inner) => {
                self.check_null_deref_place(inner, env, span);
                if let Some(p_idx) = self.place_as_param(inner, env) {
                    env.written_deref_params.insert(p_idx);
                    env.param_deref.insert(p_idx, val_eff.clone());
                    self.record_out_param_write(p_idx, val_eff, span);
                    if let Some(nr) = val_nr {
                        env.param_deref_num_ranges.insert(p_idx, nr.clone());
                        self.record_out_param_num_range(p_idx, nr);
                    }
                    return;
                }
                if let Place::Local(loc) = inner.as_ref()
                    && let Some(target_place) = env.addr_of.get(loc).cloned()
                    && trail.push(*loc)
                {
                    self.write_place_with_num_inner(
                        &target_place,
                        WritePayload {
                            eff: val_eff,
                            nr: val_nr,
                            obj: val_obj,
                        },
                        env,
                        span,
                        trail,
                    );
                    trail.pop();
                }
            }
            Place::Field { base, field } => {
                if self.is_this_place(base) {
                    env.obj_fields
                        .insert((0, field.clone(), None), val_eff.clone());
                    self.record_this_field_write(field.clone(), None, val_eff.clone(), span);
                    if let Some(nr) = val_nr {
                        env.obj_field_num_ranges
                            .insert((0, field.clone(), None), nr.clone());
                        self.record_this_field_num_write(field.clone(), nr);
                    }
                    if let Some(arr_oid) = val_obj {
                        let indexed: Vec<(i64, ValueEffect)> = env
                            .obj_fields
                            .iter()
                            .filter_map(|((oid, f, idx), eff)| {
                                if *oid == arr_oid && f == "*" {
                                    idx.map(|i| (i, eff.clone()))
                                } else {
                                    None
                                }
                            })
                            .collect();
                        for (idx, eff) in indexed {
                            env.obj_fields
                                .insert((0, field.clone(), Some(idx)), eff.clone());
                            self.record_this_field_write(field.clone(), Some(idx), eff, span);
                        }
                    }
                    return;
                }
                if let Some(oid) = self.place_obj_id(base, env) {
                    env.obj_fields.insert((oid, field.clone(), None), val_eff);
                    if let Some(nr) = val_nr {
                        env.obj_field_num_ranges
                            .insert((oid, field.clone(), None), nr);
                    }
                } else if let Some(p_idx) = self.place_as_param(base, env) {
                    self.record_out_param_write(p_idx, val_eff, span);
                    if let Some(nr) = val_nr {
                        self.record_out_param_num_range(p_idx, nr);
                    }
                }
            }
            Place::Index { base, index } => {
                let idx_eff = self.eval_operand(index, env, span);
                let const_idx = match idx_eff {
                    ValueEffect::ConstInt(n, _) => i64::try_from(n).ok(),
                    _ => None,
                };
                self.check_oob_access(base, &idx_eff, true, env, span);

                if let Some((field, _)) = self.extract_this_field(base) {
                    env.obj_fields
                        .insert((0, field.clone(), const_idx), val_eff.clone());
                    self.record_this_field_write(field.clone(), const_idx, val_eff, span);
                    if let Some(nr) = val_nr {
                        env.obj_field_num_ranges
                            .insert((0, field.clone(), const_idx), nr.clone());
                        self.record_this_field_num_write(field, nr);
                    }
                    return;
                }
                if let Place::Field {
                    base: obj_base,
                    field,
                } = base.as_ref()
                    && let Some(oid) = self.place_obj_id(obj_base, env)
                {
                    env.obj_fields
                        .insert((oid, field.clone(), const_idx), val_eff);
                    if let Some(nr) = val_nr {
                        env.obj_field_num_ranges
                            .insert((oid, field.clone(), const_idx), nr);
                    }
                    return;
                }
                if let Some(oid) = self.place_obj_id(base, env) {
                    env.obj_fields
                        .insert((oid, "*".to_string(), const_idx), val_eff);
                } else if let Place::Local(loc) = base.as_ref()
                    && !self.local_to_param.contains_key(loc)
                {
                    let oid = self.alloc_obj_id();
                    env.local_objs.insert(*loc, oid);
                    env.obj_fields
                        .insert((oid, "*".to_string(), const_idx), val_eff);
                } else if let Some(p_idx) = self.place_as_param(base, env) {
                    self.record_out_param_write(p_idx, val_eff, span);
                }
            }
        }
    }

    fn into_summary(self) -> MirFnSummary {
        let mut ret = self.ret_acc.unwrap_or(ValueEffect::Unknown);
        let mut behavioral_sanitizer_clear_mask = HashMap::new();

        if let ValueEffect::ParamTransformed {
            param_idx,
            ref mut clear_hazards,
            charset,
            ref numeric_cast,
            ..
        } = ret
        {
            let mut proved = *clear_hazards;
            if numeric_cast.as_ref().is_some_and(MirType::is_numeric) {
                proved |= ALL_INJECTION_HAZ;
            }
            if let Some(cs) = charset {
                proved |= charset::hazards_cleared_by_charset(cs);
            }
            if !self.ret_transforms.is_empty() {
                proved |= probe_behavioral_sanitizer(&self.ret_transforms);
            }
            if proved != 0 {
                *clear_hazards |= proved;
                behavioral_sanitizer_clear_mask.insert(param_idx, proved);
            }
        }

        MirFnSummary {
            key: SymFnKey {
                file_id: self.module.file_id,
                fn_id: self.func.id,
            },
            name: self.func.name.clone(),
            class_name: self.func.class_name.clone(),
            qualified_name: self.func.qualified_name.clone(),
            language: self.module.language,
            is_constructor: self.func.is_constructor,
            is_method: self.func.is_method,
            ret,
            ret_ty: self.func.return_ty.clone(),
            out_param_writes: self.out_param_writes,
            this_field_writes: self.this_field_writes,
            global_writes: self.global_writes,
            param_frees: self.param_frees,
            sink_triggers: self.sink_triggers,
            fault_templates: self.fault_templates,
            direct_callees: self.direct_callees,
            behavioral_sanitizer_clear_mask,
            span: self.func.span,
            ret_num_range: self.ret_num_range,
            out_param_num_ranges: self.out_param_num_ranges,
            global_num_writes: self.global_num_writes,
            this_field_num_writes: self.this_field_num_writes,
            numeric_fault_templates: self.numeric_fault_templates,
            sink_guards: self.sink_guards,
        }
    }
}
