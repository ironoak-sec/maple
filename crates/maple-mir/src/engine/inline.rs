//! Bounded Context-Sensitive MIR Call Inlining.
//!
//! Executes eligible internal/cross-file callees directly over their explicit MIR CFG
//! inside the caller's live abstract state (globals, memory regions, alpha-renamed
//! SMT path atoms, global guards, receiver objects, and by-ref parameter writebacks)
//! before falling back to Tarjan SCC bi-abductive summaries.

use std::collections::{BTreeMap, VecDeque};

use maple_lower::catalog;
use maple_value::smt::{CmpOp, LinearExpr, SmtAtom, SmtVar};

use crate::ir::{
    AllocKind, BlockId, Callee, LocalId, MirFn, MirInstKind, MirModule, MirTerm, MirType, Operand,
    Place, Rvalue,
};
use crate::state::{
    InitState, MemoryRegion, MirState, MirVal, NumInterval, PredOrigin, PtrVal, RegionId,
    RegionLife,
};
use crate::summary::{SymFnKey, WorkspaceSummaries, fn_explicit_params, fn_this_local};

use super::exec::{ExecState, FreeOrigin};
use super::helpers::{i64_type, mir_type_hint_str, u64_type};
use super::{CallCtx, FnAnalyzer, InlineContext, MirTraceStep};

/// Maximum nested call-inlining depth (`0 -> 1 -> 2`).
pub(super) const MAX_INLINE_DEPTH: u8 = 2;
/// Maximum basic blocks permitted for an inline-eligible callee.
pub(super) const MAX_INLINE_BLOCKS: usize = 48;
/// Maximum total MIR instructions permitted for an inline-eligible callee.
pub(super) const MAX_INLINE_INSTS: usize = 256;
/// Maximum CFG worklist steps permitted for a single inlined call invocation.
pub(super) const MAX_INLINE_STEPS: usize = 256;
/// Maximum total inlined CFG steps shared across an entire root function analysis.
pub(super) const MAX_TOTAL_INLINE_STEPS: usize = 512;
/// Maximum total inlined call invocations per root function analysis.
pub(super) const MAX_TOTAL_INLINE_CALLS: usize = 16;
/// Maximum live memory regions in caller state permitted before falling back to O(1) summaries.
const MAX_INLINE_REGIONS: usize = 64;

/// Returns `true` iff `func` satisfies the strict DoS-bounded MIR inlining gate.
pub(super) fn is_inline_eligible(func: &MirFn) -> bool {
    if func.blocks.is_empty() || func.is_test || func.blocks.len() > MAX_INLINE_BLOCKS {
        return false;
    }
    let total_insts: usize = func.blocks.iter().map(|b| b.insts.len()).sum();
    total_insts <= MAX_INLINE_INSTS
}

/// Returns `true` iff `func` is a non-entrypoint, non-root internal helper that is
/// already executed in-context by its callers via [`FnAnalyzer::try_inline_call`].
///
/// Skipping standalone execution of such helpers eliminates false positives from
/// unconstrained `Top` parameters or uninitialized global/field state while
/// preserving full verification at every caller site.
pub(super) fn is_skippable_called_helper(
    module: &MirModule,
    modules: &[MirModule],
    func: &MirFn,
    summaries: &WorkspaceSummaries,
) -> bool {
    if !is_inline_eligible(func) {
        return false;
    }
    if func.name == "main" || func.name == "<module>" {
        return false;
    }
    let key = SymFnKey {
        file_id: module.file_id,
        fn_id: func.id,
    };
    if !summaries.called_fns.contains(&key) {
        return false;
    }
    // Never skip a standalone function if no other function exists in the workspace
    // (guards against a sole self-recursive root function).
    if modules.len() == 1 && module.functions.len() <= 1 {
        return false;
    }

    let param_meta: Vec<(String, Option<String>, Vec<String>)> = fn_explicit_params(func)
        .iter()
        .filter_map(|pid| func.locals.get(pid.index()))
        .map(|l| {
            (
                l.name.clone(),
                l.type_name.clone().or_else(|| mir_type_hint_str(&l.ty)),
                Vec::new(),
            )
        })
        .collect();
    if catalog::is_entrypoint_fn(module.language, &func.name, &func.annotations, &param_meta) {
        return false;
    }

    !fn_explicit_params(func).is_empty() || fn_reads_mutable_global_or_field(func, module)
}

struct InlineOutcome {
    joined_ret: Option<MirVal>,
    exit_states: Vec<ExecState>,
}

impl<'a> FnAnalyzer<'a> {
    /// Attempts bounded context-sensitive MIR CFG inlining for `target_key`.
    ///
    /// Returns `true` iff the callee completed cleanly within [`MAX_INLINE_STEPS`] and
    /// all return values, findings, region/global side effects, and by-ref writebacks
    /// were committed into `caller_state`. Returns `false` when ineligible or over
    /// budget so the caller falls back cleanly to `apply_workspace_summary`.
    pub(super) fn try_inline_call(
        &mut self,
        target_key: SymFnKey,
        call: &CallCtx<'_>,
        caller_state: &mut ExecState,
    ) -> bool {
        if self.inline_depth >= MAX_INLINE_DEPTH
            || self.inline_calls_left == 0
            || self.inline_budget == 0
            || caller_state.mir.regions.len() > MAX_INLINE_REGIONS
            || self.call_stack.contains(&target_key)
        {
            return false;
        }
        let Some((callee_module, callee_fn)) = lookup_workspace_fn(self.modules, target_key) else {
            return false;
        };
        if !is_inline_eligible(callee_fn) {
            return false;
        }
        if !caller_state.mir.is_fault_feasible(&[]) {
            return true;
        }
        self.inline_calls_left -= 1;

        let caller_region_count = caller_state.mir.regions.len();
        let pre_region_lives: Vec<RegionLife> =
            caller_state.mir.regions.iter().map(|r| r.life).collect();

        // Construct callee's MirState preserving caller's RegionIds verbatim (`0..caller_region_count`).
        let mut callee_mir = MirState {
            regions: caller_state.mir.regions.clone(),
            globals: caller_state.mir.globals.clone(),
            ..MirState::default()
        };

        // Seed any globals declared in `callee_module` that are not yet present in caller's map.
        for g in &callee_module.globals {
            if !callee_mir.globals.contains_key(&g.name) {
                let gval = if let Some(eff) = self
                    .summaries
                    .global_init_effects
                    .get(&(callee_module.file_id, g.name.clone()))
                {
                    self.effect_to_val(eff, &mut callee_mir, g.span)
                } else if let Some(op) = &g.init_const {
                    callee_mir.eval_operand(op, callee_module).0
                } else {
                    MirVal::unknown(g.ty.clone())
                };
                callee_mir.globals.insert(g.name.clone(), gval);
            }
        }

        // Alpha-rename caller's local SMT symbols so callee's `local_0` never collides with caller's `local_0`.
        let sym_prefix = format!("in{}_", self.inline_depth);
        callee_mir.path_atoms = caller_state
            .mir
            .path_atoms
            .iter()
            .map(|a| alpha_rename_atom(a, &sym_prefix))
            .collect();
        callee_mir.active_guards = caller_state
            .mir
            .active_guards
            .iter()
            .filter(|g| !pred_uses_local(g))
            .cloned()
            .collect();

        // Allocate callee locals (plus callee's own stack arrays and unions after caller's regions).
        callee_mir.locals.reserve(callee_fn.locals.len());
        for local in &callee_fn.locals {
            let mut val = if local.is_param {
                MirVal::unknown(local.ty.clone())
            } else {
                MirVal::uninit(local.ty.clone())
            };
            val.num.sym = Some(format!("local_{}", local.id.0));

            if let Some(arr_len) = local.stack_array_len {
                let elem_bytes = local.ty.pointee_type().byte_width().unwrap_or(1).max(1);
                let cap_elems = NumInterval::exact(i128::from(arr_len), u64_type());
                let cap_bytes =
                    NumInterval::exact(i128::from(arr_len) * i128::from(elem_bytes), u64_type());
                if let Some(rid) = callee_mir.alloc_region(
                    AllocKind::Stack,
                    elem_bytes,
                    Some(cap_elems),
                    Some(cap_bytes),
                    None,
                    local.span,
                ) {
                    val = MirVal::from_ptr(PtrVal::new(rid), local.ty.clone());
                }
            } else if local.is_union
                && let Some(rid) =
                    callee_mir.alloc_region(AllocKind::Stack, 1, None, None, None, local.span)
            {
                val = MirVal::from_ptr(PtrVal::new(rid), MirType::Aggregate);
            }
            callee_mir.locals.push(val);
        }

        // Synchronize caller's `addr_aliases` into their backing regions before entering callee,
        // and snapshot those regions for post-call writeback (avoiding caller/callee LocalId collisions).
        let zero_idx = NumInterval::exact(0, i64_type());
        let mut writebacks: Vec<(RegionId, Place, MemoryRegion)> = Vec::new();
        for (&rid, caller_place) in &caller_state.addr_aliases {
            if rid.index() < callee_mir.regions.len() {
                let cur = self.raw_read_caller_place(caller_place, caller_state, call.span);
                if cur.init != InitState::Uninit {
                    callee_mir.regions[rid.index()].write_elem(&zero_idx, cur);
                    callee_mir.regions[rid.index()].init = InitState::Init;
                }
                writebacks.push((
                    rid,
                    caller_place.clone(),
                    callee_mir.regions[rid.index()].clone(),
                ));
            }
        }

        // Bind `this` / receiver local (allocating a fresh `Object` if `is_new` had no prior alloc).
        let mut fresh_new_obj: Option<MirVal> = None;
        if let Some(this_loc) = fn_this_local(callee_fn) {
            let recv_val = match call.callee {
                Callee::Method { receiver, .. } => {
                    let (rv, fault) = self.eval_operand(receiver, caller_state, call.span);
                    if let Some(f) = fault {
                        self.emit_mem_fault(f, call.span, caller_state);
                    }
                    Some(rv)
                }
                Callee::Direct(_)
                    if !call.is_new
                        && (callee_fn.is_method || callee_fn.is_constructor)
                        && callee_fn.class_name == self.func.class_name =>
                {
                    self.this_local
                        .and_then(|id| caller_state.mir.locals.get(id.index()).cloned())
                }
                _ => None,
            };

            let bound_this = if let Some(rv) = recv_val {
                rv
            } else if call.is_new {
                if let Some(rid) = callee_mir.alloc_region(
                    AllocKind::Object,
                    1,
                    None,
                    None,
                    callee_fn.class_name.clone(),
                    call.span,
                ) {
                    callee_mir.regions[rid.index()].life = RegionLife::Alive;
                    callee_mir.regions[rid.index()].init = InitState::Init;
                    let obj = MirVal::from_ptr(PtrVal::new(rid), MirType::Aggregate);
                    fresh_new_obj = Some(obj.clone());
                    obj
                } else {
                    MirVal::unknown(MirType::Aggregate)
                }
            } else {
                MirVal::unknown(MirType::Aggregate)
            };

            if this_loc.index() < callee_mir.locals.len() {
                callee_mir.locals[this_loc.index()] = bound_this;
            }
        }

        // Bind explicit parameters (by-value and by-ref C++ `T&` / C# `ref`/`out` / PHP `&$x`).
        let explicit_params = fn_explicit_params(callee_fn);
        for (idx, &param_loc) in explicit_params.iter().enumerate() {
            let Some(param_meta) = callee_fn.locals.get(param_loc.index()) else {
                continue;
            };
            let Some(arg_val) = call.arg_vals.get(idx) else {
                continue;
            };

            if param_meta.is_ref_param {
                let elem_bytes = param_meta.ty.byte_width().unwrap_or(8).max(1);
                let ptr_ty = MirType::Ptr {
                    elem_bits: u8::try_from(elem_bytes * 8).ok(),
                };
                if let Some(Operand::Copy(caller_place)) = call.args.get(idx) {
                    if let Some(cell_rid) = callee_mir.alloc_region(
                        AllocKind::Param,
                        elem_bytes,
                        Some(NumInterval::exact(1, u64_type())),
                        Some(NumInterval::exact(i128::from(elem_bytes), u64_type())),
                        None,
                        param_meta.span,
                    ) {
                        if arg_val.init != InitState::Uninit {
                            callee_mir.regions[cell_rid.index()]
                                .write_elem(&zero_idx, arg_val.clone());
                            callee_mir.regions[cell_rid.index()].init = InitState::Init;
                        }
                        writebacks.push((
                            cell_rid,
                            caller_place.clone(),
                            callee_mir.regions[cell_rid.index()].clone(),
                        ));
                        callee_mir.locals[param_loc.index()] =
                            MirVal::from_ptr(PtrVal::new(cell_rid), ptr_ty);
                    }
                } else if let Some(ptr) = &arg_val.ptr
                    && caller_state.addr_aliases.contains_key(&ptr.region)
                {
                    callee_mir.locals[param_loc.index()] = arg_val.clone();
                } else if let Some(cell_rid) = callee_mir.alloc_region(
                    AllocKind::Param,
                    elem_bytes,
                    Some(NumInterval::exact(1, u64_type())),
                    Some(NumInterval::exact(i128::from(elem_bytes), u64_type())),
                    None,
                    param_meta.span,
                ) {
                    callee_mir.regions[cell_rid.index()].write_elem(&zero_idx, arg_val.clone());
                    callee_mir.regions[cell_rid.index()].init = InitState::Init;
                    callee_mir.locals[param_loc.index()] =
                        MirVal::from_ptr(PtrVal::new(cell_rid), ptr_ty);
                }
            } else {
                let mut bound = arg_val.clone();
                let caller_sym = bound.num.sym.clone();
                if bound.ty == MirType::Unknown && param_meta.ty != MirType::Unknown {
                    bound.ty = param_meta.ty.clone();
                }
                let callee_sym = format!("local_{}", param_loc.0);
                bound.num.sym = Some(callee_sym.clone());
                if let Some(orig_sym) = caller_sym
                    && bound.num.exact_val().is_none()
                    && !fn_mutates_local(callee_fn, param_loc)
                {
                    let renamed = alpha_rename_var_name(&orig_sym, &sym_prefix);
                    if let Some(diff) = LinearExpr::from_var(SmtVar(callee_sym))
                        .sub(&LinearExpr::from_var(SmtVar(renamed)))
                    {
                        callee_mir.push_path_atom(SmtAtom::LinearCmp {
                            lhs: diff,
                            op: CmpOp::Eq,
                            rhs: 0,
                        });
                    }
                }
                callee_mir.locals[param_loc.index()] = bound;
            }
        }

        // Seed snapshotted lexical closure captures into callee globals & matching locals.
        if let Some(caps) = caller_state.closure_envs.get(&callee_fn.qualified_name) {
            for (cap_name, cap_val) in caps {
                callee_mir.globals.insert(cap_name.clone(), cap_val.clone());
                for loc in &callee_fn.locals {
                    if !loc.is_param
                        && loc.name == *cap_name
                        && loc.id.index() < callee_mir.locals.len()
                    {
                        callee_mir.locals[loc.id.index()] = cap_val.clone();
                    }
                }
            }
        }

        // Build callee ExecState preserving caller's region metadata and marking caller-owned
        // regions as pre-escaped so the callee never falsely reports a leak on caller's heap buffers.
        let mut callee_exec = ExecState::from_mir(callee_mir);
        callee_exec.closure_envs = caller_state.closure_envs.clone();
        callee_exec.region_raw_class = caller_state.region_raw_class.clone();
        callee_exec.region_free_origin = caller_state.region_free_origin.clone();
        callee_exec.region_alloc_origin = caller_state.region_alloc_origin.clone();
        for i in 0..caller_region_count {
            callee_exec.escaped_regions.insert(RegionId(i as u32));
        }

        let mut next_stack = self.call_stack.clone();
        next_stack.push(target_key);
        let callee_host = if callee_module.file_id == self.module.file_id {
            self.host_ctx
        } else {
            None
        };
        let mut callee_analyzer = FnAnalyzer::new_inlined(
            callee_module,
            self.modules,
            callee_fn,
            self.summaries,
            self.tomography,
            callee_host,
            InlineContext {
                depth: self.inline_depth + 1,
                budget: self.inline_budget,
                calls_left: self.inline_calls_left,
                call_stack: next_stack,
                faulted_regions: self.faulted_regions.clone(),
            },
        );

        let outcome = callee_analyzer.run_inline_cfg(callee_exec);
        // Always charge the shared per-root-function inline budget so nested calls cannot blow up.
        self.inline_budget = callee_analyzer.inline_budget;
        self.inline_calls_left = callee_analyzer.inline_calls_left;
        let Some(outcome) = outcome else {
            // Inline step budget exceeded: discard partial state and fall back to summary.
            return false;
        };

        // Commit callee's verified/refuted counts, faulted regions, and findings (with caller hop).
        self.verified_count += callee_analyzer.verified_count;
        self.refuted_count += callee_analyzer.refuted_count;
        self.faulted_regions.extend(callee_analyzer.faulted_regions);

        for mut finding in callee_analyzer.findings {
            finding.trace.insert(
                0,
                MirTraceStep {
                    file_id: self.module.file_id,
                    span: call.span,
                    label: format!("call `{}`", callee_fn.name),
                },
            );
            self.findings.push(finding);
        }

        // Merge all normal return states back into caller's live ExecState.
        if let Some(mut merged_exit) = outcome.exit_states.into_iter().reduce(|a, b| a.join(&b)) {
            // Update caller globals with callee's final global map.
            for (gname, gval) in merged_exit.mir.globals {
                caller_state.mir.globals.insert(gname, gval);
            }

            // Record cross-file alloc & free origins for regions created or freed inside callee.
            for (idx, reg) in merged_exit.mir.regions.iter().enumerate() {
                let rid = RegionId(idx as u32);
                if idx >= caller_region_count {
                    merged_exit
                        .region_alloc_origin
                        .entry(rid)
                        .or_insert((callee_module.file_id, reg.alloc_span));
                } else if pre_region_lives[idx] != RegionLife::Freed
                    && reg.life == RegionLife::Freed
                {
                    merged_exit
                        .region_free_origin
                        .entry(rid)
                        .or_insert(FreeOrigin {
                            file_id: callee_module.file_id,
                            callee_span: reg.free_span.unwrap_or(callee_fn.span),
                            call_span: call.span,
                        });
                }
            }

            caller_state.mir.regions = merged_exit.mir.regions;
            caller_state.region_raw_class = merged_exit.region_raw_class;
            caller_state.region_free_origin = merged_exit.region_free_origin;
            caller_state.region_alloc_origin = merged_exit.region_alloc_origin;

            // Write back mutated `addr_aliases` and `is_ref_param` cells to caller's exact places.
            for (rid, caller_place, before_reg) in writebacks {
                if let Some(after_reg) = caller_state.mir.regions.get(rid.index()).cloned()
                    && after_reg != before_reg
                {
                    if let Some(mut updated) = after_reg.read_elem(&zero_idx) {
                        if after_reg.str_dom.is_tainted() && !updated.str_dom.is_tainted() {
                            updated.str_dom = after_reg.str_dom.clone();
                        }
                        let _ =
                            self.write_place_exec(&caller_place, updated, call.span, caller_state);
                    } else if after_reg.str_dom != before_reg.str_dom {
                        let mut cur =
                            self.raw_read_caller_place(&caller_place, caller_state, call.span);
                        cur.str_dom = after_reg.str_dom;
                        cur.init = InitState::Init;
                        let _ = self.write_place_exec(&caller_place, cur, call.span, caller_state);
                    }
                }
            }
        }

        // Write joined return value (or freshly allocated `new` object) into caller's destination local.
        if let Some(dest) = call.dest {
            let mut ret_val = outcome
                .joined_ret
                .or(fresh_new_obj)
                .unwrap_or_else(|| MirVal::unknown(callee_fn.return_ty.clone()));
            if ret_val.ty == MirType::Unknown && callee_fn.return_ty != MirType::Unknown {
                ret_val.ty = callee_fn.return_ty.clone();
            }
            if ret_val.num.sym.is_none() {
                ret_val.num.sym = Some(format!("local_{}", dest.0));
            }
            let _ =
                caller_state
                    .mir
                    .write_place(&Place::Local(dest), ret_val, call.span, self.module);
        }

        true
    }

    /// Executes `self.func`'s CFG from an inlined `entry` state within [`MAX_INLINE_STEPS`].
    ///
    /// Returns `None` if the step budget is exceeded before the worklist drains.
    fn run_inline_cfg(&mut self, entry: ExecState) -> Option<InlineOutcome> {
        let num_blocks = self.func.blocks.len();
        let mut seen_states: Vec<Vec<ExecState>> = vec![Vec::new(); num_blocks];
        let mut loop_visits: Vec<usize> = vec![0; num_blocks];
        let mut worklist: VecDeque<(BlockId, ExecState)> = VecDeque::new();

        seen_states[0].push(entry.clone());
        worklist.push_back((BlockId(0), entry));

        let mut joined_ret: Option<MirVal> = None;
        let mut exit_states: Vec<ExecState> = Vec::new();
        let mut steps = 0usize;

        while let Some((bb_id, mut state)) = worklist.pop_front() {
            if steps >= MAX_INLINE_STEPS || self.inline_budget == 0 {
                return None;
            }
            steps += 1;
            self.inline_budget -= 1;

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
                        joined_ret = Some(match joined_ret {
                            Some(prev) => prev.join(&ret_val),
                            None => ret_val,
                        });
                    }
                    self.check_memory_leaks(&state, *span);
                    exit_states.push(state);
                }
                MirTerm::Unreachable => {}
            }
        }

        Some(InlineOutcome {
            joined_ret,
            exit_states,
        })
    }

    /// Reads a caller place without triggering uninitialized-read faults (used for `addr_aliases` sync).
    fn raw_read_caller_place(&self, place: &Place, state: &ExecState, span: (u32, u32)) -> MirVal {
        match place {
            Place::Local(id) => state
                .mir
                .locals
                .get(id.index())
                .cloned()
                .unwrap_or_else(|| MirVal::uninit(MirType::Unknown)),
            Place::Global(gid) => {
                let gname = self
                    .module
                    .globals
                    .get(gid.index())
                    .map(|g| g.name.as_str())
                    .unwrap_or("");
                state
                    .mir
                    .globals
                    .get(gname)
                    .cloned()
                    .unwrap_or_else(|| MirVal::unknown(MirType::Unknown))
            }
            _ => self.read_place_exec(place, state, span).0,
        }
    }
}

fn lookup_workspace_fn(modules: &[MirModule], key: SymFnKey) -> Option<(&MirModule, &MirFn)> {
    let module = modules
        .get(key.file_id as usize)
        .filter(|m| m.file_id == key.file_id)
        .or_else(|| modules.iter().find(|m| m.file_id == key.file_id))?;
    let func = module.functions.get(key.fn_id.index())?;
    (func.id == key.fn_id).then_some((module, func))
}

fn alpha_rename_var_name(name: &str, prefix: &str) -> String {
    if name.starts_with("local_") {
        format!("{prefix}{name}")
    } else if let Some(rest) = name.strip_prefix("__len__local_") {
        format!("__len__{prefix}local_{rest}")
    } else {
        name.to_string()
    }
}

fn alpha_rename_var(var: &SmtVar, prefix: &str) -> SmtVar {
    SmtVar(alpha_rename_var_name(&var.0, prefix))
}

fn alpha_rename_linear_expr(expr: &LinearExpr, prefix: &str) -> LinearExpr {
    let mut terms = BTreeMap::new();
    for (v, &coeff) in &expr.terms {
        terms.insert(alpha_rename_var(v, prefix), coeff);
    }
    LinearExpr {
        terms,
        constant: expr.constant,
    }
}

fn alpha_rename_atom(atom: &SmtAtom, prefix: &str) -> SmtAtom {
    match atom {
        SmtAtom::LinearCmp { lhs, op, rhs } => SmtAtom::LinearCmp {
            lhs: alpha_rename_linear_expr(lhs, prefix),
            op: *op,
            rhs: *rhs,
        },
        SmtAtom::StrEq(v, s) => SmtAtom::StrEq(alpha_rename_var(v, prefix), s.clone()),
        SmtAtom::StrNe(v, s) => SmtAtom::StrNe(alpha_rename_var(v, prefix), s.clone()),
        SmtAtom::StrVarEq(a, b) => {
            SmtAtom::StrVarEq(alpha_rename_var(a, prefix), alpha_rename_var(b, prefix))
        }
        SmtAtom::StrVarNe(a, b) => {
            SmtAtom::StrVarNe(alpha_rename_var(a, prefix), alpha_rename_var(b, prefix))
        }
        SmtAtom::StrPrefix(v, s) => SmtAtom::StrPrefix(alpha_rename_var(v, prefix), s.clone()),
        SmtAtom::StrSuffix(v, s) => SmtAtom::StrSuffix(alpha_rename_var(v, prefix), s.clone()),
        SmtAtom::StrContains(v, s) => SmtAtom::StrContains(alpha_rename_var(v, prefix), s.clone()),
        SmtAtom::StrLenCmp { var, op, rhs } => SmtAtom::StrLenCmp {
            var: alpha_rename_var(var, prefix),
            op: *op,
            rhs: *rhs,
        },
        SmtAtom::StrCharset { var, allowed } => SmtAtom::StrCharset {
            var: alpha_rename_var(var, prefix),
            allowed: *allowed,
        },
        SmtAtom::BoolPred { key, val } => SmtAtom::BoolPred {
            key: alpha_rename_var_name(key, prefix),
            val: *val,
        },
        SmtAtom::IsNull { var, is_null } => SmtAtom::IsNull {
            var: alpha_rename_var(var, prefix),
            is_null: *is_null,
        },
        SmtAtom::VarAlias { a, b } => SmtAtom::VarAlias {
            a: alpha_rename_var(a, prefix),
            b: alpha_rename_var(b, prefix),
        },
        SmtAtom::VarNotAlias { a, b } => SmtAtom::VarNotAlias {
            a: alpha_rename_var(a, prefix),
            b: alpha_rename_var(b, prefix),
        },
    }
}

fn pred_uses_local(pred: &PredOrigin) -> bool {
    match pred {
        PredOrigin::Cmp { lhs, rhs_place, .. } => {
            lhs.as_ref().is_some_and(|p| p.root_local().is_some())
                || rhs_place.as_ref().is_some_and(|p| p.root_local().is_some())
        }
        PredOrigin::StrStartsWith {
            place,
            prefix_place,
            ..
        } => {
            place.root_local().is_some()
                || prefix_place
                    .as_ref()
                    .is_some_and(|p| p.root_local().is_some())
        }
        PredOrigin::NullCheck { place, .. }
        | PredOrigin::StrEq { place, .. }
        | PredOrigin::StrInAllowlist { place, .. }
        | PredOrigin::StrContains { place, .. }
        | PredOrigin::RegexMatch { place, .. }
        | PredOrigin::AbsCmp { place, .. } => place.root_local().is_some(),
        PredOrigin::And(a, b) | PredOrigin::Or(a, b) => pred_uses_local(a) || pred_uses_local(b),
        PredOrigin::Not(inner) => pred_uses_local(inner),
    }
}

fn fn_mutates_local(func: &MirFn, target: LocalId) -> bool {
    for bb in &func.blocks {
        for inst in &bb.insts {
            match &inst.kind {
                MirInstKind::Assign { dest, .. } if *dest == target => return true,
                MirInstKind::Store {
                    place: Place::Local(id),
                    ..
                } if *id == target => return true,
                MirInstKind::Call { dest: Some(d), .. } if *d == target => return true,
                _ => {}
            }
        }
    }
    false
}

fn fn_reads_mutable_global_or_field(func: &MirFn, module: &MirModule) -> bool {
    let place_reads_gf = |place: &Place| -> bool {
        let mut cur = place;
        loop {
            match cur {
                Place::Global(gid) => {
                    return !module.globals.get(gid.index()).is_some_and(|g| g.is_const);
                }
                Place::Field { .. } => return true,
                Place::Index { base, .. } | Place::Deref(base) | Place::UnionAlias(base) => {
                    cur = base;
                }
                Place::Local(_) => return false,
            }
        }
    };
    let op_reads_gf = |op: &Operand| -> bool {
        match op {
            Operand::Copy(p) => place_reads_gf(p),
            _ => false,
        }
    };

    for bb in &func.blocks {
        for inst in &bb.insts {
            match &inst.kind {
                MirInstKind::Assign { rvalue, .. } => match rvalue {
                    Rvalue::Use(op)
                    | Rvalue::UnaryOp { operand: op, .. }
                    | Rvalue::Cast { operand: op, .. }
                    | Rvalue::Alloc { count: op, .. } => {
                        if op_reads_gf(op) {
                            return true;
                        }
                    }
                    Rvalue::BinaryOp { left, right, .. } => {
                        if op_reads_gf(left) || op_reads_gf(right) {
                            return true;
                        }
                    }
                    Rvalue::AddrOf(p) => {
                        if place_reads_gf(p) {
                            return true;
                        }
                    }
                    Rvalue::StringConcat(ops) | Rvalue::ArrayLit(ops) => {
                        if ops.iter().any(&op_reads_gf) {
                            return true;
                        }
                    }
                    Rvalue::Format { fmt, args } => {
                        if op_reads_gf(fmt) || args.iter().any(&op_reads_gf) {
                            return true;
                        }
                    }
                    Rvalue::MapLit(entries) => {
                        if entries
                            .iter()
                            .any(|(k, v)| k.as_ref().is_some_and(&op_reads_gf) || op_reads_gf(v))
                        {
                            return true;
                        }
                    }
                    Rvalue::SizeOf(_) | Rvalue::Closure { .. } | Rvalue::RawExpr(_) => {}
                },
                MirInstKind::Store { place, value } => {
                    if op_reads_gf(value) || place_reads_gf(place) {
                        return true;
                    }
                }
                MirInstKind::Call { callee, args, .. } => {
                    if args.iter().any(&op_reads_gf) {
                        return true;
                    }
                    match callee {
                        Callee::Method { receiver, .. } | Callee::Indirect(receiver) => {
                            if op_reads_gf(receiver) {
                                return true;
                            }
                        }
                        Callee::Direct(_) => {}
                    }
                }
                MirInstKind::Nop => {}
            }
        }
        match &bb.term {
            MirTerm::Branch { cond, .. } if op_reads_gf(cond) => return true,
            MirTerm::Return(Some(op), _) if op_reads_gf(op) => return true,
            _ => {}
        }
    }
    false
}
