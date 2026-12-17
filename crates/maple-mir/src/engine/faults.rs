//! Loop-bound resource exhaustion, memory-leak verification, memory/numeric
//! fault emission, and intra-/cross-file witness trace builders.

use ironoak_hir::BinOp;
use maple_lower::catalog::rule_by_id;
use maple_value::smt::{CmpOp, LinearExpr, SmtAtom, SmtVar};

use crate::ir::{AllocKind, MirInstKind, MirType, Operand, Place};
use crate::state::{MemFault, MirVal, NumInterval, NumericFault, PredOrigin, RegionId, RegionLife};
use crate::summary::{MirFnSummary, NumericFaultTemplate, SinkTemplate};

use super::exec::ExecState;
use super::helpers::fault_span;
use super::{
    FnAnalyzer, MAX_SAFE_ALLOC_BYTES, MAX_SAFE_LOOP_BOUND, MirFinding, MirTraceStep,
    RULE_BUFFER_OVERFLOW, RULE_DIV_BY_ZERO, RULE_DOUBLE_FREE, RULE_INT_OVERFLOW,
    RULE_INVALID_FREE_OFFSET, RULE_MEMORY_LEAK, RULE_NULL_DEREF, RULE_OOB_READ,
    RULE_RESOURCE_EXHAUSTION, RULE_UAF, RULE_UNCONTROLLED_ALLOC, RULE_UNINIT_VAR,
};

struct InterprocOverflowSpec<'a> {
    op: BinOp,
    rhs_const: Option<i128>,
    ty: &'a MirType,
    call_span: (u32, u32),
    fspan: (u32, u32),
}

impl<'a> FnAnalyzer<'a> {
    /// Loop-bound resource exhaustion check (`RULE_RESOURCE_EXHAUSTION = 39`) evaluated
    /// in the CURRENT path-refined `MirState` (after all enclosing guards like `if (n >= 0 && n <= 5)`!).
    pub(super) fn check_loop_resource_exhaustion(
        &mut self,
        cond: &Operand,
        span: (u32, u32),
        state: &ExecState,
    ) {
        let (cond_val, _) = self.eval_operand(cond, state, span);
        let Some(pred) = &cond_val.pred_origin else {
            return;
        };

        let bound_place = match pred {
            PredOrigin::Cmp {
                op: BinOp::Lt | BinOp::Le,
                rhs_place: Some(bp),
                ..
            } => bp,
            PredOrigin::Cmp {
                op: BinOp::Gt | BinOp::Ge | BinOp::Ne,
                lhs: Some(bp),
                ..
            } => bp,
            _ => return,
        };

        let (bound_val, _) = self.read_place_exec(bound_place, state, span);
        if (bound_val.ts_must_safe & crate::state::TS_LINEAR_LEN) != 0 {
            self.refuted_count += 1;
            return;
        }
        let is_external = bound_val.num.external || bound_val.str_dom.source_bits != 0;
        let is_excessive_const = bound_val.num.is_known
            && bound_val.num.lo >= super::exec_ops::EXCESSIVE_CONST_ALLOC_COUNT;
        if !is_external && !is_excessive_const {
            return;
        }

        let exceeds_limit = !bound_val.num.is_known || bound_val.num.hi > MAX_SAFE_LOOP_BOUND;
        if !exceeds_limit {
            self.refuted_count += 1;
            return;
        }

        let extra = bound_val
            .num
            .sym
            .as_ref()
            .map(|s| {
                vec![SmtAtom::LinearCmp {
                    lhs: LinearExpr::from_var(SmtVar(s.clone())),
                    op: CmpOp::Gt,
                    rhs: MAX_SAFE_LOOP_BOUND,
                }]
            })
            .unwrap_or_default();

        if !state.mir.is_fault_feasible(&extra) {
            self.refuted_count += 1;
            return;
        }

        self.verified_count += 1;
        self.emit_finding(
            RULE_RESOURCE_EXHAUSTION,
            span,
            "Unbounded external value controls loop iteration count without an upper-bound check."
                .to_string(),
            format!(
                "external loop bound [{}, {}] exceeds safe limit {MAX_SAFE_LOOP_BOUND}",
                bound_val.num.lo, bound_val.num.hi
            ),
            true,
            vec![MirTraceStep {
                file_id: self.module.file_id,
                span,
                label: "unbounded loop condition".to_string(),
            }],
        );
    }

    pub(super) fn check_memory_leaks(&mut self, state: &ExecState, return_span: (u32, u32)) {
        if !matches!(self.module.language, "c" | "cpp") {
            return;
        }
        // Only check functions that perform explicit heap allocation AND free logic or
        // clearly non-escaping local heap allocations (conservative to prevent cross-CWE noise).
        let has_heap_alloc = state.mir.regions.iter().any(|r| {
            matches!(
                r.alloc_kind,
                AllocKind::Malloc | AllocKind::NewScalar | AllocKind::NewArray
            )
        });
        if !has_heap_alloc
            || !state.mir.is_fault_feasible(&[])
            || self.is_infeasible_by_cross_module_const(state)
        {
            return;
        }
        // Only fire when there is at least one un-freed, non-escaping, non-faulted heap allocation
        // AND the function returns `void` (so it cannot be an allocator helper returning a pointer).
        if self.func.return_ty != MirType::Void {
            return;
        }
        for reg in &state.mir.regions {
            if matches!(
                reg.alloc_kind,
                AllocKind::Malloc | AllocKind::NewScalar | AllocKind::NewArray
            ) && reg.life == RegionLife::Alive
                && !state.escaped_regions.contains(&reg.id)
                && !self.faulted_regions.contains(&reg.id)
                && reg.alloc_span != (0, 0)
            {
                // Ensure this region was actually leaked (not freed on all paths).
                let is_still_live_local = state
                    .mir
                    .locals
                    .iter()
                    .any(|l| l.ptr.as_ref().is_some_and(|p| p.region == reg.id));
                if is_still_live_local {
                    self.emit_finding(
                        RULE_MEMORY_LEAK,
                        return_span,
                        "Heap-allocated memory is not freed before function exit.".to_string(),
                        format!(
                            "region #{} allocated at {:?} leaks on return",
                            reg.id.0, reg.alloc_span
                        ),
                        false,
                        vec![
                            MirTraceStep {
                                file_id: self.module.file_id,
                                span: reg.alloc_span,
                                label: "heap allocation".to_string(),
                            },
                            MirTraceStep {
                                file_id: self.module.file_id,
                                span: return_span,
                                label: "function exits without freeing allocation".to_string(),
                            },
                        ],
                    );
                    break;
                }
            }
        }
    }

    /// Returns `true` iff an active branch guard in `state` contradicts a cross-module
    /// `const` global initializer defined elsewhere in `self.modules`.
    pub(super) fn is_infeasible_by_cross_module_const(&self, state: &ExecState) -> bool {
        for guard in &state.mir.active_guards {
            if let PredOrigin::Cmp {
                op,
                lhs: Some(Place::Global(gid)),
                rhs_const: Some(rhs_c),
                ..
            } = guard
                && let Some(g) = self.module.globals.get(gid.index())
                && let Some(actual) = self.lookup_cross_module_const_int(&g.name)
                && !eval_const_int_cmp(*op, actual, *rhs_c)
            {
                return true;
            }
        }
        false
    }

    fn lookup_cross_module_const_int(&self, global_name: &str) -> Option<i128> {
        for m in self.modules {
            for g in &m.globals {
                if g.name == global_name && g.is_const {
                    match &g.init_const {
                        Some(Operand::ConstInt(v, _)) => return Some(*v),
                        Some(Operand::ConstBool(b)) => return Some(i128::from(*b)),
                        _ => {}
                    }
                }
            }
        }
        None
    }

    /// Returns `true` when `var_name` IS explicitly initialized on another branch of `self.func`,
    /// and the current uninitialized path is gated solely by an unresolved external/header global
    /// constant (whose compile/link-time value is absent from the analyzed translation units).
    fn is_extern_const_guarded_partial_init(&self, var_name: &str, state: &ExecState) -> bool {
        let Some(target_local) = self
            .func
            .locals
            .iter()
            .find(|l| l.name == var_name)
            .map(|l| l.id)
        else {
            return false;
        };
        let has_unresolved_global_guard = state.mir.active_guards.iter().any(|guard| {
            let PredOrigin::Cmp {
                lhs: Some(Place::Global(gid)),
                ..
            } = guard
            else {
                return false;
            };
            let Some(g) = self.module.globals.get(gid.index()) else {
                return false;
            };
            let has_any_init = self
                .modules
                .iter()
                .flat_map(|m| m.globals.iter())
                .any(|mg| mg.name == g.name && mg.init_const.is_some());
            if has_any_init {
                return false;
            }
            let written_in_fn = self.func.blocks.iter().any(|bb| {
                bb.insts.iter().any(|inst| {
                    matches!(
                        &inst.kind,
                        MirInstKind::Store {
                            place: Place::Global(wgid),
                            ..
                        } if wgid == gid
                    )
                })
            });
            !written_in_fn
        });
        if !has_unresolved_global_guard {
            return false;
        }
        self.func.blocks.iter().any(|bb| {
            bb.insts.iter().any(|inst| match &inst.kind {
                MirInstKind::Assign { dest, .. } => *dest == target_local,
                MirInstKind::Call { dest: Some(d), .. } => *d == target_local,
                MirInstKind::Store {
                    place: Place::Local(d),
                    ..
                } => *d == target_local,
                _ => false,
            })
        })
    }

    pub(super) fn emit_mem_fault(&mut self, fault: MemFault, span: (u32, u32), state: &ExecState) {
        if !state.mir.is_fault_feasible(&[]) || self.is_infeasible_by_cross_module_const(state) {
            self.refuted_count += 1;
            return;
        }
        if let MemFault::UninitializedRead { ref var_name, .. } = fault
            && self.is_extern_const_guarded_partial_init(var_name, state)
        {
            self.refuted_count += 1;
            return;
        }
        let eff_span = if span != (0, 0) {
            span
        } else {
            fault_span(&fault)
        };
        let (rule_id, msg, witness, mut trace) = match fault {
            MemFault::NullDeref { desc, .. } => (
                RULE_NULL_DEREF,
                format!("Null pointer dereference: {desc}."),
                desc,
                vec![MirTraceStep {
                    file_id: self.module.file_id,
                    span: eff_span,
                    label: "null pointer dereference".to_string(),
                }],
            ),
            MemFault::UseAfterFree {
                free_span, desc, ..
            } => {
                let mut tr = Vec::new();
                let mut matched_rid: Option<RegionId> = None;
                if let Some(fs) = free_span {
                    if let Some((&rid, &orig)) = state
                        .region_free_origin
                        .iter()
                        .find(|&(_, &o)| o.callee_span == fs || o.call_span == fs)
                    {
                        matched_rid = Some(rid);
                        if let Some(&(alloc_fid, alloc_sp)) = state.region_alloc_origin.get(&rid) {
                            tr.push(MirTraceStep {
                                file_id: alloc_fid,
                                span: alloc_sp,
                                label: "memory allocated in callee".to_string(),
                            });
                        }
                        tr.push(MirTraceStep {
                            file_id: orig.file_id,
                            span: orig.callee_span,
                            label: "memory freed here".to_string(),
                        });
                    } else {
                        tr.push(MirTraceStep {
                            file_id: self.module.file_id,
                            span: fs,
                            label: "memory freed here".to_string(),
                        });
                    }
                }
                if matched_rid.is_none()
                    && let Some(&(alloc_fid, alloc_sp)) = state.region_alloc_origin.values().next()
                {
                    tr.insert(
                        0,
                        MirTraceStep {
                            file_id: alloc_fid,
                            span: alloc_sp,
                            label: "memory allocated in callee".to_string(),
                        },
                    );
                }
                tr.push(MirTraceStep {
                    file_id: self.module.file_id,
                    span: eff_span,
                    label: "use after free".to_string(),
                });
                (
                    RULE_UAF,
                    format!("Use-after-free detected: {desc}."),
                    desc,
                    tr,
                )
            }
            MemFault::DoubleFree { free_span, .. } => {
                let mut tr = Vec::new();
                if let Some(fs) = free_span {
                    if let Some((_, &orig)) = state
                        .region_free_origin
                        .iter()
                        .find(|&(_, &o)| o.callee_span == fs || o.call_span == fs)
                    {
                        tr.push(MirTraceStep {
                            file_id: orig.file_id,
                            span: orig.callee_span,
                            label: "first free".to_string(),
                        });
                    } else {
                        tr.push(MirTraceStep {
                            file_id: self.module.file_id,
                            span: fs,
                            label: "first free".to_string(),
                        });
                    }
                }
                tr.push(MirTraceStep {
                    file_id: self.module.file_id,
                    span: eff_span,
                    label: "second free (double free)".to_string(),
                });
                (
                    RULE_DOUBLE_FREE,
                    "Double-free detected: memory was already freed.".to_string(),
                    "second deallocation of freed region".to_string(),
                    tr,
                )
            }
            MemFault::InvalidFree { kind, .. } => {
                let (msg, witness, label) = match kind {
                    AllocKind::Stack | AllocKind::Static | AllocKind::Param => (
                        format!("Invalid deallocation of non-heap ({kind:?}) memory."),
                        format!("free of non-heap memory ({kind:?})"),
                        "deallocation of non-heap memory".to_string(),
                    ),
                    AllocKind::Malloc
                    | AllocKind::NewScalar
                    | AllocKind::NewArray
                    | AllocKind::Object => (
                        format!(
                            "Mismatched deallocator or displaced pointer free for {kind:?} allocation."
                        ),
                        format!("mismatched or displaced deallocation ({kind:?})"),
                        "mismatched/displaced deallocation".to_string(),
                    ),
                };
                (
                    RULE_INVALID_FREE_OFFSET,
                    msg,
                    witness,
                    vec![MirTraceStep {
                        file_id: self.module.file_id,
                        span: eff_span,
                        label,
                    }],
                )
            }
            MemFault::OobRead { desc, .. } => (
                RULE_OOB_READ,
                format!("Out-of-bounds read: {desc}."),
                desc,
                vec![MirTraceStep {
                    file_id: self.module.file_id,
                    span: eff_span,
                    label: "out-of-bounds read".to_string(),
                }],
            ),
            MemFault::BufferOverflow { desc, .. } => (
                RULE_BUFFER_OVERFLOW,
                format!("Out-of-bounds write / buffer overflow: {desc}."),
                desc,
                vec![MirTraceStep {
                    file_id: self.module.file_id,
                    span: eff_span,
                    label: "buffer overflow write".to_string(),
                }],
            ),
            MemFault::UninitializedRead { var_name, .. } => (
                RULE_UNINIT_VAR,
                format!("Read of uninitialized variable `{var_name}`."),
                format!("`{var_name}` is uninitialized"),
                vec![MirTraceStep {
                    file_id: self.module.file_id,
                    span: eff_span,
                    label: format!("uninitialized read of `{var_name}`"),
                }],
            ),
        };

        // Enrich cross-file free step if we didn't match by `free_span` above.
        if matches!(rule_id, RULE_UAF | RULE_DOUBLE_FREE)
            && trace.len() == 1
            && let Some(&orig) = state.region_free_origin.values().next()
        {
            trace.insert(
                0,
                MirTraceStep {
                    file_id: orig.file_id,
                    span: orig.callee_span,
                    label: "memory freed in callee".to_string(),
                },
            );
        }

        self.verified_count += 1;
        self.emit_finding(rule_id, eff_span, msg, witness, true, trace);
    }

    pub(super) fn emit_mem_fault_with_callee(
        &mut self,
        fault: MemFault,
        call_span: (u32, u32),
        callee_sum: &MirFnSummary,
        callee_span: (u32, u32),
        state: &ExecState,
    ) {
        if !state.mir.is_fault_feasible(&[]) || self.is_infeasible_by_cross_module_const(state) {
            self.refuted_count += 1;
            return;
        }
        let (rule_id, msg, witness) = match fault {
            MemFault::DoubleFree { .. } => (
                RULE_DOUBLE_FREE,
                format!(
                    "Double-free via `{}`: memory was already freed.",
                    callee_sum.qualified_name
                ),
                format!("double-free in `{}`", callee_sum.qualified_name),
            ),
            MemFault::InvalidFree { kind, .. } => (
                RULE_INVALID_FREE_OFFSET,
                format!(
                    "Invalid deallocation ({kind:?}) via `{}`.",
                    callee_sum.qualified_name
                ),
                format!("invalid free in `{}`", callee_sum.qualified_name),
            ),
            other => {
                self.emit_mem_fault(other, call_span, state);
                return;
            }
        };
        self.verified_count += 1;
        self.emit_finding(
            rule_id,
            call_span,
            msg,
            witness,
            true,
            vec![
                MirTraceStep {
                    file_id: self.module.file_id,
                    span: call_span,
                    label: format!("call to `{}`", callee_sum.qualified_name),
                },
                MirTraceStep {
                    file_id: callee_sum.key.file_id,
                    span: callee_span,
                    label: format!("deallocation inside `{}`", callee_sum.qualified_name),
                },
            ],
        );
    }

    pub(super) fn emit_numeric_fault(
        &mut self,
        fault: NumericFault,
        span: (u32, u32),
        state: &ExecState,
        is_external_or_definite: bool,
    ) {
        if !is_external_or_definite {
            return;
        }
        if !state.mir.is_fault_feasible(&[]) || self.is_infeasible_by_cross_module_const(state) {
            self.refuted_count += 1;
            return;
        }
        self.emit_numeric_fault_unchecked(fault, span, state);
    }

    pub(super) fn emit_numeric_fault_unchecked(
        &mut self,
        fault: NumericFault,
        span: (u32, u32),
        _state: &ExecState,
    ) {
        let (rule_id, msg, witness) = match fault {
            NumericFault::IntOverflow {
                op, max, ty_max, ..
            } => (
                RULE_INT_OVERFLOW,
                format!("Integer overflow on `{op:?}`: upper bound {max} exceeds {ty_max}."),
                format!("Maple-CEGAR witness: max {max} > type max {ty_max}"),
            ),
            NumericFault::IntUnderflow {
                op, min, ty_min, ..
            } => (
                RULE_INT_OVERFLOW,
                format!("Integer underflow on `{op:?}`: lower bound {min} below {ty_min}."),
                format!("Maple-CEGAR witness: min {min} < type min {ty_min}"),
            ),
            NumericFault::NarrowingTruncation {
                src_lo,
                src_hi,
                dst_ty,
            } => (
                RULE_INT_OVERFLOW,
                format!("Narrowing truncation converting [{src_lo}, {src_hi}] to `{dst_ty:?}`."),
                format!("range [{src_lo}, {src_hi}] truncated to {dst_ty:?}"),
            ),
            NumericFault::DivByZero { is_float } => (
                RULE_DIV_BY_ZERO,
                if is_float {
                    "Floating-point division by zero.".to_string()
                } else {
                    "Integer division or modulo by zero.".to_string()
                },
                "divisor may be zero".to_string(),
            ),
            NumericFault::InvalidShift {
                shift_lo,
                shift_hi,
                width_bits,
            } => (
                RULE_INT_OVERFLOW,
                format!(
                    "Invalid shift amount [{shift_lo}, {shift_hi}] for {width_bits}-bit integer."
                ),
                format!("shift [{shift_lo}, {shift_hi}] outside 0..{width_bits}"),
            ),
        };
        self.verified_count += 1;
        self.emit_finding(
            rule_id,
            span,
            msg,
            witness,
            true,
            vec![MirTraceStep {
                file_id: self.module.file_id,
                span,
                label: "numeric fault".to_string(),
            }],
        );
    }

    pub(crate) fn emit_finding(
        &mut self,
        rule_id: u32,
        span: (u32, u32),
        message: String,
        witness: String,
        verified: bool,
        trace: Vec<MirTraceStep>,
    ) {
        self.findings.push(MirFinding {
            file_id: self.module.file_id,
            rule_id,
            span,
            message,
            witness,
            verified,
            trace,
        });
    }

    pub(super) fn build_direct_sink_trace(
        &self,
        val: &MirVal,
        sink_span: (u32, u32),
        rule_id: u32,
    ) -> Vec<MirTraceStep> {
        let mut trace = Vec::new();
        if let Some(orig) = val.str_dom.origin_span
            && orig != sink_span
        {
            trace.push(MirTraceStep {
                file_id: self.module.file_id,
                span: orig,
                label: "taint source".to_string(),
            });
        }
        let rule_name = rule_by_id(rule_id).map_or("sink", |r| r.id);
        trace.push(MirTraceStep {
            file_id: self.module.file_id,
            span: sink_span,
            label: format!("sink ({rule_name})"),
        });
        trace
    }

    pub(super) fn build_callee_sink_trace(
        &self,
        val: &MirVal,
        call_span: (u32, u32),
        callee_sum: &MirFnSummary,
        tmpl: &SinkTemplate,
    ) -> Vec<MirTraceStep> {
        let mut trace = Vec::new();
        if let Some(orig) = val.str_dom.origin_span
            && orig != call_span
        {
            trace.push(MirTraceStep {
                file_id: self.module.file_id,
                span: orig,
                label: "taint source".to_string(),
            });
        }
        trace.push(MirTraceStep {
            file_id: self.module.file_id,
            span: call_span,
            label: format!("call to `{}`", callee_sum.qualified_name),
        });
        trace.push(MirTraceStep {
            file_id: callee_sum.key.file_id,
            span: tmpl.span,
            label: format!("sink inside `{}`", callee_sum.qualified_name),
        });
        trace
    }

    /// Instantiates all Stage A3 [`NumericFaultTemplate`]s recorded on `callee_sum` against
    /// caller's concrete arguments, globals, and receiver fields.
    pub(super) fn apply_numeric_fault_templates(
        &mut self,
        callee_sum: &MirFnSummary,
        arg_vals: &[MirVal],
        recv_region: Option<RegionId>,
        call_span: (u32, u32),
        state: &ExecState,
    ) {
        if callee_sum.numeric_fault_templates.is_empty() {
            return;
        }
        for nft in &callee_sum.numeric_fault_templates {
            let fspan = nft.span();
            if !self.global_guard_allows(callee_sum, fspan, state, recv_region) {
                self.refuted_count += 1;
                continue;
            }
            if !state.mir.is_fault_feasible(&[]) {
                self.refuted_count += 1;
                continue;
            }

            match nft {
                NumericFaultTemplate::IntOverflow {
                    param_idx,
                    op,
                    rhs_const,
                    ty,
                    ..
                } => {
                    if let Some(val) = arg_vals.get(*param_idx) {
                        let spec = InterprocOverflowSpec {
                            op: *op,
                            rhs_const: *rhs_const,
                            ty,
                            call_span,
                            fspan,
                        };
                        self.check_interproc_int_overflow(val, &spec, callee_sum);
                    }
                }
                NumericFaultTemplate::GlobalIntOverflow {
                    global_name,
                    op,
                    rhs_const,
                    ty,
                    ..
                } => {
                    if let Some(val) = state.mir.globals.get(global_name) {
                        let spec = InterprocOverflowSpec {
                            op: *op,
                            rhs_const: *rhs_const,
                            ty,
                            call_span,
                            fspan,
                        };
                        self.check_interproc_int_overflow(val, &spec, callee_sum);
                    }
                }
                NumericFaultTemplate::FieldIntOverflow {
                    field,
                    op,
                    rhs_const,
                    ty,
                    ..
                } => {
                    if let Some(rid) = recv_region
                        && let Some(val) = self.read_object_field_key(rid, field, state)
                    {
                        let spec = InterprocOverflowSpec {
                            op: *op,
                            rhs_const: *rhs_const,
                            ty,
                            call_span,
                            fspan,
                        };
                        self.check_interproc_int_overflow(&val, &spec, callee_sum);
                    }
                }
                NumericFaultTemplate::NarrowingCast {
                    param_idx, dst_ty, ..
                } => {
                    if let Some(val) = arg_vals.get(*param_idx) {
                        self.check_interproc_narrowing_cast(
                            val, dst_ty, callee_sum, call_span, fspan,
                        );
                    }
                }
                NumericFaultTemplate::GlobalNarrowingCast {
                    global_name,
                    dst_ty,
                    ..
                } => {
                    if let Some(val) = state.mir.globals.get(global_name) {
                        self.check_interproc_narrowing_cast(
                            val, dst_ty, callee_sum, call_span, fspan,
                        );
                    }
                }
                NumericFaultTemplate::FieldNarrowingCast { field, dst_ty, .. } => {
                    if let Some(rid) = recv_region
                        && let Some(val) = self.read_object_field_key(rid, field, state)
                    {
                        self.check_interproc_narrowing_cast(
                            &val, dst_ty, callee_sum, call_span, fspan,
                        );
                    }
                }
                NumericFaultTemplate::GlobalDivByZero {
                    global_name,
                    is_float,
                    ..
                } => {
                    if let Some(val) = state.mir.globals.get(global_name) {
                        self.check_interproc_div_by_zero(
                            val, *is_float, callee_sum, call_span, fspan,
                        );
                    }
                }
                NumericFaultTemplate::FieldDivByZero {
                    field, is_float, ..
                } => {
                    if let Some(rid) = recv_region
                        && let Some(val) = self.read_object_field_key(rid, field, state)
                    {
                        self.check_interproc_div_by_zero(
                            &val, *is_float, callee_sum, call_span, fspan,
                        );
                    }
                }
                NumericFaultTemplate::AllocSize { param_idx, .. } => {
                    if let Some(val) = arg_vals.get(*param_idx) {
                        self.check_interproc_alloc_size(val, callee_sum, call_span, fspan, state);
                    }
                }
                NumericFaultTemplate::GlobalAllocSize { global_name, .. } => {
                    if let Some(val) = state.mir.globals.get(global_name) {
                        self.check_interproc_alloc_size(val, callee_sum, call_span, fspan, state);
                    }
                }
                NumericFaultTemplate::FieldAllocSize { field, .. } => {
                    if let Some(rid) = recv_region
                        && let Some(val) = self.read_object_field_key(rid, field, state)
                    {
                        self.check_interproc_alloc_size(&val, callee_sum, call_span, fspan, state);
                    }
                }
            }
        }
    }

    fn check_interproc_int_overflow(
        &mut self,
        val: &MirVal,
        spec: &InterprocOverflowSpec<'_>,
        callee_sum: &MirFnSummary,
    ) {
        let rhs_iv = match spec.rhs_const {
            Some(c) => NumInterval::exact(c, spec.ty.clone()),
            None => val.num.clone(),
        };
        let (_, fault_opt) = NumInterval::eval_binop(spec.op, &val.num, &rhs_iv, spec.ty.clone());
        let Some(nf) = fault_opt else {
            return;
        };
        let is_ext_or_def = nf.is_definite() || val.num.external || val.str_dom.source_bits != 0;
        if !is_ext_or_def {
            return;
        }
        self.verified_count += 1;
        self.emit_finding(
            RULE_INT_OVERFLOW,
            spec.call_span,
            format!(
                "Integer overflow/underflow in `{}` on `{:?}` with range [{}, {}].",
                callee_sum.qualified_name, spec.op, val.num.lo, val.num.hi
            ),
            format!("inter-procedural numeric fault: {nf:?}"),
            true,
            vec![
                MirTraceStep {
                    file_id: self.module.file_id,
                    span: spec.call_span,
                    label: format!("value passed to `{}`", callee_sum.qualified_name),
                },
                MirTraceStep {
                    file_id: callee_sum.key.file_id,
                    span: spec.fspan,
                    label: format!("arithmetic overflow inside `{}`", callee_sum.qualified_name),
                },
            ],
        );
    }

    fn check_interproc_narrowing_cast(
        &mut self,
        val: &MirVal,
        dst_ty: &MirType,
        callee_sum: &MirFnSummary,
        call_span: (u32, u32),
        fspan: (u32, u32),
    ) {
        let (_, fault_opt) = val.cast_to(dst_ty.clone());
        let Some(nf) = fault_opt else {
            return;
        };
        let is_ext_or_def = nf.is_definite()
            || val.num.external
            || val.flt.as_ref().is_some_and(|f| f.external)
            || val.str_dom.source_bits != 0;
        if !is_ext_or_def {
            return;
        }
        self.verified_count += 1;
        self.emit_finding(
            RULE_INT_OVERFLOW,
            call_span,
            format!(
                "Narrowing truncation in `{}` converting value to `{dst_ty:?}`.",
                callee_sum.qualified_name
            ),
            format!("inter-procedural narrowing cast fault: {nf:?}"),
            true,
            vec![
                MirTraceStep {
                    file_id: self.module.file_id,
                    span: call_span,
                    label: format!("call to `{}`", callee_sum.qualified_name),
                },
                MirTraceStep {
                    file_id: callee_sum.key.file_id,
                    span: fspan,
                    label: format!("narrowing cast inside `{}`", callee_sum.qualified_name),
                },
            ],
        );
    }

    fn check_interproc_div_by_zero(
        &mut self,
        val: &MirVal,
        is_float: bool,
        callee_sum: &MirFnSummary,
        call_span: (u32, u32),
        fspan: (u32, u32),
    ) {
        let may_zero = if is_float {
            val.flt
                .as_ref()
                .is_some_and(|f| f.val == Some(0.0) || (f.may_be_zero && f.external))
        } else {
            val.num.is_definitely_zero() || (val.num.may_be_zero() && val.num.external)
        };
        if !may_zero {
            return;
        }
        self.verified_count += 1;
        self.emit_finding(
            RULE_DIV_BY_ZERO,
            call_span,
            format!(
                "Zero or unchecked external divisor flows into `{}`.",
                callee_sum.qualified_name
            ),
            "zero divisor reaches division in callee".to_string(),
            true,
            vec![
                MirTraceStep {
                    file_id: self.module.file_id,
                    span: call_span,
                    label: format!("call to `{}`", callee_sum.qualified_name),
                },
                MirTraceStep {
                    file_id: callee_sum.key.file_id,
                    span: fspan,
                    label: format!("division inside `{}`", callee_sum.qualified_name),
                },
            ],
        );
    }

    fn check_interproc_alloc_size(
        &mut self,
        val: &MirVal,
        callee_sum: &MirFnSummary,
        call_span: (u32, u32),
        fspan: (u32, u32),
        state: &ExecState,
    ) {
        let is_ext = val.num.external || val.str_dom.source_bits != 0;
        let exceeds = !val.num.is_known || val.num.hi > MAX_SAFE_ALLOC_BYTES;
        if !is_ext || !exceeds {
            return;
        }
        let extra = val
            .num
            .sym
            .as_ref()
            .map(|s| {
                vec![SmtAtom::LinearCmp {
                    lhs: LinearExpr::from_var(SmtVar(s.clone())),
                    op: CmpOp::Gt,
                    rhs: MAX_SAFE_ALLOC_BYTES,
                }]
            })
            .unwrap_or_default();
        if !state.mir.is_fault_feasible(&extra) {
            self.refuted_count += 1;
            return;
        }
        self.verified_count += 1;
        self.emit_finding(
            RULE_UNCONTROLLED_ALLOC,
            call_span,
            format!(
                "Unbounded external allocation size flows into `{}`.",
                callee_sum.qualified_name
            ),
            format!(
                "allocation size upper bound {} exceeds safe limit",
                val.num.hi
            ),
            true,
            vec![
                MirTraceStep {
                    file_id: self.module.file_id,
                    span: call_span,
                    label: format!("call to `{}`", callee_sum.qualified_name),
                },
                MirTraceStep {
                    file_id: callee_sum.key.file_id,
                    span: fspan,
                    label: format!("allocation inside `{}`", callee_sum.qualified_name),
                },
            ],
        );
    }
}

fn eval_const_int_cmp(op: BinOp, lhs: i128, rhs: i128) -> bool {
    match op {
        BinOp::Eq => lhs == rhs,
        BinOp::Ne => lhs != rhs,
        BinOp::Lt => lhs < rhs,
        BinOp::Le => lhs <= rhs,
        BinOp::Gt => lhs > rhs,
        BinOp::Ge => lhs >= rhs,
        _ => true,
    }
}

#[cfg(test)]
mod iso_c_semantics_tests {
    use super::super::obligations::RULE_WRONG_RETURN_CHECK;
    use super::super::{
        RULE_BUFFER_OVERFLOW, RULE_INT_OVERFLOW, RULE_NULL_DEREF, RULE_OOB_READ,
        analyze_workspace_mir, lower_file_to_mir,
    };

    fn rules(lang: &'static str, src: &str) -> Vec<u32> {
        let mut parser = ironoak::Parser::new(ironoak::Language::by_name(lang).expect("lang"));
        let tree = parser.parse(src).expect("parse");
        let module = lower_file_to_mir(0, lang, "sample", &tree, src);
        analyze_workspace_mir(&[module], &[None], 1)
            .findings
            .into_iter()
            .map(|f| f.rule_id)
            .collect()
    }

    #[test]
    fn fscanf_char_overflow_and_guarded_safe() {
        let bad_add = r#"void f(void) { char c = ' '; if (fscanf(stdin, "%c", &c) == 1) { char r = c + 1; (void)r; } }"#;
        let bad_mul = r#"void f(void) { char c = ' '; if (fscanf(stdin, "%c", &c) == 1) { char r = c * 2; (void)r; } }"#;
        let safe_add = r#"void f(void) { char c = ' '; if (fscanf(stdin, "%c", &c) == 1 && c < CHAR_MAX) { char r = c + 1; (void)r; } }"#;
        assert!(rules("c", bad_add).contains(&RULE_INT_OVERFLOW));
        assert!(rules("c", bad_mul).contains(&RULE_INT_OVERFLOW));
        assert!(!rules("c", safe_add).contains(&RULE_INT_OVERFLOW));
    }

    #[test]
    fn discarded_temp_return_and_fread_short_read_sentinel() {
        let discarded_fgets = r#"void f(void) { char buf[100]; fgets(buf, 100, stdin); }"#;
        let checked_fgets =
            r#"void f(void) { char buf[100]; if (fgets(buf, 100, stdin) == NULL) { return; } }"#;
        let bad_fread =
            r#"void f(void) { char buf[100]; if (fread(buf, 1, 99, stdin) == 0) { return; } }"#;
        let streaming_fread =
            r#"void f(void) { char buf[100]; while (fread(buf, 1, 99, stdin) > 0) {} }"#;
        let single_fread = r#"void f(void) { char buf[100]; if (fread(buf, sizeof(buf), 1, stdin) == 0) { return; } }"#;
        assert!(rules("c", discarded_fgets).contains(&RULE_WRONG_RETURN_CHECK));
        assert!(!rules("c", checked_fgets).contains(&RULE_WRONG_RETURN_CHECK));
        assert!(rules("c", bad_fread).contains(&RULE_WRONG_RETURN_CHECK));
        assert!(!rules("c", streaming_fread).contains(&RULE_WRONG_RETURN_CHECK));
        assert!(!rules("c", single_fread).contains(&RULE_WRONG_RETURN_CHECK));
    }

    #[test]
    fn joined_branch_alloca_loop_bounds_and_wide_narrow_mismatch() {
        let bad_loop = r#"
int coin(void);
void f(void) {
    int *data = NULL;
    if (coin()) { data = (int *)alloca(10); } else { data = (int *)alloca(10 * sizeof(int)); }
    int src[10] = {0};
    size_t i;
    for (i = 0; i < 10; i++) { data[i] = src[i]; }
}"#;
        let safe_loop = r#"
int coin(void);
void f(void) {
    int *data = NULL;
    if (coin()) { data = (int *)alloca(10 * sizeof(int)); } else { data = (int *)alloca(10 * sizeof(int)); }
    int src[10] = {0};
    size_t i;
    for (i = 0; i < 10; i++) { data[i] = src[i]; }
}"#;
        assert!(rules("c", bad_loop).contains(&RULE_BUFFER_OVERFLOW));
        assert!(!rules("c", safe_loop).contains(&RULE_BUFFER_OVERFLOW));

        let bad_wide_strlen = r#"void f(void) { void *data = (void *)L"AAAAAAAAAA"; size_t n = strlen((char *)data); void *dst = calloc(n + 1, sizeof(wchar_t)); if (dst == NULL) { exit(1); } wcscpy((wchar_t *)dst, (wchar_t *)data); free(dst); }"#;
        let bad_wide_bytes = r#"void f(void) { void *data = (void *)L"AAAAAAAAAA"; size_t n = wcslen((wchar_t *)data); void *dst = calloc(n + 1, 1); if (dst == NULL) { exit(1); } wcscpy((wchar_t *)dst, (wchar_t *)data); free(dst); }"#;
        let safe_wide = r#"void f(void) { void *data = (void *)L"AAAAAAAAAA"; size_t n = wcslen((wchar_t *)data); void *dst = calloc(n + 1, sizeof(wchar_t)); if (dst == NULL) { exit(1); } wcscpy((wchar_t *)dst, (wchar_t *)data); free(dst); }"#;
        let bad_narrow_wcslen = r#"void f(void) { char buf[20] = "hello"; size_t n = wcslen((wchar_t *)buf); (void)n; }"#;
        assert!(rules("c", bad_wide_strlen).contains(&RULE_BUFFER_OVERFLOW));
        assert!(rules("c", bad_wide_bytes).contains(&RULE_BUFFER_OVERFLOW));
        assert!(!rules("c", safe_wide).contains(&RULE_BUFFER_OVERFLOW));
        assert!(rules("c", bad_narrow_wcslen).contains(&RULE_OOB_READ));
    }

    #[test]
    fn bare_pointer_truthiness_and_scanf_eof_sentinel() {
        let safe_strchr =
            r#"void f(char *buf) { char *r = strchr(buf, '\n'); if (r) { *r = '\0'; } }"#;
        let safe_strchr_dyn =
            r#"void f(char *buf, int ch) { char *r = strchr(buf, ch); if (r) { *r = '\0'; } }"#;
        let bad_strchr = r#"void f(char *buf) { char *r = strchr(buf, '\n'); *r = '\0'; }"#;
        let bad_calloc = r#"void f(void) { char *p = (char *)calloc(10, 1); strcpy(p, "hi"); }"#;
        let safe_calloc = r#"void f(void) { char *p = (char *)calloc(10, 1); if (p) { strcpy(p, "hi"); free(p); } }"#;
        assert!(!rules("c", safe_strchr).contains(&RULE_NULL_DEREF));
        assert!(!rules("c", safe_strchr_dyn).contains(&RULE_NULL_DEREF));
        assert!(rules("c", bad_strchr).contains(&RULE_NULL_DEREF));
        assert!(rules("c", bad_calloc).contains(&RULE_NULL_DEREF));
        assert!(!rules("c", safe_calloc).contains(&RULE_NULL_DEREF));

        let bad_fscanf =
            r#"void f(void) { char d[100]; if (fscanf(stdin, "%99s", d) == 0) { return; } }"#;
        let safe_fscanf_eof =
            r#"void f(void) { char d[100]; if (fscanf(stdin, "%99s", d) == EOF) { return; } }"#;
        let safe_fscanf_lt0 =
            r#"void f(void) { char d[100]; if (fscanf(stdin, "%99s", d) < 0) { return; } }"#;
        let safe_fscanf_ne1 =
            r#"void f(void) { char d[100]; if (fscanf(stdin, "%99s", d) != 1) { return; } }"#;
        assert!(rules("c", bad_fscanf).contains(&RULE_WRONG_RETURN_CHECK));
        assert!(!rules("c", safe_fscanf_eof).contains(&RULE_WRONG_RETURN_CHECK));
        assert!(!rules("c", safe_fscanf_lt0).contains(&RULE_WRONG_RETURN_CHECK));
        assert!(!rules("c", safe_fscanf_ne1).contains(&RULE_WRONG_RETURN_CHECK));
    }

    #[test]
    fn memset_nul_length_algebra_struct_alloca_wide_region_and_remove_zero_ok() {
        // Deliverable 1: `memset` + NUL-terminator exact length algebra (`strcpy`/`strcat`/`wcscpy`)
        let memset_bof = r#"
void f(void) {
    char dst[50];
    char src[100];
    memset(src, 'C', 99);
    src[99] = '\0';
    strcpy(dst, src);
}"#;
        let memset_short_nul_safe = r#"
void f(void) {
    char dst[50];
    char src[100];
    memset(src, 'C', 99);
    src[40] = '\0';
    strcpy(dst, src);
}"#;
        let memset_zero_safe = r#"
void f(void) {
    char dst[16];
    char src[100];
    memset(src, 0, 100);
    strcpy(dst, src);
}"#;
        let strcat_bof = r#"
void f(void) {
    char dst[60];
    char src[50];
    memset(dst, 'A', 30);
    dst[30] = '\0';
    memset(src, 'B', 35);
    src[35] = '\0';
    strcat(dst, src);
}"#;
        let cpp_ext_strcpy = r#"
#include <cstring>
#include <string>
void f(std::string ext) {
    char *dst = new char[16];
    std::strcpy(dst, ext.c_str());
    delete[] dst;
}"#;
        assert!(rules("c", memset_bof).contains(&RULE_BUFFER_OVERFLOW));
        assert!(!rules("c", memset_short_nul_safe).contains(&RULE_BUFFER_OVERFLOW));
        assert!(!rules("c", memset_zero_safe).contains(&RULE_BUFFER_OVERFLOW));
        assert!(rules("c", strcat_bof).contains(&RULE_BUFFER_OVERFLOW));
        assert!(rules("cpp", cpp_ext_strcpy).contains(&RULE_BUFFER_OVERFLOW));

        // Deliverable 2: typed `ALLOCA(N * sizeof(T))` opaque-struct element width
        let struct_alloca_bof = r#"
typedef struct _pair { int a; int b; } pairStruct;
void f(void) {
    pairStruct *data = (pairStruct *)ALLOCA(50 * sizeof(pairStruct));
    pairStruct src[100];
    size_t i;
    for (i = 0; i < 100; i++) { data[i] = src[i]; }
}"#;
        let class_alloca_safe = r#"
class PairClass { public: int a; int b; };
void f() {
    PairClass *data = (PairClass *)ALLOCA(10 * sizeof(PairClass));
    for (int i = 0; i < 10; i++) { data[i].a = 1; data[i].b = 2; }
}"#;
        assert!(rules("c", struct_alloca_bof).contains(&RULE_BUFFER_OVERFLOW));
        assert!(!rules("cpp", class_alloca_safe).contains(&RULE_BUFFER_OVERFLOW));

        // Deliverable 4: region-preserved `is_wide_char` across `(void *)` cast & static global
        let wide_static_cwe135 = r#"
static void *g_wide_ptr;
void f(void) {
    wchar_t *wbuf = (wchar_t *)malloc(50 * sizeof(wchar_t));
    if (wbuf == NULL) { exit(1); }
    wmemset(wbuf, L'A', 49);
    wbuf[49] = L'\0';
    g_wide_ptr = (void *)wbuf;
    size_t n = strlen((char *)g_wide_ptr);
    void *dst = malloc((n + 1) * sizeof(wchar_t));
    if (dst == NULL) { exit(1); }
    wcscpy((wchar_t *)dst, (wchar_t *)g_wide_ptr);
    free(dst);
    free(wbuf);
}"#;
        assert!(rules("c", wide_static_cwe135).contains(&RULE_BUFFER_OVERFLOW));

        // Deliverable 5A: ISO C99 `remove`/`_wremove`/`rename`/`_wrename` ZeroOk sentinel
        let bad_remove = r#"void f(void) { if (remove("old.txt") == 0) { return; } }"#;
        let bad_wremove = r#"void f(void) { if (_wremove(L"old.txt") == 0) { return; } }"#;
        let bad_rename = r#"void f(void) { if (rename("a", "b") == 0) { return; } }"#;
        let bad_wrename = r#"void f(void) { if (_wrename(L"a", L"b") == 0) { return; } }"#;
        let safe_remove = r#"void f(void) { if (remove("old.txt") != 0) { return; } }"#;
        let safe_rename = r#"void f(void) { if (rename("a", "b") != 0) { return; } }"#;
        assert!(rules("c", bad_remove).contains(&RULE_WRONG_RETURN_CHECK));
        assert!(rules("c", bad_wremove).contains(&RULE_WRONG_RETURN_CHECK));
        assert!(rules("c", bad_rename).contains(&RULE_WRONG_RETURN_CHECK));
        assert!(rules("c", bad_wrename).contains(&RULE_WRONG_RETURN_CHECK));
        assert!(!rules("c", safe_remove).contains(&RULE_WRONG_RETURN_CHECK));
        assert!(!rules("c", safe_rename).contains(&RULE_WRONG_RETURN_CHECK));
    }
}
