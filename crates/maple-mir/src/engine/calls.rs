//! Call dispatch, 4-tier workspace call resolution, bi-abductive summary
//! application (including numeric ranges, fault templates, and mutable global
//! control-flag guards), and callee/place introspection.

use maple_abi::MapleCharSet128;
use maple_lower::catalog;

use crate::ir::{AllocKind, Callee, MirType, Operand, Place};
use crate::state::{
    FloatState, InitState, MemFault, MirState, MirVal, NumInterval, PtrVal, RegionId, StrDomain,
    StrPiece,
};
use crate::summary::{
    MirFnSummary, NumRangeEffect, ParamFaultTemplate, SinkTrigger, SymFnKey, ValueEffect,
    rule_id_to_sink_grammar,
};

use super::exec::{CallInst, ExecState, FreeOrigin};
use super::helpers::{
    alloc_kind_to_dealloc, i64_type, simple_type_name, split_qualified, u64_type,
    wrap_val_with_template,
};
use super::{
    CallCtx, FnAnalyzer, MirTraceStep, RULE_BUFFER_OVERFLOW, RULE_DIV_BY_ZERO, RULE_NULL_DEREF,
    RULE_OOB_READ, RULE_TLS_BYPASS, RULE_UNINIT_VAR, ResolvedCalleeInfo, SinkCheckSpec,
};

impl<'a> FnAnalyzer<'a> {
    pub(super) fn exec_call(&mut self, inst: CallInst<'_>, state: &mut ExecState) {
        let CallInst {
            dest,
            callee,
            args,
            arg_names,
            is_new,
            span,
        } = inst;
        if let Some(d) = dest {
            state.invalidate_on_write(&Place::Local(d));
        }

        // Detect C variadic macro initializers (`va_start(ap, ...)`, `va_copy(dst, src)`, `va_end(ap)`)
        // so arg 0 is NOT flagged as uninitialized and is marked `InitState::Init`.
        let is_va_macro = matches!(self.module.language, "c" | "cpp")
            && matches!(
                callee,
                Callee::Direct(name)
                    if matches!(
                        name.as_str(),
                        "va_start"
                            | "va_copy"
                            | "va_end"
                            | "__builtin_va_start"
                            | "__builtin_va_copy"
                            | "__builtin_va_end"
                    )
            );

        let mut arg_vals = Vec::with_capacity(args.len());
        for (idx, a) in args.iter().enumerate() {
            let (v, fault) = self.eval_operand(a, state, span);
            if let Some(f) = fault
                && !(is_va_macro && idx == 0 && matches!(f, MemFault::UninitializedRead { .. }))
            {
                self.emit_mem_fault(f, span, state);
            }
            arg_vals.push(v);
        }

        if let Some(d) = dest {
            state.purge_local_constraints(d);
        }

        if is_va_macro {
            if let Some(Operand::Copy(ap_place)) = args.first() {
                if let Place::Local(id) = ap_place
                    && let Some(loc) = state.mir.locals.get_mut(id.index())
                {
                    loc.init = InitState::Init;
                } else {
                    let (mut cur, _) = self.read_place_exec(ap_place, state, span);
                    cur.init = InitState::Init;
                    let _ = state.mir.write_place(ap_place, cur, span, self.module);
                }
            }
            return;
        }

        // Any local whose address (`&x`) is passed as a call argument (e.g. `memset(&s, 0, ...)`,
        // `scanf("%d", &x)`, `regcomp(&re, ...)`, `WSAStartup(..., &wsaData)`, `foo(&out)`) may be
        // initialized by the callee: mark both the local and its alias region `InitState::Init`.
        for av in &arg_vals {
            if let Some(ptr) = &av.ptr {
                if let Some(Place::Local(id)) = state.addr_aliases.get(&ptr.region)
                    && let Some(loc) = state.mir.locals.get_mut(id.index())
                {
                    loc.init = InitState::Init;
                }
                if let Some(reg) = state.mir.regions.get_mut(ptr.region.index())
                    && state.addr_aliases.contains_key(&ptr.region)
                {
                    reg.init = InitState::Init;
                }
            }
        }

        // Check TLS verification disable keyword arguments (`verify=False`, `rejectUnauthorized=false`, ...).
        for (idx, kw_opt) in arg_names.iter().enumerate() {
            if let Some(kw) = kw_opt.as_deref()
                && let Some(vv) = arg_vals.get(idx)
            {
                let bool_v = if matches!(vv.ty, MirType::Bool) {
                    vv.num.exact_val().map(|n| n != 0)
                } else {
                    None
                };
                let int_v = vv.num.exact_val().and_then(|n| i64::try_from(n).ok());
                if catalog::is_tls_disable_kv(kw, bool_v, int_v) && state.mir.is_fault_feasible(&[])
                {
                    self.emit_finding(
                        RULE_TLS_BYPASS,
                        span,
                        format!("TLS verification disabled via `{kw}`."),
                        format!("keyword argument `{kw}` disables TLS certificate verification"),
                        true,
                        vec![MirTraceStep {
                            file_id: self.module.file_id,
                            span,
                            label: format!("TLS verification disabled (`{kw}`)"),
                        }],
                    );
                }
            }
        }

        let info = self.inspect_callee(callee, state, span);

        let call_ctx = CallCtx {
            dest,
            callee,
            args,
            arg_names,
            arg_vals: &arg_vals,
            is_new,
            span,
        };
        self.check_sleep_resource_exhaustion(&info, &call_ctx, state);

        // Step A: Resolve internal / cross-file workspace function via bounded context-sensitive
        // MIR CFG inlining, falling back to Tarjan SCC bi-abductive summaries when outside bounds.
        if let Some(target_key) = self.resolve_workspace_callee(&info, is_new) {
            if self.try_inline_call(target_key, &call_ctx, state) {
                return;
            }
            if let Some(callee_sum) = self.summaries.get(target_key) {
                self.apply_workspace_summary(callee_sum, &call_ctx, state);
                return;
            }
        }

        // Step A2: Indirect invocation on a freshly allocated object (e.g., PHP `new Class(...)`
        // parsed as `Call(New(Class), args)` or callable object `__invoke`/`__call__`):
        // preserve object identity & forward args into `__invoke` / constructor!
        if let Callee::Indirect(op) = callee {
            let (obj_val, _) = self.eval_operand(op, state, span);
            if obj_val.fn_ref.is_none()
                && let Some(ptr) = &obj_val.ptr
                && let Some(reg) = state.mir.regions.get(ptr.region.index())
                && reg.alloc_kind == AllocKind::Object
            {
                if let Some(cls) = reg.class_name.clone() {
                    let invoke_key = self
                        .summaries
                        .resolve_call(
                            self.module.file_id,
                            self.func.class_name.as_deref(),
                            Some(&cls),
                            "__invoke",
                            self.modules,
                        )
                        .or_else(|| {
                            self.summaries.resolve_call(
                                self.module.file_id,
                                self.func.class_name.as_deref(),
                                Some(&cls),
                                "__call__",
                                self.modules,
                            )
                        });
                    if let Some(k) = invoke_key
                        && let Some(callee_sum) = self.summaries.get(k)
                    {
                        let method_callee = Callee::Method {
                            receiver: op.clone(),
                            method: callee_sum.name.clone(),
                        };
                        let mctx = CallCtx {
                            dest,
                            callee: &method_callee,
                            args,
                            arg_names,
                            arg_vals: &arg_vals,
                            is_new: false,
                            span,
                        };
                        if !self.try_inline_call(k, &mctx, state) {
                            self.apply_workspace_summary(callee_sum, &mctx, state);
                        }
                        return;
                    }
                    if !args.is_empty()
                        && let Some(ctor_key) =
                            self.summaries
                                .resolve_ctor(self.module.file_id, &cls, self.modules)
                        && let Some(ctor_sum) = self.summaries.get(ctor_key)
                    {
                        let ctor_callee = Callee::Method {
                            receiver: op.clone(),
                            method: ctor_sum.name.clone(),
                        };
                        let cctx = CallCtx {
                            dest: None,
                            callee: &ctor_callee,
                            args,
                            arg_names,
                            arg_vals: &arg_vals,
                            is_new: true,
                            span,
                        };
                        if !self.try_inline_call(ctor_key, &cctx, state) {
                            self.apply_workspace_summary(ctor_sum, &cctx, state);
                        }
                    }
                }
                if let Some(d) = dest {
                    let _ = state
                        .mir
                        .write_place(&Place::Local(d), obj_val, span, self.module);
                }
                return;
            }
        }

        // Step A2: Check CWE-690 non-null args on ISO C / POSIX stdlib calls & OutputHttp channel.
        let ob_leaf = info.method_leaf.to_ascii_lowercase();
        for f in state
            .obligations
            .check_null_args(self.module.language, &ob_leaf, &call_ctx, state)
        {
            self.emit_obligation_finding(f, state);
        }
        if self.try_exec_output_channel_call(&info, &call_ctx, state) {
            self.observe_confidentiality_call(&info, &call_ctx, state);
            return;
        }

        if self.try_handle_os_resource_call(&info, &call_ctx, state) {
            if let Some(f) = state.obligations.observe_call(
                &ob_leaf,
                &call_ctx,
                (self.func, self.module),
                &state.mir,
            ) {
                self.emit_obligation_finding(f, state);
            }
            self.observe_confidentiality_call(&info, &call_ctx, state);
            return;
        }

        // Step B: Standard Language / ISO C / POSIX / Runtime Builtins.
        if self.try_exec_runtime_builtin(&info, &call_ctx, state) {
            if let Some(f) = state.obligations.observe_call(
                &ob_leaf,
                &call_ctx,
                (self.func, self.module),
                &state.mir,
            ) {
                self.emit_obligation_finding(f, state);
            }
            self.observe_confidentiality_call(&info, &call_ctx, state);
            return;
        }

        // Step B2: Monotonic InputHttp channel propagation (`req.getParameter`, `r.URL.Query().Get`).
        if self.try_exec_input_channel_call(&info, &call_ctx, state) {
            self.observe_confidentiality_call(&info, &call_ctx, state);
            return;
        }

        // Step C: Declarative Boundary Contracts (Sources, Sanitizers, Typestate, Direct, Sinks).
        self.exec_external_boundary_call(&info, &call_ctx, state);
        self.observe_confidentiality_call(&info, &call_ctx, state);
        if let Some(f) = state.obligations.observe_call(
            &ob_leaf,
            &call_ctx,
            (self.func, self.module),
            &state.mir,
        ) {
            self.emit_obligation_finding(f, state);
        }
    }

    pub(super) fn resolve_workspace_callee(
        &self,
        info: &ResolvedCalleeInfo,
        is_new: bool,
    ) -> Option<SymFnKey> {
        let name = info.resolve_name.as_deref()?;
        if is_new
            && let Some(cls) = info.recv_class_hint.as_deref()
            && let Some(k) = self
                .summaries
                .resolve_ctor(self.module.file_id, cls, self.modules)
        {
            return Some(k);
        }
        // When calling `recv.method(...)` on a receiver that is NOT `this`/`self`/`$this`/`super`
        // and has no resolved class hint, never accidentally resolve to an instance method of
        // the enclosing caller class (e.g. `dbf.parse(...)` inside `XmlBad.parse(...)`).
        let is_non_self_recv = info
            .recv_expr_lower
            .as_deref()
            .is_some_and(|r| !matches!(r, "this" | "self" | "$this" | "super" | "cls"));
        let caller_cls = if is_non_self_recv && info.recv_class_hint.is_none() {
            None
        } else {
            self.func.class_name.as_deref()
        };
        let resolved = self.summaries.resolve_call(
            self.module.file_id,
            caller_cls,
            info.recv_class_hint.as_deref(),
            name,
            self.modules,
        )?;
        // Reject self-class method match when receiver is a distinct non-self object with unknown class.
        if is_non_self_recv
            && info.recv_class_hint.is_none()
            && let Some(sum) = self.summaries.get(resolved)
            && sum.is_method
            && sum.class_name.is_some()
        {
            return None;
        }
        Some(resolved)
    }

    pub(super) fn apply_workspace_summary(
        &mut self,
        callee_sum: &MirFnSummary,
        call: &CallCtx<'_>,
        state: &mut ExecState,
    ) {
        let CallCtx {
            dest,
            callee,
            args,
            arg_vals,
            span,
            ..
        } = *call;
        let recv_region: Option<RegionId> = match callee {
            Callee::Method { receiver, .. } => {
                let (rv, fault) = self.eval_operand(receiver, state, span);
                if let Some(f) = fault {
                    self.emit_mem_fault(f, span, state);
                }
                rv.ptr.map(|p| p.region)
            }
            Callee::Direct(_)
                if (callee_sum.is_method || callee_sum.is_constructor)
                    && callee_sum.class_name == self.func.class_name =>
            {
                self.this_local
                    .and_then(|id| state.mir.locals.get(id.index()))
                    .and_then(|v| v.ptr.as_ref())
                    .map(|p| p.region)
            }
            _ => None,
        };

        // 1. Out-parameter writes (C++ `T&`, C `*out`, C# `ref`/`out`, PHP `&$x`).
        for ow in &callee_sum.out_param_writes {
            let eff_val = self.subst_value_effect(&ow.effect, arg_vals, recv_region, state, span);
            if let Some(arg_op) = args.get(ow.param_idx) {
                self.write_out_arg(arg_op, arg_vals.get(ow.param_idx), eff_val, state, span);
            }
        }
        for (param_idx, nr) in &callee_sum.out_param_num_ranges {
            if let Some(arg_op) = args.get(*param_idx) {
                let nv = num_range_to_val(nr);
                self.write_out_arg(arg_op, arg_vals.get(*param_idx), nv, state, span);
            }
        }

        // 2. Receiver object field writes (constructors & mutator methods).
        if let Some(rid) = recv_region {
            for fw in &callee_sum.this_field_writes {
                let fv = self.subst_value_effect(&fw.effect, arg_vals, recv_region, state, span);
                if rid.index() < state.mir.regions.len() {
                    if let Some(idx) = fw.index {
                        let indexed_key = format!("{}[{}]", fw.field, idx);
                        state.mir.regions[rid.index()].write_field(indexed_key, fv.clone());
                        // Also populate an indexed sub-region on `field` so `obj.field[idx]` reads cleanly.
                        let existing_sub = state.mir.regions[rid.index()]
                            .read_field(&fw.field)
                            .and_then(|v| v.ptr.as_ref())
                            .map(|p| p.region);
                        let sub_rid = existing_sub.or_else(|| {
                            let new_sub = state.mir.alloc_region(
                                AllocKind::Object,
                                1,
                                None,
                                None,
                                None,
                                span,
                            )?;
                            state.mir.regions[rid.index()].write_field(
                                fw.field.clone(),
                                MirVal::from_ptr(PtrVal::new(new_sub), MirType::Aggregate),
                            );
                            Some(new_sub)
                        });
                        if let Some(srid) = sub_rid {
                            let iv = NumInterval::exact(i128::from(idx), i64_type());
                            state.mir.regions[srid.index()].write_elem(&iv, fv);
                        }
                    } else {
                        state.mir.regions[rid.index()].write_field(fw.field.clone(), fv);
                    }
                }
            }
            for (field, nr) in &callee_sum.this_field_num_writes {
                if rid.index() < state.mir.regions.len() {
                    let nv = num_range_to_val(nr);
                    state.mir.regions[rid.index()].write_field(field.clone(), nv);
                }
            }
        }

        // 3. Global writes (`static` / module globals).
        for gw in &callee_sum.global_writes {
            let gv = self.subst_value_effect(&gw.effect, arg_vals, recv_region, state, span);
            state.mark_escaped(&gv);
            state.mir.globals.insert(gw.global_name.clone(), gv);
        }
        for (gname, nr) in &callee_sum.global_num_writes {
            let nv = num_range_to_val(nr);
            state.mir.globals.insert(gname.clone(), nv);
        }

        // 4. Parameter deallocations (`free` / `delete` wrappers — catches cross-file UAF & double-free!).
        for pf in &callee_sum.param_frees {
            if let Some(arg_v) = arg_vals.get(pf.param_idx) {
                let dk = alloc_kind_to_dealloc(pf.kind);
                if let Some(fault) = state.mir.free_region(arg_v, dk, span) {
                    if let Some(ptr) = &arg_v.ptr {
                        self.faulted_regions.insert(ptr.region);
                    }
                    self.emit_mem_fault_with_callee(fault, span, callee_sum, pf.span, state);
                } else if let Some(ptr) = &arg_v.ptr {
                    state.region_free_origin.insert(
                        ptr.region,
                        FreeOrigin {
                            file_id: callee_sum.key.file_id,
                            callee_span: pf.span,
                            call_span: span,
                        },
                    );
                }
            }
        }

        // 5. Sink triggers (`Param`, `Global`, `ThisField`) -> Unified Sink Verification Gate!
        for trig in &callee_sum.sink_triggers {
            let (cand_val, tmpl) = match trig {
                SinkTrigger::Param {
                    param_idx,
                    template,
                } => match arg_vals.get(*param_idx) {
                    Some(v) => (v.clone(), template),
                    None => continue,
                },
                SinkTrigger::Global {
                    global_name,
                    template,
                } => match state.mir.globals.get(global_name) {
                    Some(v) => (v.clone(), template),
                    None => continue,
                },
                SinkTrigger::ThisField { field, template } => {
                    let Some(rid) = recv_region else {
                        continue;
                    };
                    match self.read_object_field_key(rid, field, state) {
                        Some(v) => (v, template),
                        None => continue,
                    }
                }
            };
            if !self.global_guard_allows(callee_sum, tmpl.span, state, recv_region) {
                self.refuted_count += 1;
                continue;
            }

            let mut resolved_cand = cand_val.clone();
            resolved_cand.str_dom = state.mir.resolve_str_domain(&cand_val);
            let wrapped_val = wrap_val_with_template(&resolved_cand, tmpl);
            let hop_trace = self.build_callee_sink_trace(&resolved_cand, span, callee_sum, tmpl);
            self.verify_and_emit_injection_sink(
                &wrapped_val,
                SinkCheckSpec {
                    rule_id: tmpl.rule_id,
                    hazard_mask: tmpl.hazard_mask,
                    grammar: tmpl
                        .grammar
                        .or_else(|| rule_id_to_sink_grammar(tmpl.rule_id)),
                    recv_expr_lower: None,
                    span,
                    custom_trace: Some(hop_trace),
                },
                state,
            );
        }

        // 6. Bi-abductive parameter fault templates (`NullDeref`, `DivByZero`, `OobAccess`, `UninitRead`).
        for ft in &callee_sum.fault_templates {
            let fspan = match *ft {
                ParamFaultTemplate::NullDeref { span: s, .. }
                | ParamFaultTemplate::DivByZero { span: s, .. }
                | ParamFaultTemplate::OobAccess { span: s, .. }
                | ParamFaultTemplate::PtrIndexAccess { span: s, .. }
                | ParamFaultTemplate::UninitRead { span: s, .. } => s,
            };
            if !self.global_guard_allows(callee_sum, fspan, state, recv_region) {
                self.refuted_count += 1;
                continue;
            }
            match *ft {
                ParamFaultTemplate::NullDeref {
                    param_idx,
                    span: fspan,
                } => {
                    if let Some(av) = arg_vals.get(param_idx)
                        && (av.definitely_null || av.may_be_null)
                        && state.mir.is_fault_feasible(&[])
                    {
                        self.emit_finding(
                            RULE_NULL_DEREF,
                            span,
                            format!(
                                "Nullable pointer passed to `{}` which dereferences it without a null check.",
                                callee_sum.qualified_name
                            ),
                            "null argument reaches dereference in callee".to_string(),
                            true,
                            vec![
                                MirTraceStep {
                                    file_id: self.module.file_id,
                                    span,
                                    label: format!("nullable argument passed to `{}`", callee_sum.qualified_name),
                                },
                                MirTraceStep {
                                    file_id: callee_sum.key.file_id,
                                    span: fspan,
                                    label: format!("dereference inside `{}`", callee_sum.qualified_name),
                                },
                            ],
                        );
                    }
                }
                ParamFaultTemplate::DivByZero {
                    param_idx,
                    is_float,
                    span: fspan,
                } => {
                    if let Some(av) = arg_vals.get(param_idx) {
                        let may_zero = if is_float {
                            av.flt.as_ref().is_some_and(|f| {
                                f.val == Some(0.0) || (f.may_be_zero && f.external)
                            })
                        } else {
                            av.num.is_definitely_zero() || (av.num.may_be_zero() && av.num.external)
                        };
                        if may_zero && state.mir.is_fault_feasible(&[]) {
                            self.emit_finding(
                                RULE_DIV_BY_ZERO,
                                span,
                                format!(
                                    "Zero or unchecked external divisor passed to `{}`.",
                                    callee_sum.qualified_name
                                ),
                                "zero divisor reaches division in callee".to_string(),
                                true,
                                vec![
                                    MirTraceStep {
                                        file_id: self.module.file_id,
                                        span,
                                        label: format!(
                                            "divisor passed to `{}`",
                                            callee_sum.qualified_name
                                        ),
                                    },
                                    MirTraceStep {
                                        file_id: callee_sum.key.file_id,
                                        span: fspan,
                                        label: format!(
                                            "division inside `{}`",
                                            callee_sum.qualified_name
                                        ),
                                    },
                                ],
                            );
                        }
                    }
                }
                ParamFaultTemplate::OobAccess {
                    param_idx,
                    cap_elems,
                    is_write,
                    span: fspan,
                } => {
                    if let Some(av) = arg_vals.get(param_idx)
                        && ((av.num.is_known && (av.num.lo < 0 || av.num.hi >= cap_elems))
                            || (!av.num.is_known && av.num.external))
                        && state.mir.is_fault_feasible(&[])
                    {
                        let rule = if is_write {
                            RULE_BUFFER_OVERFLOW
                        } else {
                            RULE_OOB_READ
                        };
                        self.emit_finding(
                            rule,
                            span,
                            format!(
                                "Out-of-bounds index [{}, {}] passed to `{}` (capacity {cap_elems}).",
                                av.num.lo, av.num.hi, callee_sum.qualified_name
                            ),
                            format!("index exceeds capacity {cap_elems} in callee"),
                            true,
                            vec![
                                MirTraceStep {
                                    file_id: self.module.file_id,
                                    span,
                                    label: format!("index passed to `{}`", callee_sum.qualified_name),
                                },
                                MirTraceStep {
                                    file_id: callee_sum.key.file_id,
                                    span: fspan,
                                    label: format!("buffer access inside `{}`", callee_sum.qualified_name),
                                },
                            ],
                        );
                    }
                }
                ParamFaultTemplate::PtrIndexAccess {
                    param_idx,
                    index,
                    is_write,
                    span: fspan,
                } => {
                    if let Some(av) = arg_vals.get(param_idx)
                        && let Some(ptr) = &av.ptr
                        && let Some(reg) = state.mir.regions.get(ptr.region.index())
                        && let Some(cap) = reg.effective_cap_elems()
                        && cap.is_known
                        && (index < 0 || index >= cap.hi)
                        && state.mir.is_fault_feasible(&[])
                    {
                        let rule = if is_write {
                            RULE_BUFFER_OVERFLOW
                        } else {
                            RULE_OOB_READ
                        };
                        self.verified_count += 1;
                        self.emit_finding(
                            rule,
                            span,
                            format!(
                                "Buffer pointer passed to `{}` is accessed at out-of-bounds index {index} (capacity {}).",
                                callee_sum.qualified_name, cap.hi
                            ),
                            format!("index {index} >= capacity {}", cap.hi),
                            true,
                            vec![
                                MirTraceStep {
                                    file_id: self.module.file_id,
                                    span,
                                    label: format!(
                                        "buffer of capacity {} passed to `{}`",
                                        cap.hi, callee_sum.qualified_name
                                    ),
                                },
                                MirTraceStep {
                                    file_id: callee_sum.key.file_id,
                                    span: fspan,
                                    label: format!(
                                        "out-of-bounds access at index {index} inside `{}`",
                                        callee_sum.qualified_name
                                    ),
                                },
                            ],
                        );
                    }
                }
                ParamFaultTemplate::UninitRead {
                    param_idx,
                    span: fspan,
                } => {
                    if let Some(av) = arg_vals.get(param_idx)
                        && av.init == InitState::Uninit
                        && matches!(
                            av.ty,
                            MirType::Int { .. }
                                | MirType::Float { .. }
                                | MirType::Bool
                                | MirType::Ptr { .. }
                        )
                        && matches!(self.module.language, "c" | "cpp")
                        && state.mir.is_fault_feasible(&[])
                    {
                        self.emit_finding(
                            RULE_UNINIT_VAR,
                            span,
                            format!(
                                "Uninitialized value passed to `{}` which reads it.",
                                callee_sum.qualified_name
                            ),
                            "uninitialized argument read in callee".to_string(),
                            true,
                            vec![
                                MirTraceStep {
                                    file_id: self.module.file_id,
                                    span,
                                    label: format!(
                                        "uninitialized argument passed to `{}`",
                                        callee_sum.qualified_name
                                    ),
                                },
                                MirTraceStep {
                                    file_id: callee_sum.key.file_id,
                                    span: fspan,
                                    label: format!("read inside `{}`", callee_sum.qualified_name),
                                },
                            ],
                        );
                    }
                }
            }
        }

        // 6b. Inter-procedural numeric & float fault templates (`IntOverflow`, `NarrowingCast`, `DivByZero`, `AllocSize`).
        self.apply_numeric_fault_templates(callee_sum, arg_vals, recv_region, span, state);

        // 7. Return value substitution (including behavioral sanitizer masks & numeric ranges!).
        if let Some(d) = dest {
            let mut ret_eff = callee_sum.ret.clone();
            if let ValueEffect::ParamTransformed {
                param_idx,
                ref mut clear_hazards,
                ..
            } = ret_eff
                && let Some(&beh_mask) = callee_sum.behavioral_sanitizer_clear_mask.get(&param_idx)
            {
                *clear_hazards |= beh_mask;
            }
            let mut ret_val = self.subst_value_effect(&ret_eff, arg_vals, recv_region, state, span);
            if matches!(ret_eff, ValueEffect::Alloc { .. })
                && let Some(ptr) = &ret_val.ptr
            {
                state
                    .region_alloc_origin
                    .insert(ptr.region, (callee_sum.key.file_id, callee_sum.span));
            }
            if let Some(ref nr) = callee_sum.ret_num_range
                && ret_val.ptr.is_none()
            {
                let already_tighter = ret_val.num.is_known
                    && ret_val.num.lo >= nr.lo
                    && ret_val.num.hi <= nr.hi
                    && ret_val.ty == nr.ty
                    && ret_val.flt.is_some() == nr.ty.is_float();
                if already_tighter {
                    ret_val.num.external |= nr.external;
                    if let Some(ref mut flt) = ret_val.flt {
                        flt.external |= nr.external;
                    }
                    ret_val.str_dom = StrDomain::numeric_clean();
                } else {
                    let sym = ret_val.num.sym.take();
                    let mut nv = num_range_to_val(nr);
                    nv.num.sym = sym;
                    ret_val = nv;
                }
            }
            if ret_val.ty == MirType::Unknown && callee_sum.ret_ty != MirType::Unknown {
                ret_val.ty = callee_sum.ret_ty.clone();
            }
            if ret_val.num.sym.is_none() {
                ret_val.num.sym = Some(format!("local_{}", d.0));
            }
            let _ = state
                .mir
                .write_place(&Place::Local(d), ret_val, span, self.module);
        }
    }

    /// Evaluates a callee's mutable global or receiver-field control-flag guard (`sink_guards`).
    ///
    /// Returns `false` iff the guard flag's concrete truthiness is KNOWN in caller `state`
    /// and contradicts `expected_truthy`; returns `true` when satisfied, unknown, or unguarded.
    pub(super) fn global_guard_allows(
        &self,
        callee_sum: &MirFnSummary,
        callee_span: (u32, u32),
        state: &ExecState,
        recv_region: Option<RegionId>,
    ) -> bool {
        let Some((flag_name, expected_truthy)) = callee_sum.sink_guards.get(&callee_span) else {
            return true;
        };
        let flag_val = state.mir.globals.get(flag_name).cloned().or_else(|| {
            recv_region.and_then(|rid| self.read_object_field_key(rid, flag_name, state))
        });
        if let Some(ref v) = flag_val
            && let Some(actual) = known_val_truthiness(v)
        {
            return actual == *expected_truthy;
        }
        true
    }

    pub(super) fn write_out_arg(
        &self,
        arg_op: &Operand,
        arg_val: Option<&MirVal>,
        new_val: MirVal,
        state: &mut ExecState,
        span: (u32, u32),
    ) {
        // Case 1: `&var` or buffer pointer passed as out-param -> sync back through `addr_aliases` & region!
        if let Some(av) = arg_val
            && let Some(ptr) = &av.ptr
        {
            if let Some(aliased) = state.addr_aliases.get(&ptr.region).cloned() {
                let _ = self.write_place_exec(&aliased, new_val.clone(), span, state);
            }
            if ptr.region.index() < state.mir.regions.len() {
                if new_val.str_dom.is_tainted() || new_val.str_dom.exact_lit.is_some() {
                    let is_append = ptr.offset_elems.exact_val() != Some(0);
                    state
                        .mir
                        .taint_region_str(ptr.region, new_val.str_dom.clone(), is_append);
                }
                state.mir.regions[ptr.region.index()].init = InitState::Init;
                state.mir.regions[ptr.region.index()].write_elem(&ptr.offset_elems, new_val);
                return;
            }
        }
        // Case 2: C++ `T&` / C# `ref`/`out` / PHP `&$x` passed directly as `Copy(place)`.
        if let Operand::Copy(place) = arg_op {
            let _ = self.write_place_exec(place, new_val, span, state);
        }
    }

    pub(super) fn subst_value_effect(
        &self,
        eff: &ValueEffect,
        arg_vals: &[MirVal],
        recv_region: Option<RegionId>,
        state: &mut ExecState,
        span: (u32, u32),
    ) -> MirVal {
        match eff {
            ValueEffect::Unknown => MirVal::unknown(MirType::Unknown),
            ValueEffect::ConstInt(v, ty) => MirVal::from_int(*v, ty.clone()),
            ValueEffect::ConstBool(b) => MirVal::from_bool(*b),
            ValueEffect::ConstStr(s) => MirVal::from_string(s.clone()),
            ValueEffect::Null => MirVal::null(MirType::Ptr { elem_bits: None }),
            ValueEffect::Tainted {
                source_bits,
                hazards,
                charset,
            } => {
                let mut v = MirVal::tainted_str(*source_bits, *hazards, None, Some(span));
                v.str_dom.intersect_charset(*charset);
                v.num.external = true;
                v
            }
            ValueEffect::Alloc {
                kind,
                elem_bytes,
                cap_elems,
                cap_param,
                class_name,
            } => {
                let eb = (*elem_bytes).max(1);
                let cap_iv = if let Some(c) = *cap_elems {
                    Some(NumInterval::exact(c, u64_type()))
                } else if let Some((p, scale)) = *cap_param {
                    arg_vals.get(p).and_then(|av| {
                        av.num.is_known.then(|| {
                            NumInterval::range(
                                av.num.lo.saturating_mul(i128::from(scale)),
                                av.num.hi.saturating_mul(i128::from(scale)),
                                u64_type(),
                                av.num.external,
                            )
                        })
                    })
                } else {
                    None
                };
                let cap_bytes = cap_iv.as_ref().map(|c| {
                    NumInterval::range(
                        c.lo.saturating_mul(i128::from(eb)),
                        c.hi.saturating_mul(i128::from(eb)),
                        u64_type(),
                        c.external,
                    )
                });
                let rid =
                    state
                        .mir
                        .alloc_region(*kind, eb, cap_iv, cap_bytes, class_name.clone(), span);
                if let Some(rid) = rid {
                    let ty = if *kind == AllocKind::Object {
                        MirType::Aggregate
                    } else {
                        MirType::Ptr {
                            elem_bits: u8::try_from(eb * 8).ok(),
                        }
                    };
                    MirVal::from_ptr(PtrVal::new(rid), ty)
                } else {
                    MirVal::unknown(MirType::Ptr { elem_bits: None })
                }
            }
            ValueEffect::Param(i) => arg_vals
                .get(*i)
                .cloned()
                .unwrap_or_else(|| MirVal::unknown(MirType::Unknown)),
            ValueEffect::DerefParam(i) => {
                if let Some(av) = arg_vals.get(*i) {
                    if let Some(ptr) = &av.ptr
                        && let Some(reg) = state.mir.regions.get(ptr.region.index())
                        && let Some(elem) = reg.read_elem(&ptr.offset_elems)
                    {
                        return elem;
                    }
                    return av.clone();
                }
                MirVal::unknown(MirType::Unknown)
            }
            ValueEffect::ParamTransformed {
                param_idx,
                clear_hazards,
                charset,
                prefix,
                suffix,
                numeric_cast,
            } => {
                let mut base = arg_vals
                    .get(*param_idx)
                    .cloned()
                    .unwrap_or_else(|| MirVal::unknown(MirType::Unknown));
                if let Some(nc) = numeric_cast {
                    let (casted, _) = base.cast_to(nc.clone());
                    base = casted;
                    base.str_dom = StrDomain::numeric_clean();
                    return base;
                }
                if let Some(cs) = *charset {
                    base.str_dom.intersect_charset(cs);
                    if cs == MapleCharSet128::after_sql_escape() {
                        base.str_dom.backslash_escaped_quotes = true;
                    }
                }
                if *clear_hazards != 0 {
                    base.str_dom.hazards &= !clear_hazards;
                    for piece in &mut base.str_dom.pieces {
                        if let StrPiece::Hole { hazards, .. } = piece {
                            *hazards &= !clear_hazards;
                        }
                    }
                }
                if !prefix.is_empty() || !suffix.is_empty() {
                    let mut parts = Vec::new();
                    if !prefix.is_empty() {
                        parts.push(StrDomain::constant(prefix.clone()));
                    }
                    parts.push(base.str_dom);
                    if !suffix.is_empty() {
                        parts.push(StrDomain::constant(suffix.clone()));
                    }
                    base.str_dom = StrDomain::concat(&parts);
                }
                base
            }
            ValueEffect::GlobalRead(gname) => state
                .mir
                .globals
                .get(gname)
                .cloned()
                .unwrap_or_else(|| MirVal::unknown(MirType::Unknown)),
            ValueEffect::ThisFieldRead(fkey) => {
                if let Some(rid) = recv_region
                    && let Some(v) = self.read_object_field_key(rid, fkey, state)
                {
                    return v;
                }
                MirVal::unknown(MirType::Unknown)
            }
            ValueEffect::ThisFieldTemplate {
                field,
                prefix,
                suffix,
            } => {
                let mut base = recv_region
                    .and_then(|rid| self.read_object_field_key(rid, field, state))
                    .unwrap_or_else(|| MirVal::unknown(MirType::Str));
                if !prefix.is_empty() || !suffix.is_empty() {
                    let mut parts = Vec::new();
                    if !prefix.is_empty() {
                        parts.push(StrDomain::constant(prefix.clone()));
                    }
                    parts.push(base.str_dom);
                    if !suffix.is_empty() {
                        parts.push(StrDomain::constant(suffix.clone()));
                    }
                    base.str_dom = StrDomain::concat(&parts);
                }
                base
            }
        }
    }

    pub(super) fn read_object_field_key(
        &self,
        rid: RegionId,
        fkey: &str,
        state: &ExecState,
    ) -> Option<MirVal> {
        let reg = state.mir.regions.get(rid.index())?;
        if let Some(v) = reg.read_field(fkey) {
            return Some(v.clone());
        }
        // Handle indexed field keys like `"input[1]"`.
        if let Some((base_field, idx_str)) = fkey.split_once('[')
            && let Some(idx_clean) = idx_str.strip_suffix(']')
            && let Ok(idx) = idx_clean.parse::<i64>()
            && let Some(sub_val) = reg.read_field(base_field)
            && let Some(ptr) = &sub_val.ptr
            && let Some(sub_reg) = state.mir.regions.get(ptr.region.index())
            && let Some(elem) = sub_reg.read_elem(&NumInterval::exact(i128::from(idx), i64_type()))
        {
            return Some(elem);
        }
        None
    }

    pub(super) fn effect_to_val(
        &self,
        eff: &ValueEffect,
        mir: &mut MirState,
        span: (u32, u32),
    ) -> MirVal {
        match eff {
            ValueEffect::ConstInt(v, ty) => MirVal::from_int(*v, ty.clone()),
            ValueEffect::ConstBool(b) => MirVal::from_bool(*b),
            ValueEffect::ConstStr(s) => MirVal::from_string(s.clone()),
            ValueEffect::Null => MirVal::null(MirType::Ptr { elem_bits: None }),
            ValueEffect::Tainted {
                source_bits,
                hazards,
                charset,
            } => {
                let mut v = MirVal::tainted_str(*source_bits, *hazards, None, Some(span));
                v.str_dom.intersect_charset(*charset);
                v.num.external = true;
                v
            }
            ValueEffect::Alloc {
                kind,
                elem_bytes,
                cap_elems,
                class_name,
                ..
            } => {
                let eb = (*elem_bytes).max(1);
                let cap = cap_elems.map(|c| NumInterval::exact(c, u64_type()));
                let cap_b = cap_elems.map(|c| NumInterval::exact(c * i128::from(eb), u64_type()));
                if let Some(rid) = mir.alloc_region(*kind, eb, cap, cap_b, class_name.clone(), span)
                {
                    MirVal::from_ptr(PtrVal::new(rid), MirType::Aggregate)
                } else {
                    MirVal::unknown(MirType::Unknown)
                }
            }
            _ => MirVal::unknown(MirType::Unknown),
        }
    }

    pub(super) fn inspect_callee(
        &self,
        callee: &Callee,
        state: &ExecState,
        span: (u32, u32),
    ) -> ResolvedCalleeInfo {
        match callee {
            Callee::Direct(name) => {
                if let Some(loc) = self.func.locals.iter().find(|l| l.name == *name)
                    && let Some(target) = state
                        .mir
                        .locals
                        .get(loc.id.index())
                        .and_then(|v| v.fn_ref.as_ref())
                {
                    let (_, leaf) = split_qualified(target);
                    return ResolvedCalleeInfo {
                        full_callee: target.clone(),
                        method_leaf: leaf.to_string(),
                        recv_expr_lower: None,
                        recv_type_lower: None,
                        recv_class_hint: None,
                        recv_raw_class: None,
                        resolve_name: Some(target.clone()),
                    };
                }
                let (_, leaf) = split_qualified(name);
                ResolvedCalleeInfo {
                    full_callee: name.clone(),
                    method_leaf: leaf.to_string(),
                    recv_expr_lower: None,
                    recv_type_lower: None,
                    recv_class_hint: None,
                    recv_raw_class: None,
                    resolve_name: Some(name.clone()),
                }
            }
            Callee::Method { receiver, method } => {
                let recv_path = self.operand_expr_path(receiver);
                let (rv, _) = self.eval_operand(receiver, state, span);
                let recv_raw_cls = rv
                    .ptr
                    .as_ref()
                    .and_then(|p| state.region_raw_class.get(&p.region).cloned());
                let recv_cls = rv
                    .ptr
                    .as_ref()
                    .and_then(|p| state.mir.regions.get(p.region.index()))
                    .and_then(|r| r.class_name.clone())
                    .or_else(|| {
                        if let Operand::Copy(Place::Local(lid)) = receiver {
                            self.func
                                .locals
                                .get(lid.index())
                                .and_then(|l| l.type_name.as_deref())
                                .map(simple_type_name)
                                .filter(|s| !s.is_empty())
                                .map(String::from)
                        } else {
                            None
                        }
                    });
                let is_temp_recv = recv_path.as_deref().is_some_and(|p| p.starts_with("_t"));
                let full_callee = if !is_temp_recv && let Some(ref p) = recv_path {
                    format!("{p}.{method}")
                } else if let Some(ref raw) = recv_raw_cls {
                    format!("{raw}.{method}")
                } else if let Some(ref c) = recv_cls {
                    format!("{c}.{method}")
                } else if let Some(ref p) = recv_path {
                    format!("{p}.{method}")
                } else {
                    method.clone()
                };
                ResolvedCalleeInfo {
                    full_callee,
                    method_leaf: method.clone(),
                    recv_expr_lower: recv_path.map(|s| s.to_ascii_lowercase()),
                    recv_type_lower: recv_cls.as_ref().map(|s| s.to_ascii_lowercase()),
                    recv_class_hint: recv_cls,
                    recv_raw_class: recv_raw_cls,
                    resolve_name: Some(method.clone()),
                }
            }
            Callee::Indirect(op) => {
                let (v, _) = self.eval_operand(op, state, span);
                if let Some(ref target) = v.fn_ref {
                    let (_, leaf) = split_qualified(target);
                    ResolvedCalleeInfo {
                        full_callee: target.clone(),
                        method_leaf: leaf.to_string(),
                        recv_expr_lower: None,
                        recv_type_lower: None,
                        recv_class_hint: None,
                        recv_raw_class: None,
                        resolve_name: Some(target.clone()),
                    }
                } else {
                    ResolvedCalleeInfo {
                        full_callee: String::new(),
                        method_leaf: String::new(),
                        recv_expr_lower: None,
                        recv_type_lower: None,
                        recv_class_hint: None,
                        recv_raw_class: None,
                        resolve_name: None,
                    }
                }
            }
        }
    }

    pub(super) fn operand_expr_path(&self, op: &Operand) -> Option<String> {
        match op {
            Operand::Copy(place) => self.place_expr_path(place),
            Operand::ConstStr(s) => Some(s.clone()),
            _ => None,
        }
    }

    pub(super) fn place_expr_path(&self, place: &Place) -> Option<String> {
        match place {
            Place::Local(loc) => self.func.locals.get(loc.index()).map(|l| l.name.clone()),
            Place::Global(gid) => self.module.globals.get(gid.index()).map(|g| g.name.clone()),
            Place::Field { base, field } => {
                let b = self.place_expr_path(base)?;
                Some(format!("{b}.{field}"))
            }
            Place::Index { base, .. } | Place::Deref(base) | Place::UnionAlias(base) => {
                self.place_expr_path(base)
            }
        }
    }

    pub(super) fn place_class_hint(&self, place: &Place, state: &ExecState) -> Option<String> {
        let (v, _) = self.read_place_exec(place, state, (0, 0));
        v.ptr
            .as_ref()
            .and_then(|p| state.mir.regions.get(p.region.index()))
            .and_then(|r| r.class_name.clone())
    }

    pub(super) fn store_target_leaf_name(&self, place: &Place) -> Option<String> {
        match place {
            Place::Local(id) => self.func.locals.get(id.index()).map(|l| l.name.clone()),
            Place::Global(gid) => self.module.globals.get(gid.index()).map(|g| g.name.clone()),
            Place::Field { field, .. } => Some(field.clone()),
            _ => None,
        }
    }
}

/// Extracts a known concrete boolean truthiness from `v`, or `None` when symbolic/unknown.
fn known_val_truthiness(v: &MirVal) -> Option<bool> {
    if let Some(n) = v.num.exact_val() {
        return Some(n != 0);
    }
    if v.num.is_known && (v.num.lo > 0 || v.num.hi < 0) {
        return Some(true);
    }
    if v.definitely_null {
        return Some(false);
    }
    None
}

/// Materializes a Stage A3 [`NumRangeEffect`] into a concrete numeric-clean [`MirVal`]
/// carrying exact integer [`NumInterval`] or floating-point [`FloatState`] bounds.
fn num_range_to_val(nr: &NumRangeEffect) -> MirVal {
    if nr.ty.is_float() {
        let mut flt = if nr.lo == i128::MIN || nr.hi == i128::MAX {
            FloatState::top(nr.external)
        } else if nr.lo == nr.hi {
            let mut f = FloatState::exact(nr.lo as f64);
            f.external = nr.external;
            f
        } else {
            FloatState::range(nr.lo as f64, nr.hi as f64, nr.external)
        };
        flt.may_be_zero = nr.may_be_zero;
        let mut v = MirVal::unknown(nr.ty.clone());
        v.flt = Some(flt);
        v.num.external = nr.external;
        v.str_dom = StrDomain::numeric_clean();
        v
    } else {
        let mut v = MirVal::unknown(nr.ty.clone());
        v.num = NumInterval::range(nr.lo, nr.hi, nr.ty.clone(), nr.external);
        v.str_dom = StrDomain::numeric_clean();
        v
    }
}
