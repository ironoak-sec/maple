//! Inter-procedural callee summary composition, global control-flag guard evaluation,
//! and value/numeric-range substitution for [`FnExtractor`].

use crate::ir::{AllocKind, Callee, LocalId, Operand};

use super::compose::simple_type_name;
use super::env::AbsEnv;
use super::extract::FnExtractor;
use super::extract_calls::CallSite;
use super::helpers::{
    apply_transform_to_effect, effect_param_idx, lookup_class_field_init, lookup_obj_field,
};
use super::{
    MirFnSummary, NumRangeEffect, NumericFaultTemplate, ParamFaultTemplate, SinkTrigger,
    ValueEffect,
};

enum GuardStatus {
    Unguarded,
    Satisfied,
    Contradicted,
    Pending(String, bool),
}

impl<'a> FnExtractor<'a> {
    fn eval_callee_guard_status(
        &self,
        callee_sum: &MirFnSummary,
        callee_span: (u32, u32),
        recv_obj: Option<u32>,
        env: &AbsEnv,
    ) -> GuardStatus {
        let Some((flag_name, expected)) = callee_sum.sink_guards.get(&callee_span) else {
            return GuardStatus::Unguarded;
        };
        let known_eff =
            env.local_globals.get(flag_name).cloned().or_else(|| {
                recv_obj.and_then(|oid| lookup_obj_field(&env.obj_fields, oid, flag_name))
            });
        if let Some(eff) = known_eff {
            let actual = match eff {
                ValueEffect::ConstBool(b) => Some(b),
                ValueEffect::ConstInt(n, _) => Some(n != 0),
                _ => None,
            };
            if let Some(act) = actual {
                return if act == *expected {
                    GuardStatus::Satisfied
                } else {
                    GuardStatus::Contradicted
                };
            }
        }
        GuardStatus::Pending(flag_name.clone(), *expected)
    }

    pub(super) fn compose_callee_summary(
        &mut self,
        callee_sum: &MirFnSummary,
        dest: Option<LocalId>,
        site: &CallSite<'_>,
        env: &mut AbsEnv,
    ) {
        let callee = site.callee;
        let args = site.args;
        let arg_effects = site.arg_effects;
        let span = site.span;
        let recv_obj = match callee {
            Callee::Method { receiver, .. } => self.operand_obj_id(receiver, env),
            Callee::Direct(_)
                if self.this_local.is_some() && callee_sum.class_name == self.func.class_name =>
            {
                Some(0)
            }
            _ => None,
        };
        let recv_is_this = recv_obj == Some(0);

        // 1. Out-parameter writes (`C++ T&`, `C *out`, `C# out/ref`, `PHP &$x`, buffer writers).
        for ow in &callee_sum.out_param_writes {
            let eff = self.subst_effect(&ow.effect, arg_effects, recv_obj, env);
            if let Some(arg_op) = args.get(ow.param_idx) {
                self.apply_buffer_write(arg_op, eff, env, span);
            }
        }
        for (p_idx, nr) in &callee_sum.out_param_num_ranges {
            if let Some(arg_op) = args.get(*p_idx) {
                self.apply_out_arg_num_write(arg_op, nr.clone(), env);
            }
        }

        // 2. Receiver field writes (`__construct` / setter methods).
        if let Some(oid) = recv_obj {
            for fw in &callee_sum.this_field_writes {
                let eff = self.subst_effect(&fw.effect, arg_effects, recv_obj, env);
                env.obj_fields
                    .insert((oid, fw.field.clone(), fw.index), eff.clone());
                if recv_is_this {
                    self.record_this_field_write(fw.field.clone(), fw.index, eff, span);
                }
            }
            for (field, nr) in &callee_sum.this_field_num_writes {
                env.obj_field_num_ranges
                    .insert((oid, field.clone(), None), nr.clone());
                if recv_is_this {
                    self.record_this_field_num_write(field.clone(), nr.clone());
                }
            }
        }

        // 3. Global writes (`static` / module globals).
        for gw in &callee_sum.global_writes {
            let eff = self.subst_effect(&gw.effect, arg_effects, recv_obj, env);
            env.local_globals
                .insert(gw.global_name.clone(), eff.clone());
            self.record_global_write(gw.global_name.clone(), eff, span);
        }
        for (gname, nr) in &callee_sum.global_num_writes {
            env.local_global_num_ranges
                .insert(gname.clone(), nr.clone());
            self.record_global_num_write(gname.clone(), nr.clone());
        }

        // 4. Parameter deallocations (`free` / `delete` wrappers).
        for pf in &callee_sum.param_frees {
            if let Some(arg_eff) = arg_effects.get(pf.param_idx)
                && let Some(caller_p) = effect_param_idx(arg_eff)
            {
                self.record_param_free(caller_p, pf.kind, span);
            }
        }

        // 5. Sink triggers (param, global, and `this.<field>`), respecting mutable global guards.
        for trig in &callee_sum.sink_triggers {
            let callee_span = match trig {
                SinkTrigger::Param { template, .. }
                | SinkTrigger::Global { template, .. }
                | SinkTrigger::ThisField { template, .. } => template.span,
            };
            let guard = self.eval_callee_guard_status(callee_sum, callee_span, recv_obj, env);
            if matches!(guard, GuardStatus::Contradicted) {
                continue;
            }
            let before_len = self.sink_triggers.len();
            match trig {
                SinkTrigger::Param {
                    param_idx,
                    template,
                } => {
                    if let Some(arg_eff) = arg_effects.get(*param_idx) {
                        self.record_sink_from_effect(arg_eff, template, env, span);
                    }
                }
                SinkTrigger::Global {
                    global_name,
                    template,
                } => {
                    if let Some(local_eff) = env.local_globals.get(global_name).cloned() {
                        self.record_sink_from_effect(&local_eff, template, env, span);
                    } else {
                        self.push_sink_trigger(
                            SinkTrigger::Global {
                                global_name: global_name.clone(),
                                template: template.clone(),
                            },
                            env,
                        );
                    }
                }
                SinkTrigger::ThisField { field, template } => {
                    if let Some(oid) = recv_obj {
                        if let Some(field_eff) = lookup_obj_field(&env.obj_fields, oid, field) {
                            self.record_sink_from_effect(&field_eff, template, env, span);
                        } else if recv_is_this {
                            self.push_sink_trigger(
                                SinkTrigger::ThisField {
                                    field: field.clone(),
                                    template: template.clone(),
                                },
                                env,
                            );
                        }
                    }
                }
            }
            if self.sink_triggers.len() > before_len
                && let GuardStatus::Pending(gname, expected) = guard
            {
                self.sink_guards.entry(span).or_insert((gname, expected));
            }
        }

        // 6. Parameter fault templates.
        for ft in &callee_sum.fault_templates {
            let (callee_p, fspan) = match *ft {
                ParamFaultTemplate::NullDeref { param_idx, span }
                | ParamFaultTemplate::DivByZero {
                    param_idx, span, ..
                }
                | ParamFaultTemplate::OobAccess {
                    param_idx, span, ..
                }
                | ParamFaultTemplate::PtrIndexAccess {
                    param_idx, span, ..
                }
                | ParamFaultTemplate::UninitRead { param_idx, span } => (param_idx, span),
            };
            let guard = self.eval_callee_guard_status(callee_sum, fspan, recv_obj, env);
            if matches!(guard, GuardStatus::Contradicted) {
                continue;
            }
            if let Some(arg_eff) = arg_effects.get(callee_p)
                && let Some(caller_p) = effect_param_idx(arg_eff)
            {
                let lifted = match *ft {
                    ParamFaultTemplate::NullDeref { .. } => {
                        if env.null_checked_params.contains(&caller_p) {
                            continue;
                        }
                        ParamFaultTemplate::NullDeref {
                            param_idx: caller_p,
                            span,
                        }
                    }
                    ParamFaultTemplate::DivByZero { is_float, .. } => {
                        if env.null_checked_params.contains(&caller_p) {
                            continue;
                        }
                        ParamFaultTemplate::DivByZero {
                            param_idx: caller_p,
                            is_float,
                            span,
                        }
                    }
                    ParamFaultTemplate::OobAccess {
                        cap_elems,
                        is_write,
                        ..
                    } => ParamFaultTemplate::OobAccess {
                        param_idx: caller_p,
                        cap_elems,
                        is_write,
                        span,
                    },
                    ParamFaultTemplate::PtrIndexAccess {
                        index, is_write, ..
                    } => ParamFaultTemplate::PtrIndexAccess {
                        param_idx: caller_p,
                        index,
                        is_write,
                        span,
                    },
                    ParamFaultTemplate::UninitRead { .. } => ParamFaultTemplate::UninitRead {
                        param_idx: caller_p,
                        span,
                    },
                };
                self.push_fault_template(lifted, env);
                if let GuardStatus::Pending(gname, expected) = guard {
                    self.sink_guards.entry(span).or_insert((gname, expected));
                }
            }
        }

        // 7. Numeric fault templates (overflow, narrowing cast, global/field div-by-zero, alloc size).
        for nft in &callee_sum.numeric_fault_templates {
            let guard = self.eval_callee_guard_status(callee_sum, nft.span(), recv_obj, env);
            if matches!(guard, GuardStatus::Contradicted) {
                continue;
            }
            if let Some(lifted) =
                self.lift_numeric_fault_template(nft, arg_effects, recv_is_this, env, span)
            {
                self.push_numeric_fault_template(lifted, env);
                if let GuardStatus::Pending(gname, expected) = guard {
                    self.sink_guards.entry(span).or_insert((gname, expected));
                }
            }
        }

        // 8. Return value & numeric range substitution (including behavioral sanitizer masks).
        let mut ret_template = callee_sum.ret.clone();
        if let ValueEffect::ParamTransformed {
            param_idx,
            ref mut clear_hazards,
            ..
        } = ret_template
            && let Some(&beh_mask) = callee_sum.behavioral_sanitizer_clear_mask.get(&param_idx)
        {
            *clear_hazards |= beh_mask;
        }
        let ret_eff = self.subst_effect(&ret_template, arg_effects, recv_obj, env);
        let ret_nr = self.subst_return_num_range(callee_sum, args, recv_obj, env);

        if let Some(d) = dest {
            if let ValueEffect::Alloc {
                kind: AllocKind::Object,
                ref class_name,
                ..
            } = ret_eff
            {
                let oid = self.alloc_obj_id();
                env.local_objs.insert(d, oid);
                if let Some(cls) = class_name {
                    env.obj_class.insert(oid, simple_type_name(cls).to_string());
                }
            }
            if let Some(nr) = ret_nr {
                env.local_num_ranges.insert(d, nr);
            }
            if d.index() < env.locals.len() {
                env.locals[d.index()] = ret_eff;
            }
        }
    }

    fn subst_return_num_range(
        &self,
        callee_sum: &MirFnSummary,
        args: &[Operand],
        recv_obj: Option<u32>,
        env: &AbsEnv,
    ) -> Option<NumRangeEffect> {
        if let Some(ref nr) = callee_sum.ret_num_range {
            return Some(nr.clone());
        }
        match &callee_sum.ret {
            ValueEffect::Param(i) | ValueEffect::DerefParam(i) => args
                .get(*i)
                .and_then(|op| self.eval_operand_num_range(op, env)),
            ValueEffect::GlobalRead(gname) => env.local_global_num_ranges.get(gname).cloned(),
            ValueEffect::ThisFieldRead(fkey) => recv_obj.and_then(|oid| {
                env.obj_field_num_ranges
                    .get(&(oid, fkey.clone(), None))
                    .cloned()
            }),
            _ => None,
        }
    }

    fn lift_numeric_fault_template(
        &self,
        nft: &NumericFaultTemplate,
        arg_effects: &[ValueEffect],
        recv_is_this: bool,
        env: &AbsEnv,
        span: (u32, u32),
    ) -> Option<NumericFaultTemplate> {
        match nft {
            NumericFaultTemplate::IntOverflow {
                param_idx,
                op,
                rhs_const,
                ty,
                ..
            } => {
                let arg_eff = arg_effects.get(*param_idx)?;
                match arg_eff {
                    ValueEffect::Param(cp) | ValueEffect::DerefParam(cp) => {
                        Some(NumericFaultTemplate::IntOverflow {
                            param_idx: *cp,
                            op: *op,
                            rhs_const: *rhs_const,
                            ty: ty.clone(),
                            span,
                        })
                    }
                    ValueEffect::GlobalRead(g) => Some(NumericFaultTemplate::GlobalIntOverflow {
                        global_name: g.clone(),
                        op: *op,
                        rhs_const: *rhs_const,
                        ty: ty.clone(),
                        span,
                    }),
                    ValueEffect::ThisFieldRead(f) => Some(NumericFaultTemplate::FieldIntOverflow {
                        field: f.clone(),
                        op: *op,
                        rhs_const: *rhs_const,
                        ty: ty.clone(),
                        span,
                    }),
                    _ => None,
                }
            }
            NumericFaultTemplate::NarrowingCast {
                param_idx, dst_ty, ..
            } => {
                let arg_eff = arg_effects.get(*param_idx)?;
                match arg_eff {
                    ValueEffect::Param(cp) | ValueEffect::DerefParam(cp) => {
                        Some(NumericFaultTemplate::NarrowingCast {
                            param_idx: *cp,
                            dst_ty: dst_ty.clone(),
                            span,
                        })
                    }
                    ValueEffect::GlobalRead(g) => Some(NumericFaultTemplate::GlobalNarrowingCast {
                        global_name: g.clone(),
                        dst_ty: dst_ty.clone(),
                        span,
                    }),
                    ValueEffect::ThisFieldRead(f) => {
                        Some(NumericFaultTemplate::FieldNarrowingCast {
                            field: f.clone(),
                            dst_ty: dst_ty.clone(),
                            span,
                        })
                    }
                    _ => None,
                }
            }
            NumericFaultTemplate::AllocSize { param_idx, .. } => {
                let arg_eff = arg_effects.get(*param_idx)?;
                match arg_eff {
                    ValueEffect::Param(cp) | ValueEffect::DerefParam(cp) => {
                        Some(NumericFaultTemplate::AllocSize {
                            param_idx: *cp,
                            span,
                        })
                    }
                    ValueEffect::GlobalRead(g) => Some(NumericFaultTemplate::GlobalAllocSize {
                        global_name: g.clone(),
                        span,
                    }),
                    ValueEffect::ThisFieldRead(f) => Some(NumericFaultTemplate::FieldAllocSize {
                        field: f.clone(),
                        span,
                    }),
                    _ => None,
                }
            }
            NumericFaultTemplate::GlobalIntOverflow {
                global_name,
                op,
                rhs_const,
                ty,
                ..
            } => (!env.local_globals.contains_key(global_name)).then(|| {
                NumericFaultTemplate::GlobalIntOverflow {
                    global_name: global_name.clone(),
                    op: *op,
                    rhs_const: *rhs_const,
                    ty: ty.clone(),
                    span,
                }
            }),
            NumericFaultTemplate::GlobalNarrowingCast {
                global_name,
                dst_ty,
                ..
            } => (!env.local_globals.contains_key(global_name)).then(|| {
                NumericFaultTemplate::GlobalNarrowingCast {
                    global_name: global_name.clone(),
                    dst_ty: dst_ty.clone(),
                    span,
                }
            }),
            NumericFaultTemplate::GlobalDivByZero {
                global_name,
                is_float,
                ..
            } => (!env.local_globals.contains_key(global_name)
                && !env.zero_checked_globals.contains(global_name))
            .then(|| NumericFaultTemplate::GlobalDivByZero {
                global_name: global_name.clone(),
                is_float: *is_float,
                span,
            }),
            NumericFaultTemplate::GlobalAllocSize { global_name, .. } => (!env
                .local_globals
                .contains_key(global_name))
            .then(|| NumericFaultTemplate::GlobalAllocSize {
                global_name: global_name.clone(),
                span,
            }),
            NumericFaultTemplate::FieldIntOverflow {
                field,
                op,
                rhs_const,
                ty,
                ..
            } => recv_is_this.then(|| NumericFaultTemplate::FieldIntOverflow {
                field: field.clone(),
                op: *op,
                rhs_const: *rhs_const,
                ty: ty.clone(),
                span,
            }),
            NumericFaultTemplate::FieldNarrowingCast { field, dst_ty, .. } => {
                recv_is_this.then(|| NumericFaultTemplate::FieldNarrowingCast {
                    field: field.clone(),
                    dst_ty: dst_ty.clone(),
                    span,
                })
            }
            NumericFaultTemplate::FieldDivByZero {
                field, is_float, ..
            } => (recv_is_this && !env.zero_checked_fields.contains(field)).then(|| {
                NumericFaultTemplate::FieldDivByZero {
                    field: field.clone(),
                    is_float: *is_float,
                    span,
                }
            }),
            NumericFaultTemplate::FieldAllocSize { field, .. } => {
                recv_is_this.then(|| NumericFaultTemplate::FieldAllocSize {
                    field: field.clone(),
                    span,
                })
            }
        }
    }

    fn subst_effect(
        &self,
        eff: &ValueEffect,
        arg_effects: &[ValueEffect],
        recv_obj: Option<u32>,
        env: &AbsEnv,
    ) -> ValueEffect {
        match eff {
            ValueEffect::Param(i) => arg_effects.get(*i).cloned().unwrap_or(ValueEffect::Unknown),
            ValueEffect::DerefParam(i) => {
                arg_effects.get(*i).cloned().unwrap_or(ValueEffect::Unknown)
            }
            ValueEffect::ParamTransformed {
                param_idx,
                clear_hazards,
                charset,
                prefix,
                suffix,
                numeric_cast,
            } => {
                let Some(arg_eff) = arg_effects.get(*param_idx) else {
                    return ValueEffect::Unknown;
                };
                apply_transform_to_effect(
                    arg_eff,
                    *clear_hazards,
                    *charset,
                    prefix,
                    suffix,
                    numeric_cast.as_ref(),
                )
            }
            ValueEffect::ThisFieldRead(field_key) => {
                if let Some(oid) = recv_obj {
                    if let Some(found) = lookup_obj_field(&env.obj_fields, oid, field_key) {
                        return found;
                    }
                    if let Some(cls) = env.obj_class.get(&oid)
                        && let Some(ws) = self.ws
                        && let Some(init) = lookup_class_field_init(ws, cls, field_key)
                    {
                        return init;
                    }
                    if oid == 0 {
                        return ValueEffect::ThisFieldRead(field_key.clone());
                    }
                }
                ValueEffect::Unknown
            }
            ValueEffect::GlobalRead(gname) => {
                if let Some(local_eff) = env.local_globals.get(gname) {
                    return local_eff.clone();
                }
                let is_const_global = self
                    .module
                    .globals
                    .iter()
                    .find(|g| &g.name == gname)
                    .is_some_and(|g| g.is_const);
                if is_const_global
                    && let Some(ws) = self.ws
                    && let Some(init) = ws
                        .global_init_effects
                        .get(&(self.module.file_id, gname.clone()))
                {
                    return init.clone();
                }
                ValueEffect::GlobalRead(gname.clone())
            }
            ValueEffect::Alloc {
                kind,
                elem_bytes,
                cap_elems,
                cap_param,
                class_name,
            } => {
                let mut new_cap = *cap_elems;
                let mut new_cap_param = None;
                if let Some((p, scale)) = *cap_param
                    && let Some(a_eff) = arg_effects.get(p)
                {
                    match a_eff {
                        ValueEffect::ConstInt(n, _) if *n >= 0 => {
                            new_cap = n.checked_mul(i128::from(scale));
                        }
                        ValueEffect::Param(caller_p) => {
                            new_cap_param = Some((*caller_p, scale));
                        }
                        _ => {}
                    }
                }
                ValueEffect::Alloc {
                    kind: *kind,
                    elem_bytes: *elem_bytes,
                    cap_elems: new_cap,
                    cap_param: new_cap_param,
                    class_name: class_name.clone(),
                }
            }
            other => other.clone(),
        }
    }
}
