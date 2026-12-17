//! Sink trigger recording, bi-abductive memory/numeric fault templates,
//! global control-flag guard attachment, and read-only place/type queries for [`FnExtractor`].

use crate::charset;
use crate::oracle::SinkGrammar;
use ironoak_hir::BinOp;
use maple_abi::ALL_INJECTION_HAZ;
use maple_lower::catalog;

use maple_ir::{AllocKind, Callee, MirType, Operand, Place};

use super::compose::{StringTransform, simple_type_name};
use super::env::AbsEnv;
use super::extract::{BinOpArgs, FnExtractor};
use super::extract_calls::{CallInfo, CallSite};
use super::helpers::{
    append_capped, const_operand_to_effect, effect_param_idx, is_c_exec_family,
    is_narrowing_numeric_cast, lookup_numeric_limit_range, lookup_obj_field,
    lookup_source_expr_flex, tainted_from_mask,
};
use super::{
    FieldWrite, GlobalWrite, NumRangeEffect, NumericFaultTemplate, OutParamWrite,
    ParamFaultTemplate, ParamFree, SinkTemplate, SinkTrigger, ValueEffect, infer_embedded_grammar,
    is_session_boundary_name, is_sql_template, rule_id_to_hazard_mask, rule_id_to_sink_grammar,
};

impl<'a> FnExtractor<'a> {
    // -------------------------------------------------------------------------
    // Call & Store Sinks
    // -------------------------------------------------------------------------

    pub(super) fn check_call_sinks(&mut self, info: &CallInfo, site: &CallSite<'_>, env: &AbsEnv) {
        let lang = self.module.language;
        let full_low = info.full_callee.to_ascii_lowercase();
        let leaf_low = info.method_leaf.to_ascii_lowercase();
        let recv_is_stdout = info.recv_expr_lower.as_deref().is_some_and(|r| {
            matches!(
                r,
                "stdout" | "stderr" | "system.out" | "system.err" | "console" | "os.stdout"
            ) || r.ends_with(".stdout")
                || r.ends_with(".stderr")
                || r.ends_with("system.out")
                || r.ends_with("system.err")
        });

        // 1. Minimal OS / language process-boundary execution primitives (`lookup_os_exec_sink`).
        let mut matched_os_sink = false;
        let os_sink_opt = catalog::lookup_os_exec_sink(
            lang,
            &info.full_callee,
            &info.method_leaf,
            recv_is_stdout,
        )
        .or_else(|| {
            if matches!(lang, "java" | "kotlin")
                && leaf_low == "exec"
                && info
                    .recv_type_lower
                    .as_deref()
                    .is_some_and(|t| t.contains("runtime"))
            {
                catalog::lookup_os_exec_sink(lang, "Runtime.exec", "exec", recv_is_stdout)
            } else {
                None
            }
        });

        if let Some(rule) = os_sink_opt {
            matched_os_sink = true;
            let template = SinkTemplate {
                rule_id: rule.rule_id,
                hazard_mask: rule.hazard_mask,
                grammar: rule_id_to_sink_grammar(rule.rule_id),
                prefix: String::new(),
                suffix: String::new(),
                span: site.span,
            };

            let is_exec_multi_arg = (matches!(lang, "c" | "cpp")
                && is_c_exec_family(&info.method_leaf))
                || rule.array_execve_safe;

            if is_exec_multi_arg {
                self.check_exec_family_sink(site, &template, env);
            } else if let Some(idx) = rule.primary_arg {
                if let Some(eff) = site.arg_effects.get(idx) {
                    self.record_sink_from_effect(eff, &template, env, site.span);
                }
            } else {
                for eff in site.arg_effects {
                    self.record_sink_from_effect(eff, &template, env, site.span);
                }
            }

            if rule.check_recv
                && let Callee::Method { receiver, .. } = site.callee
            {
                let recv_eff = self.eval_operand_readonly(receiver, env);
                self.record_sink_from_effect(&recv_eff, &template, env, site.span);
            }
        }

        // 1b. HTTP session trust-boundary mutators (`session.setAttribute`, `session.put`, `session.set`).
        if !matched_os_sink
            && matches!(
                leaf_low.as_str(),
                "setattribute" | "putvalue" | "put" | "set"
            )
            && (info
                .recv_expr_lower
                .as_deref()
                .is_some_and(is_session_boundary_name)
                || info
                    .recv_type_lower
                    .as_deref()
                    .is_some_and(is_session_boundary_name)
                || full_low.contains("getsession."))
        {
            matched_os_sink = true;
            let template = SinkTemplate {
                rule_id: 15,
                hazard_mask: maple_abi::HAZ_TRUSTBOUND,
                grammar: None,
                prefix: String::new(),
                suffix: String::new(),
                span: site.span,
            };
            for eff in site.arg_effects {
                self.record_sink_from_effect(eff, &template, env, site.span);
            }
        }

        // 1c. Pure Grammar-Driven Boundary Inference on any unresolved external call argument.
        if !matched_os_sink
            && !recv_is_stdout
            && !catalog::is_non_exec_for_zero_catalog(&full_low, &leaf_low)
        {
            let is_param_sql = site.args.len() >= 2
                && matches!(
                    site.arg_effects.first(),
                    Some(ValueEffect::ConstStr(lit)) if is_sql_template(lit)
                );
            if !is_param_sql {
                for eff in site.arg_effects {
                    let affixes = match eff {
                        ValueEffect::ParamTransformed { prefix, suffix, .. }
                        | ValueEffect::ThisFieldTemplate { prefix, suffix, .. }
                            if !prefix.is_empty() || !suffix.is_empty() =>
                        {
                            Some((prefix.as_str(), suffix.as_str()))
                        }
                        _ => None,
                    };
                    if let Some((prefix, suffix)) = affixes {
                        let skeleton = format!("{prefix}__HOLE__{suffix}");
                        if let Some((rule_id, grammar)) =
                            infer_embedded_grammar(prefix, suffix, &skeleton)
                        {
                            let template = SinkTemplate {
                                rule_id,
                                hazard_mask: rule_id_to_hazard_mask(rule_id),
                                grammar: Some(grammar),
                                prefix: String::new(),
                                suffix: String::new(),
                                span: site.span,
                            };
                            self.record_sink_from_effect(eff, &template, env, site.span);
                        }
                    }
                }
            }
        }

        // 2. C/C++ format-string sinks (`printf`, `fprintf`, `sprintf`, `snprintf`, `vprintf`).
        if matches!(lang, "c" | "cpp") {
            let leaf_low = info.method_leaf.to_ascii_lowercase();
            let fmt_arg = match leaf_low.as_str() {
                "printf" | "vprintf" | "wprintf" => Some(0usize),
                "fprintf" | "sprintf" | "vfprintf" | "vsprintf" | "syslog" => Some(1usize),
                "snprintf" | "vsnprintf" | "swprintf" => Some(2usize),
                _ => None,
            };
            if let Some(idx) = fmt_arg
                && let Some(eff) = site.arg_effects.get(idx)
                && !matches!(eff, ValueEffect::ConstStr(_))
            {
                let template = SinkTemplate {
                    rule_id: 25,
                    hazard_mask: ALL_INJECTION_HAZ,
                    grammar: Some(SinkGrammar::FormatString),
                    prefix: String::new(),
                    suffix: String::new(),
                    span: site.span,
                };
                self.record_sink_from_effect(eff, &template, env, site.span);
            }
        }
    }

    /// Checks `execl`/`execv`/`execvp`/`execve` and array-execve sinks across all arguments
    /// and local array elements (`char *args[] = { "/bin/sh", "-c", data, NULL };`),
    /// skipping secondary arguments only when arg 0 is a provably constant non-shell binary.
    fn check_exec_family_sink(
        &mut self,
        site: &CallSite<'_>,
        template: &SinkTemplate,
        env: &AbsEnv,
    ) {
        let arg0_is_safe_non_shell = matches!(
            site.arg_effects.first(),
            Some(ValueEffect::ConstStr(bin)) if !catalog::is_shell_binary(bin)
        );
        if arg0_is_safe_non_shell {
            return;
        }
        for (idx, eff) in site.arg_effects.iter().enumerate() {
            self.record_sink_from_effect(eff, template, env, site.span);
            // Also inspect individual elements of local array literals (`execv("/bin/sh", args)`).
            if let Some(arg_op) = site.args.get(idx)
                && let Some(oid) = self.operand_obj_id(arg_op, env)
            {
                let elem_effs: Vec<ValueEffect> = env
                    .obj_fields
                    .iter()
                    .filter_map(|((id, f, i), e)| {
                        if *id == oid && f == "*" && i.is_some() {
                            Some(e.clone())
                        } else {
                            None
                        }
                    })
                    .collect();
                for el_eff in elem_effs {
                    self.record_sink_from_effect(&el_eff, template, env, site.span);
                }
            }
        }
    }

    pub(super) fn check_store_sinks(
        &mut self,
        place: &Place,
        val_eff: &ValueEffect,
        env: &AbsEnv,
        span: (u32, u32),
    ) {
        let lang = self.module.language;
        match place {
            Place::Field { base, field } => {
                if self.is_this_place(base) {
                    return;
                }
                let base_expr = self.place_expr_path(base).map(|s| s.to_ascii_lowercase());
                // Pure Grammar-Driven Boundary Inference on external object field stores
                // (`cmd.CommandText = sql`, `el.innerHTML = html`, `searcher.Filter = ldap`).
                if let ValueEffect::ParamTransformed { prefix, suffix, .. } = val_eff
                    && (!prefix.is_empty() || !suffix.is_empty())
                {
                    let skeleton = format!("{prefix}__HOLE__{suffix}");
                    if let Some((rule_id, grammar)) =
                        infer_embedded_grammar(prefix, suffix, &skeleton)
                    {
                        let template = SinkTemplate {
                            rule_id,
                            hazard_mask: rule_id_to_hazard_mask(rule_id),
                            grammar: Some(grammar),
                            prefix: String::new(),
                            suffix: String::new(),
                            span,
                        };
                        self.record_sink_from_effect(val_eff, &template, env, span);
                        return;
                    }
                }
                // Bare-string DOM/browser execution properties (`innerHTML`, `outerHTML`, `location.href`).
                let flow = field.to_ascii_lowercase();
                if matches!(
                    flow.as_str(),
                    "innerhtml" | "outerhtml" | "dangerouslysetinnerhtml"
                ) {
                    let template = SinkTemplate {
                        rule_id: 3,
                        hazard_mask: maple_abi::HAZ_XSS,
                        grammar: Some(SinkGrammar::Html),
                        prefix: String::new(),
                        suffix: String::new(),
                        span,
                    };
                    self.record_sink_from_effect(val_eff, &template, env, span);
                } else if matches!(lang, "javascript" | "typescript")
                    && flow == "href"
                    && base_expr.as_deref().is_some_and(|b| b.contains("location"))
                {
                    let template = SinkTemplate {
                        rule_id: 11,
                        hazard_mask: maple_abi::HAZ_REDIRECT,
                        grammar: Some(SinkGrammar::UrlRedirect),
                        prefix: String::new(),
                        suffix: String::new(),
                        span,
                    };
                    self.record_sink_from_effect(val_eff, &template, env, span);
                }
            }
            Place::Index { base, .. } => {
                let base_expr = self.place_expr_path(base).map(|s| s.to_ascii_lowercase());
                let base_ty = self
                    .place_obj_id(base, env)
                    .and_then(|oid| env.obj_class.get(&oid))
                    .map(|s| s.to_ascii_lowercase());
                if base_expr.as_deref().is_some_and(is_session_boundary_name)
                    || base_ty.as_deref().is_some_and(is_session_boundary_name)
                {
                    let template = SinkTemplate {
                        rule_id: 15,
                        hazard_mask: maple_abi::HAZ_TRUSTBOUND,
                        grammar: None,
                        prefix: String::new(),
                        suffix: String::new(),
                        span,
                    };
                    self.record_sink_from_effect(val_eff, &template, env, span);
                } else if lang == "csharp"
                    && (base_expr
                        .as_deref()
                        .is_some_and(|b| b == "headers" || b.ends_with(".headers"))
                        || base_ty.as_deref().is_some_and(|t| t.contains("headers")))
                {
                    let template = SinkTemplate {
                        rule_id: 12,
                        hazard_mask: maple_abi::HAZ_HEADER,
                        grammar: Some(SinkGrammar::HttpHeader),
                        prefix: String::new(),
                        suffix: String::new(),
                        span,
                    };
                    self.record_sink_from_effect(val_eff, &template, env, span);
                }
            }
            _ => {}
        }
    }

    pub(super) fn record_sink_from_effect(
        &mut self,
        eff: &ValueEffect,
        base_template: &SinkTemplate,
        env: &AbsEnv,
        span: (u32, u32),
    ) {
        match eff {
            ValueEffect::Param(p) | ValueEffect::DerefParam(p) => {
                let mut tmpl = base_template.clone();
                tmpl.span = span;
                self.push_sink_trigger(
                    SinkTrigger::Param {
                        param_idx: *p,
                        template: tmpl,
                    },
                    env,
                );
            }
            ValueEffect::ParamTransformed {
                param_idx,
                clear_hazards,
                charset,
                prefix,
                suffix,
                numeric_cast,
            } => {
                if numeric_cast.as_ref().is_some_and(MirType::is_numeric) {
                    return;
                }
                let mut cleared = *clear_hazards;
                if let Some(cs) = charset {
                    cleared |= charset::hazards_cleared_by_charset(*cs);
                }
                let rem_mask = base_template.hazard_mask & !cleared;
                if rem_mask == 0 {
                    return;
                }
                let mut merged_prefix = base_template.prefix.clone();
                append_capped(&mut merged_prefix, prefix);
                let mut merged_suffix = suffix.clone();
                append_capped(&mut merged_suffix, &base_template.suffix);
                self.push_sink_trigger(
                    SinkTrigger::Param {
                        param_idx: *param_idx,
                        template: SinkTemplate {
                            rule_id: base_template.rule_id,
                            hazard_mask: rem_mask,
                            grammar: base_template.grammar,
                            prefix: merged_prefix,
                            suffix: merged_suffix,
                            span,
                        },
                    },
                    env,
                );
            }
            ValueEffect::GlobalRead(gname) => {
                let mut tmpl = base_template.clone();
                tmpl.span = span;
                self.push_sink_trigger(
                    SinkTrigger::Global {
                        global_name: gname.clone(),
                        template: tmpl,
                    },
                    env,
                );
            }
            ValueEffect::ThisFieldRead(field) => {
                let mut tmpl = base_template.clone();
                tmpl.span = span;
                self.push_sink_trigger(
                    SinkTrigger::ThisField {
                        field: field.clone(),
                        template: tmpl,
                    },
                    env,
                );
            }
            ValueEffect::ThisFieldTemplate {
                field,
                prefix,
                suffix,
            } => {
                let mut merged_prefix = base_template.prefix.clone();
                append_capped(&mut merged_prefix, prefix);
                let mut merged_suffix = suffix.clone();
                append_capped(&mut merged_suffix, &base_template.suffix);
                self.push_sink_trigger(
                    SinkTrigger::ThisField {
                        field: field.clone(),
                        template: SinkTemplate {
                            rule_id: base_template.rule_id,
                            hazard_mask: base_template.hazard_mask,
                            grammar: base_template.grammar,
                            prefix: merged_prefix,
                            suffix: merged_suffix,
                            span,
                        },
                    },
                    env,
                );
            }
            _ => {}
        }
    }

    // -------------------------------------------------------------------------
    // Memory & Numeric Fault Templates
    // -------------------------------------------------------------------------

    pub(super) fn check_null_deref_place(&mut self, inner: &Place, env: &AbsEnv, span: (u32, u32)) {
        let Some(p_idx) = self.place_as_param(inner, env) else {
            return;
        };
        if env.null_checked_params.contains(&p_idx) {
            return;
        }
        if let Place::Local(loc) = inner
            && self
                .func
                .locals
                .get(loc.index())
                .is_some_and(|l| l.is_ref_param)
        {
            return;
        }
        self.push_fault_template(
            ParamFaultTemplate::NullDeref {
                param_idx: p_idx,
                span,
            },
            env,
        );
    }

    pub(super) fn check_oob_access(
        &mut self,
        base: &Place,
        idx_eff: &ValueEffect,
        is_write: bool,
        env: &AbsEnv,
        span: (u32, u32),
    ) {
        let base_eff = self.eval_place_readonly(base, env);
        if let Some(p_idx) = effect_param_idx(idx_eff)
            && let ValueEffect::Alloc {
                cap_elems: Some(cap),
                ..
            } = base_eff
            && cap > 0
        {
            self.push_fault_template(
                ParamFaultTemplate::OobAccess {
                    param_idx: p_idx,
                    cap_elems: cap,
                    is_write,
                    span,
                },
                env,
            );
            return;
        }
        if let Some(base_p) = self.place_as_param(base, env)
            && let ValueEffect::ConstInt(index, _) = *idx_eff
        {
            self.push_fault_template(
                ParamFaultTemplate::PtrIndexAccess {
                    param_idx: base_p,
                    index,
                    is_write,
                    span,
                },
                env,
            );
        }
    }

    pub(super) fn check_numeric_binop_faults(
        &mut self,
        bin: &BinOpArgs<'_>,
        lv: &ValueEffect,
        rv: &ValueEffect,
        env: &AbsEnv,
        span: (u32, u32),
    ) {
        // 1. Division / Modulo by zero (param, global, or receiver field).
        if matches!(bin.op, BinOp::Div | BinOp::Mod) {
            let is_float = bin.ty.is_float()
                || self.operand_mir_type(bin.right).is_float()
                || self.operand_mir_type(bin.left).is_float();
            if let Some(p_idx) = effect_param_idx(rv) {
                if !env.null_checked_params.contains(&p_idx) {
                    self.push_fault_template(
                        ParamFaultTemplate::DivByZero {
                            param_idx: p_idx,
                            is_float,
                            span,
                        },
                        env,
                    );
                }
            } else if let ValueEffect::GlobalRead(gname) = rv {
                if !env.zero_checked_globals.contains(gname) {
                    self.push_numeric_fault_template(
                        NumericFaultTemplate::GlobalDivByZero {
                            global_name: gname.clone(),
                            is_float,
                            span,
                        },
                        env,
                    );
                }
            } else if let ValueEffect::ThisFieldRead(field) = rv
                && !env.zero_checked_fields.contains(field)
            {
                self.push_numeric_fault_template(
                    NumericFaultTemplate::FieldDivByZero {
                        field: field.clone(),
                        is_float,
                        span,
                    },
                    env,
                );
            }
            return;
        }

        // 2. Integer arithmetic overflow (`+`, `-`, `*`, including lowered `++`/`--`).
        if !matches!(bin.op, BinOp::Add | BinOp::Sub | BinOp::Mul) {
            return;
        }
        if matches!(bin.ty, MirType::Str | MirType::Ptr { .. })
            || matches!(lv, ValueEffect::ConstStr(_))
            || matches!(rv, ValueEffect::ConstStr(_))
        {
            return;
        }
        let l_ty = self.operand_mir_type(bin.left);
        let r_ty = self.operand_mir_type(bin.right);
        if matches!(l_ty, MirType::Ptr { .. } | MirType::Str)
            || matches!(r_ty, MirType::Ptr { .. } | MirType::Str)
        {
            return;
        }
        let eff_ty = if bin.ty.is_int() {
            bin.ty.clone()
        } else if l_ty.is_int() {
            l_ty
        } else if r_ty.is_int() {
            r_ty
        } else {
            return;
        };

        let r_const = match rv {
            ValueEffect::ConstInt(c, _) => Some(*c),
            _ => None,
        };
        let l_const = match lv {
            ValueEffect::ConstInt(c, _) => Some(*c),
            _ => None,
        };

        self.emit_int_overflow_for_effect(lv, bin.op, r_const, &eff_ty, env, span);
        if rv != lv {
            self.emit_int_overflow_for_effect(rv, bin.op, l_const, &eff_ty, env, span);
        }
    }

    fn emit_int_overflow_for_effect(
        &mut self,
        eff: &ValueEffect,
        op: BinOp,
        rhs_const: Option<i128>,
        ty: &MirType,
        env: &AbsEnv,
        span: (u32, u32),
    ) {
        let is_guarded = |upper: bool, lower: bool| match op {
            BinOp::Add => match rhs_const {
                Some(c) if c > 0 => upper,
                Some(c) if c < 0 => lower,
                Some(0) => true,
                _ => upper && lower,
            },
            BinOp::Sub => match rhs_const {
                Some(c) if c > 0 => lower,
                Some(c) if c < 0 => upper,
                Some(0) => true,
                _ => upper && lower,
            },
            BinOp::Mul => match rhs_const {
                Some(0 | 1) => true,
                _ => upper && lower,
            },
            _ => false,
        };

        if let Some(p_idx) = effect_param_idx(eff) {
            if is_guarded(
                env.upper_guarded_params.contains(&p_idx),
                env.lower_guarded_params.contains(&p_idx),
            ) {
                return;
            }
            self.push_numeric_fault_template(
                NumericFaultTemplate::IntOverflow {
                    param_idx: p_idx,
                    op,
                    rhs_const,
                    ty: ty.clone(),
                    span,
                },
                env,
            );
        } else if let ValueEffect::GlobalRead(gname) = eff {
            if is_guarded(
                env.upper_guarded_globals.contains(gname),
                env.lower_guarded_globals.contains(gname),
            ) {
                return;
            }
            self.push_numeric_fault_template(
                NumericFaultTemplate::GlobalIntOverflow {
                    global_name: gname.clone(),
                    op,
                    rhs_const,
                    ty: ty.clone(),
                    span,
                },
                env,
            );
        } else if let ValueEffect::ThisFieldRead(field) = eff {
            if is_guarded(
                env.upper_guarded_fields.contains(field),
                env.lower_guarded_fields.contains(field),
            ) {
                return;
            }
            self.push_numeric_fault_template(
                NumericFaultTemplate::FieldIntOverflow {
                    field: field.clone(),
                    op,
                    rhs_const,
                    ty: ty.clone(),
                    span,
                },
                env,
            );
        }
    }

    pub(super) fn check_narrowing_cast_fault(
        &mut self,
        operand: &Operand,
        inner: &ValueEffect,
        src_ty: &MirType,
        dst_ty: &MirType,
        env: &AbsEnv,
        span: (u32, u32),
    ) {
        if !dst_ty.is_numeric() {
            return;
        }
        let eff_src = if *src_ty != MirType::Unknown {
            src_ty.clone()
        } else {
            self.operand_mir_type(operand)
        };
        if !is_narrowing_numeric_cast(&eff_src, dst_ty) {
            return;
        }
        if let Some(p_idx) = effect_param_idx(inner) {
            if env.upper_guarded_params.contains(&p_idx)
                && env.lower_guarded_params.contains(&p_idx)
            {
                return;
            }
            self.push_numeric_fault_template(
                NumericFaultTemplate::NarrowingCast {
                    param_idx: p_idx,
                    dst_ty: dst_ty.clone(),
                    span,
                },
                env,
            );
        } else if let ValueEffect::GlobalRead(gname) = inner {
            if env.upper_guarded_globals.contains(gname)
                && env.lower_guarded_globals.contains(gname)
            {
                return;
            }
            self.push_numeric_fault_template(
                NumericFaultTemplate::GlobalNarrowingCast {
                    global_name: gname.clone(),
                    dst_ty: dst_ty.clone(),
                    span,
                },
                env,
            );
        } else if let ValueEffect::ThisFieldRead(field) = inner {
            if env.upper_guarded_fields.contains(field) && env.lower_guarded_fields.contains(field)
            {
                return;
            }
            self.push_numeric_fault_template(
                NumericFaultTemplate::FieldNarrowingCast {
                    field: field.clone(),
                    dst_ty: dst_ty.clone(),
                    span,
                },
                env,
            );
        }
    }

    pub(super) fn check_alloc_size_fault(
        &mut self,
        count_eff: &ValueEffect,
        env: &AbsEnv,
        span: (u32, u32),
    ) {
        if let Some(p_idx) = effect_param_idx(count_eff) {
            if !env.upper_guarded_params.contains(&p_idx) {
                self.push_numeric_fault_template(
                    NumericFaultTemplate::AllocSize {
                        param_idx: p_idx,
                        span,
                    },
                    env,
                );
            }
        } else if let ValueEffect::GlobalRead(gname) = count_eff {
            if !env.upper_guarded_globals.contains(gname) {
                self.push_numeric_fault_template(
                    NumericFaultTemplate::GlobalAllocSize {
                        global_name: gname.clone(),
                        span,
                    },
                    env,
                );
            }
        } else if let ValueEffect::ThisFieldRead(field) = count_eff
            && !env.upper_guarded_fields.contains(field)
        {
            self.push_numeric_fault_template(
                NumericFaultTemplate::FieldAllocSize {
                    field: field.clone(),
                    span,
                },
                env,
            );
        }
    }

    // -------------------------------------------------------------------------
    // Read-Only Evaluation & Place/Type Queries
    // -------------------------------------------------------------------------

    pub(super) fn eval_operand_readonly(&self, op: &Operand, env: &AbsEnv) -> ValueEffect {
        match op {
            Operand::ConstInt(v, ty) => ValueEffect::ConstInt(*v, ty.clone()),
            Operand::ConstBool(b) => ValueEffect::ConstBool(*b),
            Operand::ConstStr(s) => ValueEffect::ConstStr(s.clone()),
            Operand::ConstNull => ValueEffect::Null,
            Operand::Copy(place) => self.eval_place_readonly(place, env),
            _ => ValueEffect::Unknown,
        }
    }

    pub(super) fn eval_place_readonly(&self, place: &Place, env: &AbsEnv) -> ValueEffect {
        if let Some(path) = self.place_expr_path(place)
            && let Some((Some(eff), _)) = lookup_numeric_limit_range(&path)
        {
            return eff;
        }
        match place {
            Place::UnionAlias(inner) => self.eval_place_readonly(inner, env),
            Place::Local(loc) => env
                .locals
                .get(loc.index())
                .cloned()
                .unwrap_or(ValueEffect::Unknown),
            Place::Global(gid) => {
                let g = &self.module.globals[gid.index()];
                let gname = &g.name;
                if let Some(mask) = lookup_source_expr_flex(self.module.language, gname) {
                    return tainted_from_mask(mask);
                }
                if let Some(eff) = env.local_globals.get(gname) {
                    return eff.clone();
                }
                if g.is_const
                    && let Some(ref init) = g.init_const
                    && let Some(eff) = const_operand_to_effect(init)
                {
                    return eff;
                }
                ValueEffect::GlobalRead(gname.clone())
            }
            Place::Field { base, field } => {
                if self.is_this_place(base) {
                    return lookup_obj_field(&env.obj_fields, 0, field)
                        .unwrap_or_else(|| ValueEffect::ThisFieldRead(field.clone()));
                }
                if let Some(oid) = self.place_obj_id(base, env)
                    && let Some(eff) = lookup_obj_field(&env.obj_fields, oid, field)
                {
                    return eff;
                }
                ValueEffect::Unknown
            }
            Place::Deref(inner) => {
                if let Some(p_idx) = self.place_as_param(inner, env) {
                    return env
                        .param_deref
                        .get(&p_idx)
                        .cloned()
                        .unwrap_or(ValueEffect::DerefParam(p_idx));
                }
                self.eval_place_readonly(inner, env)
            }
            Place::Index { base, .. } => self.eval_place_readonly(base, env),
        }
    }

    pub(super) fn operand_mir_type(&self, op: &Operand) -> MirType {
        match op {
            Operand::ConstInt(_, ty) | Operand::ConstFloat(_, ty) => ty.clone(),
            Operand::ConstBool(_) => MirType::Bool,
            Operand::ConstStr(_) => MirType::Str,
            Operand::ConstNull => MirType::Ptr { elem_bits: None },
            Operand::Copy(place) => self.place_mir_type(place),
            _ => MirType::Unknown,
        }
    }

    fn place_mir_type(&self, place: &Place) -> MirType {
        match place {
            Place::Local(loc) => self
                .func
                .locals
                .get(loc.index())
                .map_or(MirType::Unknown, |l| l.ty.clone()),
            Place::Global(gid) => self
                .module
                .globals
                .get(gid.index())
                .map_or(MirType::Unknown, |g| g.ty.clone()),
            Place::Field { base, field } if self.is_this_place(base) => {
                if let Some(ref cls_name) = self.func.class_name
                    && let Some(cls) = self.module.classes.iter().find(|c| &c.name == cls_name)
                    && let Some((_, ty, _)) = cls.fields.iter().find(|(f, _, _)| f == field)
                {
                    return ty.clone();
                }
                MirType::Unknown
            }
            Place::Deref(inner) => self.place_mir_type(inner).pointee_type(),
            Place::UnionAlias(inner) => self.place_mir_type(inner),
            _ => MirType::Unknown,
        }
    }

    pub(super) fn operand_transforms(&self, op: &Operand, env: &AbsEnv) -> Vec<StringTransform> {
        if let Operand::Copy(Place::Local(loc)) = op
            && let Some(xforms) = env.local_transforms.get(loc)
        {
            return xforms.clone();
        }
        Vec::new()
    }

    pub(super) fn alloc_obj_id(&mut self) -> u32 {
        let id = self.next_obj_id;
        self.next_obj_id = self.next_obj_id.saturating_add(1);
        id
    }

    pub(super) fn is_this_place(&self, place: &Place) -> bool {
        let Some(this_id) = self.this_local else {
            return false;
        };
        match place {
            Place::Local(id) => *id == this_id,
            Place::Deref(inner) => matches!(inner.as_ref(), Place::Local(id) if *id == this_id),
            _ => false,
        }
    }

    pub(super) fn extract_this_field(&self, place: &Place) -> Option<(String, Option<i64>)> {
        match place {
            Place::Field { base, field } if self.is_this_place(base) => Some((field.clone(), None)),
            _ => None,
        }
    }

    pub(super) fn place_as_param(&self, place: &Place, env: &AbsEnv) -> Option<usize> {
        match place {
            Place::Local(loc) => {
                if let Some(&p_idx) = self.local_to_param.get(loc) {
                    return Some(p_idx);
                }
                env.locals.get(loc.index()).and_then(effect_param_idx)
            }
            _ => None,
        }
    }

    pub(super) fn operand_obj_id(&self, op: &Operand, env: &AbsEnv) -> Option<u32> {
        match op {
            Operand::Copy(place) => self.place_obj_id(place, env),
            _ => None,
        }
    }

    pub(super) fn place_obj_id(&self, place: &Place, env: &AbsEnv) -> Option<u32> {
        match place {
            Place::Local(loc) => env.local_objs.get(loc).copied(),
            Place::Global(gid) => {
                let gname = &self.module.globals[gid.index()].name;
                env.global_objs.get(gname).copied()
            }
            Place::Deref(inner) | Place::UnionAlias(inner) => self.place_obj_id(inner, env),
            _ => None,
        }
    }

    pub(super) fn receiver_class_hint(&self, receiver: &Operand, env: &AbsEnv) -> Option<String> {
        if let Some(oid) = self.operand_obj_id(receiver, env)
            && let Some(cls) = env.obj_class.get(&oid)
        {
            return Some(cls.clone());
        }
        if let Operand::Copy(place) = receiver {
            if self.is_this_place(place) {
                return self.func.class_name.clone();
            }
            if let Place::Local(lid) = place
                && let Some(tn) = self
                    .func
                    .locals
                    .get(lid.index())
                    .and_then(|l| l.type_name.as_deref())
            {
                let simple = simple_type_name(tn);
                if !simple.is_empty() {
                    return Some(simple.to_string());
                }
            }
            if let Place::Global(gid) = place {
                let gname = &self.module.globals[gid.index()].name;
                return Some(simple_type_name(gname).to_string());
            }
        }
        None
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

    // -------------------------------------------------------------------------
    // Summary Output Recorders (Deduplicated + Guard-Annotated)
    // -------------------------------------------------------------------------

    pub(super) fn record_out_param_write(
        &mut self,
        param_idx: usize,
        effect: ValueEffect,
        span: (u32, u32),
    ) {
        if let Some(existing) = self
            .out_param_writes
            .iter_mut()
            .find(|w| w.param_idx == param_idx)
        {
            existing.effect = existing.effect.join(&effect);
        } else {
            self.out_param_writes.push(OutParamWrite {
                param_idx,
                effect,
                span,
            });
        }
    }

    pub(super) fn record_out_param_num_range(&mut self, param_idx: usize, nr: NumRangeEffect) {
        if let Some((_, existing)) = self
            .out_param_num_ranges
            .iter_mut()
            .find(|(p, _)| *p == param_idx)
        {
            *existing = existing.join(&nr);
        } else {
            self.out_param_num_ranges.push((param_idx, nr));
        }
    }

    pub(super) fn record_this_field_write(
        &mut self,
        field: String,
        index: Option<i64>,
        effect: ValueEffect,
        span: (u32, u32),
    ) {
        if let Some(existing) = self
            .this_field_writes
            .iter_mut()
            .find(|w| w.field == field && w.index == index)
        {
            existing.effect = existing.effect.join(&effect);
        } else {
            self.this_field_writes.push(FieldWrite {
                field,
                index,
                effect,
                span,
            });
        }
    }

    pub(super) fn record_this_field_num_write(&mut self, field: String, nr: NumRangeEffect) {
        if let Some((_, existing)) = self
            .this_field_num_writes
            .iter_mut()
            .find(|(f, _)| *f == field)
        {
            *existing = existing.join(&nr);
        } else {
            self.this_field_num_writes.push((field, nr));
        }
    }

    pub(super) fn record_global_write(
        &mut self,
        global_name: String,
        effect: ValueEffect,
        span: (u32, u32),
    ) {
        if let Some(existing) = self
            .global_writes
            .iter_mut()
            .find(|w| w.global_name == global_name)
        {
            existing.effect = existing.effect.join(&effect);
        } else {
            self.global_writes.push(GlobalWrite {
                global_name,
                effect,
                span,
            });
        }
    }

    pub(super) fn record_global_num_write(&mut self, global_name: String, nr: NumRangeEffect) {
        if let Some((_, existing)) = self
            .global_num_writes
            .iter_mut()
            .find(|(g, _)| *g == global_name)
        {
            *existing = existing.join(&nr);
        } else {
            self.global_num_writes.push((global_name, nr));
        }
    }

    pub(super) fn record_param_free(
        &mut self,
        param_idx: usize,
        kind: AllocKind,
        span: (u32, u32),
    ) {
        if !self
            .param_frees
            .iter()
            .any(|f| f.param_idx == param_idx && f.kind == kind)
        {
            self.param_frees.push(ParamFree {
                param_idx,
                kind,
                span,
            });
        }
    }

    fn record_guard_if_active(&mut self, span: (u32, u32), env: &AbsEnv) {
        if let Some((ref flag_name, expected)) = env.active_global_guard {
            self.sink_guards
                .entry(span)
                .or_insert_with(|| (flag_name.clone(), expected));
        }
    }

    pub(super) fn push_sink_trigger(&mut self, trig: SinkTrigger, env: &AbsEnv) {
        let span = match &trig {
            SinkTrigger::Param { template, .. }
            | SinkTrigger::Global { template, .. }
            | SinkTrigger::ThisField { template, .. } => template.span,
        };
        if !self.sink_triggers.contains(&trig) {
            self.sink_triggers.push(trig);
        }
        self.record_guard_if_active(span, env);
    }

    pub(super) fn push_fault_template(&mut self, ft: ParamFaultTemplate, env: &AbsEnv) {
        let span = match ft {
            ParamFaultTemplate::NullDeref { span, .. }
            | ParamFaultTemplate::DivByZero { span, .. }
            | ParamFaultTemplate::OobAccess { span, .. }
            | ParamFaultTemplate::PtrIndexAccess { span, .. }
            | ParamFaultTemplate::UninitRead { span, .. } => span,
        };
        let duplicate = self
            .fault_templates
            .iter()
            .any(|existing| match (existing, &ft) {
                (
                    ParamFaultTemplate::NullDeref { param_idx: a, .. },
                    ParamFaultTemplate::NullDeref { param_idx: b, .. },
                )
                | (
                    ParamFaultTemplate::UninitRead { param_idx: a, .. },
                    ParamFaultTemplate::UninitRead { param_idx: b, .. },
                ) => a == b,
                (
                    ParamFaultTemplate::DivByZero {
                        param_idx: a,
                        is_float: fa,
                        ..
                    },
                    ParamFaultTemplate::DivByZero {
                        param_idx: b,
                        is_float: fb,
                        ..
                    },
                ) => a == b && fa == fb,
                (
                    ParamFaultTemplate::OobAccess {
                        param_idx: a,
                        cap_elems: ca,
                        is_write: wa,
                        ..
                    },
                    ParamFaultTemplate::OobAccess {
                        param_idx: b,
                        cap_elems: cb,
                        is_write: wb,
                        ..
                    },
                ) => a == b && ca == cb && wa == wb,
                (
                    ParamFaultTemplate::PtrIndexAccess {
                        param_idx: a,
                        index: ia,
                        is_write: wa,
                        ..
                    },
                    ParamFaultTemplate::PtrIndexAccess {
                        param_idx: b,
                        index: ib,
                        is_write: wb,
                        ..
                    },
                ) => a == b && ia == ib && wa == wb,
                _ => false,
            });
        if !duplicate {
            self.fault_templates.push(ft);
        }
        self.record_guard_if_active(span, env);
    }

    pub(super) fn push_numeric_fault_template(&mut self, nft: NumericFaultTemplate, env: &AbsEnv) {
        let span = nft.span();
        if !self.numeric_fault_templates.contains(&nft) {
            self.numeric_fault_templates.push(nft);
        }
        self.record_guard_if_active(span, env);
    }
}
