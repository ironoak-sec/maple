//! Operand, place, binary-operation, string-concatenation, and pointer-base
//! evaluation for [`FnExtractor`].

use ironoak_hir::BinOp;

use crate::ir::{LocalId, MirType, Operand, Place};

use super::env::AbsEnv;
use super::extract::{BinOpArgs, FnExtractor, LocalTrail};
use super::helpers::{
    append_capped, cap_str, const_operand_to_effect, const_operand_to_num_range, format_field_key,
    lookup_numeric_limit_range, lookup_obj_field, lookup_source_expr_flex, tainted_from_mask,
};
use super::{NumRangeEffect, ParamFaultTemplate, ValueEffect};

impl<'a> FnExtractor<'a> {
    pub(super) fn propagate_operand_meta(&self, dest: LocalId, op: &Operand, env: &mut AbsEnv) {
        match op {
            Operand::FnRef(name) => {
                env.fn_refs.insert(dest, name.clone());
            }
            Operand::Copy(Place::Local(src)) => {
                if let Some(&oid) = env.local_objs.get(src) {
                    env.local_objs.insert(dest, oid);
                }
                if let Some(target) = env.fn_refs.get(src).cloned() {
                    env.fn_refs.insert(dest, target);
                }
                if let Some(p) = env.addr_of.get(src).cloned()
                    && !p.addr_depends_on_local(dest)
                {
                    env.addr_of.insert(dest, p);
                }
                if dest != *src {
                    if self.is_pointer_or_buffer_local(*src, env) {
                        env.ptr_base.insert(dest, Place::Local(*src));
                    } else if let Some(base) = env.ptr_base.get(src).cloned() {
                        env.ptr_base.insert(dest, base);
                    }
                }
                if let Some(&scale) = env.param_scales.get(src) {
                    env.param_scales.insert(dest, scale);
                }
                if let Some(xforms) = env.local_transforms.get(src).cloned() {
                    env.local_transforms.insert(dest, xforms);
                }
            }
            Operand::Copy(Place::Global(gid)) => {
                let gname = &self.module.globals[gid.index()].name;
                if let Some(&oid) = env.global_objs.get(gname) {
                    env.local_objs.insert(dest, oid);
                }
                if let Some(target) = env.global_fn_refs.get(gname).cloned() {
                    env.fn_refs.insert(dest, target);
                }
            }
            _ => {}
        }
    }

    pub(super) fn is_pointer_or_buffer_local(&self, loc: LocalId, env: &AbsEnv) -> bool {
        if self.local_to_param.contains_key(&loc) {
            return self.func.locals.get(loc.index()).is_some_and(|l| {
                matches!(l.ty, MirType::Ptr { .. } | MirType::Str | MirType::Unknown)
            });
        }
        if matches!(env.locals.get(loc.index()), Some(ValueEffect::Alloc { .. })) {
            return true;
        }
        self.func
            .locals
            .get(loc.index())
            .is_some_and(|l| l.stack_array_len.is_some() || matches!(l.ty, MirType::Ptr { .. }))
    }

    pub(super) fn eval_operand(
        &mut self,
        op: &Operand,
        env: &AbsEnv,
        span: (u32, u32),
    ) -> ValueEffect {
        self.eval_operand_inner(op, env, span, &mut LocalTrail::default())
    }

    fn eval_operand_inner(
        &mut self,
        op: &Operand,
        env: &AbsEnv,
        span: (u32, u32),
        trail: &mut LocalTrail,
    ) -> ValueEffect {
        match op {
            Operand::ConstInt(v, ty) => ValueEffect::ConstInt(*v, ty.clone()),
            Operand::ConstBool(b) => ValueEffect::ConstBool(*b),
            Operand::ConstStr(s) => ValueEffect::ConstStr(s.clone()),
            Operand::ConstNull => ValueEffect::Null,
            Operand::ConstFloat(..) | Operand::ConstRegex { .. } | Operand::FnRef(_) => {
                ValueEffect::Unknown
            }
            Operand::Copy(place) => self.eval_place_inner(place, env, span, trail),
        }
    }

    pub(super) fn eval_operand_num_range(
        &self,
        op: &Operand,
        env: &AbsEnv,
    ) -> Option<NumRangeEffect> {
        match op {
            Operand::ConstInt(..) | Operand::ConstFloat(..) => const_operand_to_num_range(op),
            Operand::Copy(place) => self.eval_place_num_range(place, env),
            _ => None,
        }
    }

    pub(super) fn eval_place_num_range(
        &self,
        place: &Place,
        env: &AbsEnv,
    ) -> Option<NumRangeEffect> {
        self.eval_place_num_range_inner(place, env, &mut LocalTrail::default())
    }

    fn eval_place_num_range_inner(
        &self,
        place: &Place,
        env: &AbsEnv,
        trail: &mut LocalTrail,
    ) -> Option<NumRangeEffect> {
        if let Some(path) = self.place_expr_path(place)
            && let Some((_, nr)) = lookup_numeric_limit_range(&path)
        {
            return Some(nr);
        }
        match place {
            Place::UnionAlias(inner) => self.eval_place_num_range_inner(inner, env, trail),
            Place::Local(loc) => env.local_num_ranges.get(loc).cloned(),
            Place::Global(gid) => {
                let g = &self.module.globals[gid.index()];
                if let Some(nr) = env.local_global_num_ranges.get(&g.name) {
                    return Some(nr.clone());
                }
                if g.is_const
                    && let Some(ref init) = g.init_const
                {
                    return const_operand_to_num_range(init);
                }
                None
            }
            Place::Deref(inner) => {
                if let Some(p_idx) = self.place_as_param(inner, env)
                    && let Some(nr) = env.param_deref_num_ranges.get(&p_idx)
                {
                    return Some(nr.clone());
                }
                if let Place::Local(loc) = inner.as_ref()
                    && let Some(target) = env.addr_of.get(loc)
                    && trail.push(*loc)
                {
                    let res = self.eval_place_num_range_inner(target, env, trail);
                    trail.pop();
                    return res;
                }
                self.eval_place_num_range_inner(inner, env, trail)
            }
            Place::Field { base, field } => {
                if self.is_this_place(base) {
                    return env
                        .obj_field_num_ranges
                        .get(&(0, field.clone(), None))
                        .cloned();
                }
                if let Some(oid) = self.place_obj_id(base, env) {
                    return env
                        .obj_field_num_ranges
                        .get(&(oid, field.clone(), None))
                        .cloned();
                }
                None
            }
            Place::Index { base, .. } => self.eval_place_num_range_inner(base, env, trail),
        }
    }

    fn eval_place_inner(
        &mut self,
        place: &Place,
        env: &AbsEnv,
        span: (u32, u32),
        trail: &mut LocalTrail,
    ) -> ValueEffect {
        if let Some(path) = self.place_expr_path(place) {
            if let Some((Some(eff), _)) = lookup_numeric_limit_range(&path) {
                return eff;
            }
            if let Some(mask) = lookup_source_expr_flex(self.module.language, &path) {
                return tainted_from_mask(mask);
            }
        }

        match place {
            Place::UnionAlias(inner) => self.eval_place_inner(inner, env, span, trail),
            Place::Local(loc) => {
                let eff = env
                    .locals
                    .get(loc.index())
                    .cloned()
                    .unwrap_or(ValueEffect::Unknown);
                // If this local is a pointer alias (`char *data = local_buf`) and the
                // underlying buffer was tainted by a buffer-write call, surface that taint.
                if !eff.is_tainted()
                    && let Some(Place::Local(base_loc)) = env.ptr_base.get(loc)
                    && let Some(base_eff) = env.locals.get(base_loc.index())
                    && base_eff.is_tainted()
                {
                    return base_eff.clone();
                }
                eff
            }
            Place::Global(gid) => {
                let g = &self.module.globals[gid.index()];
                let gname = &g.name;
                if let Some(mask) = lookup_source_expr_flex(self.module.language, gname) {
                    return tainted_from_mask(mask);
                }
                if let Some(eff) = env.local_globals.get(gname) {
                    return eff.clone();
                }
                // Only fold compile-time `is_const == true` globals so mutable global flags
                // (`static int flag = 0;`) are NEVER falsely pruned during summary extraction.
                if g.is_const {
                    if let Some(ref init) = g.init_const
                        && let Some(eff) = const_operand_to_effect(init)
                    {
                        return eff;
                    }
                    if let Some(ws) = self.ws
                        && let Some(init) = ws
                            .global_init_effects
                            .get(&(self.module.file_id, gname.clone()))
                    {
                        return init.clone();
                    }
                }
                ValueEffect::GlobalRead(gname.clone())
            }
            Place::Deref(inner) => {
                self.check_null_deref_place(inner, env, span);
                if let Some(p_idx) = self.place_as_param(inner, env) {
                    if let Some(written) = env.param_deref.get(&p_idx) {
                        return written.clone();
                    }
                    if !env.written_deref_params.contains(&p_idx) {
                        self.push_fault_template(
                            ParamFaultTemplate::UninitRead {
                                param_idx: p_idx,
                                span,
                            },
                            env,
                        );
                    }
                    if let Place::Local(loc) = inner.as_ref()
                        && self
                            .func
                            .locals
                            .get(loc.index())
                            .is_some_and(|l| l.is_ref_param)
                    {
                        return ValueEffect::Param(p_idx);
                    }
                    return ValueEffect::DerefParam(p_idx);
                }
                if let Place::Local(loc) = inner.as_ref()
                    && let Some(target) = env.addr_of.get(loc)
                    && trail.push(*loc)
                {
                    let res = self.eval_place_inner(target, env, span, trail);
                    trail.pop();
                    return res;
                }
                self.eval_place_inner(inner, env, span, trail)
            }
            Place::Field { base, field } => {
                if self.is_this_place(base) {
                    if let Some(found) = lookup_obj_field(&env.obj_fields, 0, field) {
                        return found;
                    }
                    return ValueEffect::ThisFieldRead(field.clone());
                }
                if let Some(oid) = self.place_obj_id(base, env)
                    && let Some(found) = lookup_obj_field(&env.obj_fields, oid, field)
                {
                    return found;
                }
                let base_eff = self.eval_place_inner(base, env, span, trail);
                if base_eff.is_tainted() {
                    return base_eff;
                }
                ValueEffect::Unknown
            }
            Place::Index { base, index } => {
                let idx_eff = self.eval_operand_inner(index, env, span, trail);
                let const_idx = match idx_eff {
                    ValueEffect::ConstInt(n, _) => i64::try_from(n).ok(),
                    _ => None,
                };
                self.check_oob_access(base, &idx_eff, false, env, span);

                if let Some((field, _)) = self.extract_this_field(base) {
                    let fkey = format_field_key(&field, const_idx);
                    if let Some(found) = lookup_obj_field(&env.obj_fields, 0, &fkey) {
                        return found;
                    }
                    return ValueEffect::ThisFieldRead(fkey);
                }
                if let Place::Field {
                    base: obj_base,
                    field,
                } = base.as_ref()
                    && let Some(oid) = self.place_obj_id(obj_base, env)
                {
                    let fkey = format_field_key(field, const_idx);
                    if let Some(found) = lookup_obj_field(&env.obj_fields, oid, &fkey) {
                        return found;
                    }
                }
                if let Some(oid) = self.place_obj_id(base, env) {
                    let key = match &idx_eff {
                        ValueEffect::ConstStr(s) => s.clone(),
                        _ => format_field_key("*", const_idx),
                    };
                    if let Some(found) = lookup_obj_field(&env.obj_fields, oid, &key) {
                        return found;
                    }
                }

                let base_eff = self.eval_place_inner(base, env, span, trail);
                match base_eff {
                    t @ ValueEffect::Tainted { .. } => t,
                    ValueEffect::Param(p) => ValueEffect::Param(p),
                    ValueEffect::GlobalRead(g) => ValueEffect::GlobalRead(g),
                    ValueEffect::ThisFieldRead(f) => ValueEffect::ThisFieldRead(f),
                    _ => ValueEffect::Unknown,
                }
            }
        }
    }

    pub(super) fn eval_binop(
        &mut self,
        dest: LocalId,
        bin: BinOpArgs<'_>,
        env: &mut AbsEnv,
        span: (u32, u32),
    ) -> ValueEffect {
        let lv = self.eval_operand(bin.left, env, span);
        let rv = self.eval_operand(bin.right, env, span);

        // Track boolean flag comparison (`flag == 1`, `flag != 0`, `flag == true`, `flag == false`).
        if matches!(bin.op, BinOp::Eq | BinOp::Ne) {
            let l_flag = self.extract_cond_flag(bin.left, &lv, env);
            let r_flag = self.extract_cond_flag(bin.right, &rv, env);
            let const_truth = |eff: &ValueEffect| match eff {
                ValueEffect::ConstBool(b) => Some(*b),
                ValueEffect::ConstInt(n, _) => Some(*n != 0),
                _ => None,
            };
            if let (Some((fname, pol)), Some(ct)) = (l_flag, const_truth(&rv)) {
                let effective = if (bin.op == BinOp::Eq) == ct {
                    pol
                } else {
                    !pol
                };
                env.cond_flags.insert(dest, (fname, effective));
            } else if let (Some(ct), Some((fname, pol))) = (const_truth(&lv), r_flag) {
                let effective = if (bin.op == BinOp::Eq) == ct {
                    pol
                } else {
                    !pol
                };
                env.cond_flags.insert(dest, (fname, effective));
            }
        }

        // Pointer arithmetic provenance (`data + dataLen`, `buf + offset`): record immediate base!
        if matches!(bin.op, BinOp::Add | BinOp::Sub)
            && let Operand::Copy(place) = bin.left
            && let Some(base) = self.resolve_pointer_base_place(place, env)
        {
            env.ptr_base.insert(dest, base);
        }

        // DivByZero & IntOverflow fault templates across params, globals, and fields.
        self.check_numeric_binop_faults(&bin, &lv, &rv, env, span);

        // C++ `cin >> data` stream extraction into a local/ref/global!
        if bin.op == BinOp::Shr && lv.is_tainted() {
            self.apply_out_arg_write(bin.right, lv.clone(), env, span);
            return lv;
        }

        // Track linear scaling `param * const` or `const * param` for allocator capacity inference.
        if bin.op == BinOp::Mul {
            match (&lv, &rv) {
                (ValueEffect::Param(p), ValueEffect::ConstInt(c, _))
                | (ValueEffect::ConstInt(c, _), ValueEffect::Param(p))
                    if *c > 0 =>
                {
                    if let Ok(scale) = u32::try_from(*c) {
                        env.param_scales.insert(dest, (*p, scale));
                    }
                }
                _ => {}
            }
        }

        // String concatenation (`+` on strings or `BinOp::Concat`).
        if bin.op == BinOp::Concat
            || (bin.op == BinOp::Add
                && (matches!(bin.ty, MirType::Str)
                    || matches!(lv, ValueEffect::ConstStr(_))
                    || matches!(rv, ValueEffect::ConstStr(_))))
        {
            return self.combine_two_string_effects(lv, rv);
        }

        // Propagate numeric ranges through simple arithmetic (`+`, `-`, `*`).
        if matches!(bin.op, BinOp::Add | BinOp::Sub | BinOp::Mul)
            && let (Some(lnr), Some(rnr)) = (
                self.eval_operand_num_range(bin.left, env),
                self.eval_operand_num_range(bin.right, env),
            )
        {
            let res_ty = if bin.ty.is_numeric() {
                bin.ty.clone()
            } else {
                lnr.ty.clone()
            };
            let (lo, hi) = match bin.op {
                BinOp::Add => (lnr.lo.saturating_add(rnr.lo), lnr.hi.saturating_add(rnr.hi)),
                BinOp::Sub => (lnr.lo.saturating_sub(rnr.hi), lnr.hi.saturating_sub(rnr.lo)),
                BinOp::Mul => {
                    let p1 = lnr.lo.saturating_mul(rnr.lo);
                    let p2 = lnr.lo.saturating_mul(rnr.hi);
                    let p3 = lnr.hi.saturating_mul(rnr.lo);
                    let p4 = lnr.hi.saturating_mul(rnr.hi);
                    (p1.min(p2).min(p3).min(p4), p1.max(p2).max(p3).max(p4))
                }
                _ => (i128::MIN, i128::MAX),
            };
            env.local_num_ranges.insert(
                dest,
                NumRangeEffect {
                    lo,
                    hi,
                    ty: res_ty,
                    external: lnr.external || rnr.external,
                    may_be_zero: lo <= 0 && hi >= 0,
                },
            );
        }

        // Constant integer / boolean folding.
        match (bin.op, &lv, &rv) {
            (BinOp::Add, ValueEffect::ConstInt(a, t), ValueEffect::ConstInt(b, _)) => {
                return ValueEffect::ConstInt(a.wrapping_add(*b), t.clone());
            }
            (BinOp::Sub, ValueEffect::ConstInt(a, t), ValueEffect::ConstInt(b, _)) => {
                return ValueEffect::ConstInt(a.wrapping_sub(*b), t.clone());
            }
            (BinOp::Mul, ValueEffect::ConstInt(a, t), ValueEffect::ConstInt(b, _)) => {
                return ValueEffect::ConstInt(a.wrapping_mul(*b), t.clone());
            }
            (BinOp::Div, ValueEffect::ConstInt(a, t), ValueEffect::ConstInt(b, _)) if *b != 0 => {
                return ValueEffect::ConstInt(a.wrapping_div(*b), t.clone());
            }
            (BinOp::Mod, ValueEffect::ConstInt(a, t), ValueEffect::ConstInt(b, _)) if *b != 0 => {
                return ValueEffect::ConstInt(a.wrapping_rem(*b), t.clone());
            }
            (BinOp::Eq, ValueEffect::ConstInt(a, _), ValueEffect::ConstInt(b, _)) => {
                return ValueEffect::ConstBool(a == b);
            }
            (BinOp::Ne, ValueEffect::ConstInt(a, _), ValueEffect::ConstInt(b, _)) => {
                return ValueEffect::ConstBool(a != b);
            }
            (BinOp::Lt, ValueEffect::ConstInt(a, _), ValueEffect::ConstInt(b, _)) => {
                return ValueEffect::ConstBool(a < b);
            }
            (BinOp::Le, ValueEffect::ConstInt(a, _), ValueEffect::ConstInt(b, _)) => {
                return ValueEffect::ConstBool(a <= b);
            }
            (BinOp::Gt, ValueEffect::ConstInt(a, _), ValueEffect::ConstInt(b, _)) => {
                return ValueEffect::ConstBool(a > b);
            }
            (BinOp::Ge, ValueEffect::ConstInt(a, _), ValueEffect::ConstInt(b, _)) => {
                return ValueEffect::ConstBool(a >= b);
            }
            _ => {}
        }

        if lv.is_tainted() || rv.is_tainted() {
            return lv.join(&rv);
        }
        if matches!(
            bin.op,
            BinOp::NullCoalesce | BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Mod
        ) {
            return lv.join(&rv);
        }
        ValueEffect::Unknown
    }

    /// Returns the immediate pointer/buffer base `Place` for pointer arithmetic (`p + off`).
    /// Preserves intermediate pointer locals (`data` in `char *data = buf; data + len`) so
    /// buffer writes update every pointer variable along the alias chain.
    fn resolve_pointer_base_place(&self, place: &Place, env: &AbsEnv) -> Option<Place> {
        match place {
            Place::Local(loc) => {
                if self.is_pointer_or_buffer_local(*loc, env)
                    || env.ptr_base.contains_key(loc)
                    || env.addr_of.contains_key(loc)
                {
                    return Some(Place::Local(*loc));
                }
                None
            }
            Place::Global(gid) => {
                let g = self.module.globals.get(gid.index())?;
                matches!(g.ty, MirType::Ptr { .. } | MirType::Str | MirType::Unknown)
                    .then(|| Place::Global(*gid))
            }
            Place::Field { .. } => Some(place.clone()),
            Place::UnionAlias(inner) | Place::Deref(inner) => {
                self.resolve_pointer_base_place(inner, env)
            }
            Place::Index { base, .. } => self.resolve_pointer_base_place(base, env),
        }
    }

    pub(super) fn eval_string_concat(
        &mut self,
        parts: &[Operand],
        env: &AbsEnv,
        span: (u32, u32),
    ) -> ValueEffect {
        let mut acc: Option<ValueEffect> = None;
        for op in parts {
            let eff = self.eval_operand(op, env, span);
            acc = Some(match acc {
                None => eff,
                Some(prev) => self.combine_two_string_effects(prev, eff),
            });
        }
        acc.unwrap_or(ValueEffect::ConstStr(String::new()))
    }

    fn combine_two_string_effects(&self, left: ValueEffect, right: ValueEffect) -> ValueEffect {
        match (left, right) {
            (ValueEffect::ConstStr(mut a), ValueEffect::ConstStr(b)) => {
                append_capped(&mut a, &b);
                ValueEffect::ConstStr(a)
            }
            (ValueEffect::ConstStr(pre), ValueEffect::Param(p)) => ValueEffect::ParamTransformed {
                param_idx: p,
                clear_hazards: 0,
                charset: None,
                prefix: cap_str(pre),
                suffix: String::new(),
                numeric_cast: None,
            },
            (ValueEffect::Param(p), ValueEffect::ConstStr(suf)) => ValueEffect::ParamTransformed {
                param_idx: p,
                clear_hazards: 0,
                charset: None,
                prefix: String::new(),
                suffix: cap_str(suf),
                numeric_cast: None,
            },
            (
                ValueEffect::ConstStr(mut pre),
                ValueEffect::ParamTransformed {
                    param_idx,
                    clear_hazards,
                    charset,
                    prefix,
                    suffix,
                    numeric_cast,
                },
            ) => {
                append_capped(&mut pre, &prefix);
                ValueEffect::ParamTransformed {
                    param_idx,
                    clear_hazards,
                    charset,
                    prefix: pre,
                    suffix,
                    numeric_cast,
                }
            }
            (
                ValueEffect::ParamTransformed {
                    param_idx,
                    clear_hazards,
                    charset,
                    prefix,
                    mut suffix,
                    numeric_cast,
                },
                ValueEffect::ConstStr(suf),
            ) => {
                append_capped(&mut suffix, &suf);
                ValueEffect::ParamTransformed {
                    param_idx,
                    clear_hazards,
                    charset,
                    prefix,
                    suffix,
                    numeric_cast,
                }
            }
            (ValueEffect::ConstStr(pre), ValueEffect::ThisFieldRead(field)) => {
                ValueEffect::ThisFieldTemplate {
                    field,
                    prefix: cap_str(pre),
                    suffix: String::new(),
                }
            }
            (ValueEffect::ThisFieldRead(field), ValueEffect::ConstStr(suf)) => {
                ValueEffect::ThisFieldTemplate {
                    field,
                    prefix: String::new(),
                    suffix: cap_str(suf),
                }
            }
            (
                ValueEffect::ConstStr(mut pre),
                ValueEffect::ThisFieldTemplate {
                    field,
                    prefix,
                    suffix,
                },
            ) => {
                append_capped(&mut pre, &prefix);
                ValueEffect::ThisFieldTemplate {
                    field,
                    prefix: pre,
                    suffix,
                }
            }
            (
                ValueEffect::ThisFieldTemplate {
                    field,
                    prefix,
                    mut suffix,
                },
                ValueEffect::ConstStr(suf),
            ) => {
                append_capped(&mut suffix, &suf);
                ValueEffect::ThisFieldTemplate {
                    field,
                    prefix,
                    suffix,
                }
            }
            (l, r) => l.join(&r),
        }
    }
}
