//! Address-of, allocation, arithmetic/comparison/unary/format evaluation,
//! and store execution for [`FnAnalyzer`].

use ironoak_hir::{BinOp, UnaryOp};
use maple_abi::ALL_INJECTION_HAZ;
use maple_dataflow::oracle::SinkGrammar;
use maple_lower::catalog;
use maple_value::smt::{CmpOp, LinearExpr, SmtAtom, SmtVar};

use crate::ir::{AllocKind, LocalId, MirType, Operand, Place};
use crate::state::numeric::{PrimitiveBound, float_to_i128_sat, resolve_primitive_type_bound};
use crate::state::{
    FloatState, InitState, MAX_ALLOWLIST_ENTRIES, MirVal, NumInterval, NumericFault, PredOrigin,
    PtrVal, RegionLife, StrDomain,
};

use super::exec::ExecState;
use super::helpers::{
    flip_cmp, format_str_domain, i64_type, resolve_numeric_parser_type, simple_type_name, u64_type,
};
use super::{
    BinOpSpec, FnAnalyzer, MAX_SAFE_ALLOC_BYTES, MirTraceStep, RULE_FORMAT_STRING,
    RULE_HARDCODED_SECRET, RULE_TLS_BYPASS, RULE_UNCONTROLLED_ALLOC, SinkCheckSpec,
};

/// Minimum provably-constant element/capacity count flagged as excessive (`CWE-789`).
pub(super) const EXCESSIVE_CONST_ALLOC_COUNT: i128 = 100_000_000;

/// Returns `true` for memory-managed languages where `new` / array / object allocation
/// never returns `null` (throwing OOM / exception instead of returning a null pointer).
fn is_managed_language(lang: &str) -> bool {
    matches!(
        lang,
        "java"
            | "csharp"
            | "kotlin"
            | "swift"
            | "python"
            | "javascript"
            | "typescript"
            | "ruby"
            | "php"
            | "php_only"
    )
}

impl<'a> FnAnalyzer<'a> {
    pub(super) fn eval_addr_of(
        &self,
        place: &Place,
        state: &mut ExecState,
        span: (u32, u32),
    ) -> MirVal {
        // Read raw without emitting UninitializedRead (`&uninit_var` is valid in C/C++).
        let cur_val = match place {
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
        };

        let kind = match place.root_global() {
            Some(_) => AllocKind::Static,
            None => AllocKind::Stack,
        };
        let elem_bytes = cur_val.ty.byte_width().unwrap_or(8).max(1);
        let ptr_ty = MirType::Ptr {
            elem_bits: u8::try_from(elem_bytes * 8).ok(),
        };

        let saved_str_dom = if self.module.language == "rust"
            && (cur_val.str_dom.source_bits != 0 || cur_val.str_dom.exact_lit.is_some())
        {
            Some(cur_val.str_dom.clone())
        } else {
            None
        };
        if let Some(rid) = state.mir.alloc_region(
            kind,
            elem_bytes,
            Some(NumInterval::exact(1, u64_type())),
            Some(NumInterval::exact(i128::from(elem_bytes), u64_type())),
            None,
            span,
        ) {
            if cur_val.init != InitState::Uninit {
                let zero = NumInterval::exact(0, i64_type());
                state.mir.regions[rid.index()].write_elem(&zero, cur_val);
                state.mir.regions[rid.index()].init = InitState::Init;
            }
            state.addr_aliases.insert(rid, place.clone());
            let mut out = MirVal::from_ptr(PtrVal::new(rid), ptr_ty);
            if let Some(sd) = saved_str_dom {
                out.str_dom = sd;
            }
            out
        } else {
            MirVal::unknown(ptr_ty)
        }
    }

    pub(super) fn eval_alloc(
        &mut self,
        kind: AllocKind,
        count_op: &Operand,
        elem_bytes: u32,
        class_name: Option<&str>,
        state: &mut ExecState,
        span: (u32, u32),
    ) -> MirVal {
        let (count_val, fault) = self.eval_operand(count_op, state, span);
        if let Some(f) = fault {
            self.emit_mem_fault(f, span, state);
        }
        let count_val = self.resolve_operand_bound(count_op, count_val);

        let eb = elem_bytes.max(1);
        let cap_elems = if count_val.num.is_known {
            Some(count_val.num.clone())
        } else {
            None
        };
        let cap_bytes = cap_elems.as_ref().map(|c| {
            NumInterval::range(
                c.lo.saturating_mul(i128::from(eb)),
                c.hi.saturating_mul(i128::from(eb)),
                u64_type(),
                c.external,
            )
        });

        // Uncontrolled / excessive allocation check (`RULE_UNCONTROLLED_ALLOC = 40`, CWE-789).
        if matches!(
            kind,
            AllocKind::Malloc | AllocKind::NewArray | AllocKind::Object
        ) {
            self.check_uncontrolled_alloc_count(&count_val, eb, None, state, span);
        }

        let clean_cls = class_name.map(|c| simple_type_name(c).to_string());
        let rid = state
            .mir
            .alloc_region(kind, eb, cap_elems, cap_bytes, clean_cls.clone(), span);
        let Some(rid) = rid else {
            return MirVal::unknown(MirType::Ptr { elem_bits: None });
        };
        if let Some(raw_cls) = class_name
            && !raw_cls.trim().is_empty()
        {
            state
                .region_raw_class
                .insert(rid, raw_cls.trim().to_string());
        }

        // Seed object fields from class declarations & constructor field initializers.
        if kind == AllocKind::Object
            && let Some(ref cls) = clean_cls
        {
            for m in self.modules {
                if let Some(cmeta) = m.classes.iter().find(|c| &c.name == cls) {
                    for (fname, fty, init_op) in &cmeta.fields {
                        let fv = match init_op {
                            Some(op) => state.mir.eval_operand(op, self.module).0,
                            None => MirVal::unknown(fty.clone()),
                        };
                        state.mir.regions[rid.index()].write_field(fname.clone(), fv);
                    }
                    break;
                }
            }
            for ((c, fkey), eff) in &self.summaries.class_field_inits {
                if c == cls {
                    let fv = self.effect_to_val(eff, &mut state.mir, span);
                    state.mir.regions[rid.index()].write_field(fkey.clone(), fv);
                }
            }
            state.mir.regions[rid.index()].init = InitState::Init;
        }

        let ptr_ty = if kind == AllocKind::Object {
            MirType::Aggregate
        } else {
            MirType::Ptr {
                elem_bits: u8::try_from(eb * 8).ok(),
            }
        };
        let mut out = MirVal::from_ptr(PtrVal::new(rid), ptr_ty);
        // Managed-language non-null Alloc invariant: `new T[n]` / `new Obj()` never returns `null`.
        if is_managed_language(self.module.language) {
            out.may_be_null = false;
            out.definitely_null = false;
            state.mir.regions[rid.index()].life = RegionLife::Alive;
            state.mir.regions[rid.index()].init = InitState::Init;
        }
        out
    }

    pub(super) fn eval_binary_op(
        &mut self,
        dest: LocalId,
        spec: BinOpSpec<'_>,
        state: &mut ExecState,
    ) -> MirVal {
        let BinOpSpec {
            op,
            left,
            right,
            ty,
            span,
        } = spec;
        let (lv, lfault) = self.eval_operand(left, state, span);
        if let Some(f) = lfault {
            self.emit_mem_fault(f, span, state);
        }
        let lv = self.resolve_operand_bound(left, lv);
        let (rv, rfault) = self.eval_operand(right, state, span);
        if let Some(f) = rfault {
            self.emit_mem_fault(f, span, state);
        }
        let rv = self.resolve_operand_bound(right, rv);

        // C++ stream extraction `cin >> data` propagates taint into RHS place.
        if op == BinOp::Shr && lv.str_dom.source_bits != 0 {
            if let Operand::Copy(rhs_place) = right {
                let mut tval = lv.clone();
                tval.num.external = true;
                let _ = self.write_place_exec(rhs_place, tval, span, state);
            }
            return lv;
        }

        // Comparisons & relational/string/regex predicates.
        if matches!(
            op,
            BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
                | BinOp::In
                | BinOp::NotIn
                | BinOp::Is
                | BinOp::IsNot
                | BinOp::RegexMatch
                | BinOp::RegexNotMatch
        ) {
            if let Some(f) = state
                .obligations
                .check_cmp(op, (left, &lv), (right, &rv), span)
            {
                self.emit_obligation_finding(f, state);
            }
            return self.eval_comparison(op, left, &lv, right, &rv, state);
        }

        // Logical And / Or combining PredOrigins.
        if matches!(op, BinOp::And | BinOp::Or) {
            if op == BinOp::Or
                && let Some(val) = super::polyglot_ops::preserve_short_circuit_or_val(
                    self.module.language,
                    &lv,
                    &rv,
                )
            {
                return val;
            }
            let (num, _) = NumInterval::eval_binop(op, &lv.num, &rv.num, MirType::Bool);
            let mut out = MirVal::unknown(MirType::Bool);
            out.num = num;
            out.str_dom = StrDomain::numeric_clean();
            if let (Some(lp), Some(rp)) = (&lv.pred_origin, &rv.pred_origin) {
                out.pred_origin = Some(if op == BinOp::And {
                    PredOrigin::And(Box::new(lp.clone()), Box::new(rp.clone()))
                } else {
                    PredOrigin::Or(Box::new(lp.clone()), Box::new(rp.clone()))
                });
            }
            return out;
        }

        // Null coalescing (`a ?? b`).
        if op == BinOp::NullCoalesce {
            if lv.definitely_null {
                return rv;
            }
            if !lv.may_be_null {
                return lv;
            }
            return lv.join(&rv);
        }

        // Pointer arithmetic (`ptr + offset` / `ptr - offset`).
        if matches!(op, BinOp::Add | BinOp::Sub) {
            if let Some(ref ptr) = lv.ptr
                && rv.ptr.is_none()
                && !matches!(rv.ty, MirType::Str)
                && rv.str_dom.exact_lit.is_none()
            {
                let moved = if op == BinOp::Add {
                    ptr.add_offset(&rv.num)
                } else {
                    ptr.sub_offset(&rv.num)
                };
                let mut out = lv.clone();
                out.ptr = Some(moved);
                return out;
            }
            if op == BinOp::Add
                && let Some(ref ptr) = rv.ptr
                && lv.ptr.is_none()
                && !matches!(lv.ty, MirType::Str)
                && lv.str_dom.exact_lit.is_none()
            {
                let mut out = rv.clone();
                out.ptr = Some(ptr.add_offset(&lv.num));
                return out;
            }
        }

        // Python `pathlib.Path / segment` operator overloading (NOT integer division!).
        if self.module.language == "python"
            && op == BinOp::Div
            && (matches!(lv.ty, MirType::Str)
                || matches!(rv.ty, MirType::Str)
                || lv.str_dom.exact_lit.is_some()
                || rv.str_dom.exact_lit.is_some()
                || (lv.str_dom.source_bits != 0 && !lv.ty.is_numeric())
                || (rv.str_dom.source_bits != 0 && !rv.ty.is_numeric())
                || lv
                    .ptr
                    .as_ref()
                    .and_then(|p| state.mir.regions.get(p.region.index()))
                    .and_then(|r| r.class_name.as_deref())
                    .is_some_and(|c| c.eq_ignore_ascii_case("path")))
        {
            let mut out = MirVal::unknown(MirType::Str);
            out.str_dom = StrDomain::concat(&[
                state.mir.resolve_str_domain(&lv),
                StrDomain::constant("/"),
                state.mir.resolve_str_domain(&rv),
            ]);
            if let Some(rid) = state.mir.alloc_region(
                AllocKind::Object,
                1,
                None,
                None,
                Some("Path".to_string()),
                span,
            ) {
                out.ptr = Some(PtrVal::new(rid));
            }
            return out;
        }

        // String concatenation (`BinOp::Concat`, or `BinOp::Add` on strings outside PHP).
        let is_php = matches!(self.module.language, "php" | "php_only");
        let is_str_add = op == BinOp::Concat
            || (op == BinOp::Add
                && !is_php
                && !ty.is_numeric()
                && (matches!(ty, MirType::Str)
                    || matches!(lv.ty, MirType::Str)
                    || matches!(rv.ty, MirType::Str)
                    || lv.str_dom.exact_lit.is_some()
                    || rv.str_dom.exact_lit.is_some()));

        if is_str_add {
            let mut out = MirVal::unknown(MirType::Str);
            out.str_dom = StrDomain::concat(&[
                state.mir.resolve_str_domain(&lv),
                state.mir.resolve_str_domain(&rv),
            ]);
            out.propagate_conf_from(&[&lv, &rv]);
            return out;
        }

        // Floating-point arithmetic.
        if ty.is_float() || lv.flt.is_some() || rv.flt.is_some() {
            let lift_float = |v: &MirVal| -> FloatState {
                v.flt.clone().unwrap_or_else(|| {
                    let mut f = if v.num.is_known {
                        FloatState::range(v.num.lo as f64, v.num.hi as f64, v.num.external)
                    } else {
                        FloatState::top(v.num.external || v.str_dom.source_bits != 0)
                    };
                    if v.num.non_zero {
                        f.may_be_zero = false;
                    }
                    f
                })
            };
            let lf = lift_float(&lv);
            let rf = lift_float(&rv);
            let (mut fres, nfault) = FloatState::eval_binop(op, &lf, &rf);
            bump_f32_ulp_overflow(op, &lf, &rf, &mut fres);
            if let Some(nf) = nfault {
                let div_zero_external = rf.external || rf.val == Some(0.0);
                let extra = if matches!(nf, NumericFault::DivByZero { .. }) && rv.flt.is_none() {
                    rv.num
                        .sym
                        .as_ref()
                        .map(|s| {
                            vec![SmtAtom::LinearCmp {
                                lhs: LinearExpr::from_var(SmtVar(s.clone())),
                                op: CmpOp::Eq,
                                rhs: 0,
                            }]
                        })
                        .unwrap_or_default()
                } else {
                    Vec::new()
                };
                if div_zero_external && state.mir.is_fault_feasible(&extra) {
                    self.emit_numeric_fault_unchecked(nf, span, state);
                } else if div_zero_external {
                    self.refuted_count += 1;
                }
            }
            let out_ty = if ty.is_float() {
                ty.clone()
            } else {
                MirType::Float { bits: 64 }
            };
            let mut out = MirVal::unknown(out_ty);
            out.num.external = fres.external;
            out.flt = Some(fres);
            // Universal numeric type theorem: arithmetic produces numeric-clean strings.
            out.str_dom = StrDomain::numeric_clean();
            return out;
        }

        // Integer arithmetic (`Add`, `Sub`, `Mul`, `Div`, `Mod`, bitwise, shifts).
        let eff_ty = if matches!(right, Operand::ConstInt(_, _))
            && let (MirType::Int { bits: lb, .. }, MirType::Int { bits: tb, .. }) = (&lv.ty, &ty)
            && lb < tb
        {
            lv.ty.clone()
        } else if ty.is_int() {
            ty.clone()
        } else if let Operand::Copy(Place::Local(id)) = left
            && let Some(loc) = self.func.locals.get(id.index())
            && loc.ty.is_int()
        {
            loc.ty.clone()
        } else {
            ty.clone()
        };
        let (res_num, nfault) = NumInterval::eval_binop(op, &lv.num, &rv.num, eff_ty);
        if let Some(nf) = nfault {
            let extra_atoms = match &nf {
                NumericFault::DivByZero { .. } => rv
                    .num
                    .sym
                    .as_ref()
                    .map(|s| {
                        vec![SmtAtom::LinearCmp {
                            lhs: LinearExpr::from_var(SmtVar(s.clone())),
                            op: CmpOp::Eq,
                            rhs: 0,
                        }]
                    })
                    .unwrap_or_default(),
                _ => Vec::new(),
            };
            let should_report = nf.is_definite()
                || match &nf {
                    NumericFault::DivByZero { .. } => {
                        rv.num.is_definitely_zero() || rv.num.external
                    }
                    NumericFault::IntOverflow {
                        min, max, ty_max, ..
                    } => *min > *ty_max || (lv.num.external || rv.num.external) && *max > *ty_max,
                    NumericFault::IntUnderflow {
                        min, max, ty_min, ..
                    } => *max < *ty_min || (lv.num.external || rv.num.external) && *min < *ty_min,
                    NumericFault::InvalidShift { .. } => {
                        lv.num.external || rv.num.external || rv.num.is_known
                    }
                    NumericFault::NarrowingTruncation { .. } => lv.num.external,
                };
            if should_report && state.mir.is_fault_feasible(&extra_atoms) {
                self.emit_numeric_fault_unchecked(nf, span, state);
            } else if should_report {
                self.refuted_count += 1;
            }
        }

        // Track relational linear expressions (`a + b`, `a - b`, `k * a`, `a / 1`) for SMT bounds proofs.
        if let (Some(le), Some(re)) = (
            state.operand_linear_expr(left, self.module),
            state.operand_linear_expr(right, self.module),
        ) {
            let combined = match op {
                BinOp::Add => le.add(&re),
                BinOp::Sub => le.sub(&re),
                BinOp::Mul => {
                    if let Some(c) = rv.num.exact_val() {
                        crate::state::scale_or_div_linear(&le, BinOp::Mul, c)
                    } else if let Some(c) = lv.num.exact_val() {
                        crate::state::scale_or_div_linear(&re, BinOp::Mul, c)
                    } else {
                        None
                    }
                }
                BinOp::Div => rv
                    .num
                    .exact_val()
                    .and_then(|c| crate::state::scale_or_div_linear(&le, BinOp::Div, c)),
                _ => None,
            };
            if let Some(expr) = combined {
                state.linear_exprs.insert(dest, expr);
            }
        }

        let res_ty = if ty.is_numeric() {
            ty.clone()
        } else if res_num.ty.is_numeric() {
            res_num.ty.clone()
        } else {
            MirType::Int {
                bits: 64,
                signed: true,
            }
        };
        let mut out = MirVal::unknown(res_ty);
        out.num = res_num;
        // Universal numeric type theorem: numeric arithmetic clears all string injection hazards!
        out.str_dom = StrDomain::numeric_clean();
        if (lv.ts_must_safe & crate::state::TS_LINEAR_LEN) != 0
            && (matches!(op, BinOp::Sub | BinOp::Div | BinOp::Mod | BinOp::BitAnd)
                && rv.num.is_known
                && rv.num.lo >= 0
                || op == BinOp::Add && rv.num.exact_val().is_some_and(|c| c.abs() <= 1024))
        {
            out.ts_must_safe |= crate::state::TS_LINEAR_LEN;
        }
        out
    }

    pub(super) fn eval_comparison(
        &self,
        op: BinOp,
        left: &Operand,
        lv: &MirVal,
        right: &Operand,
        rv: &MirVal,
        state: &ExecState,
    ) -> MirVal {
        let mut out = MirVal::unknown(MirType::Bool);
        out.str_dom = StrDomain::numeric_clean();

        // 1. General predicate comparison unwrapping:
        //    `preg_match(...) == 1`, `regexec(...) == 0`, `strcmp(...) != 0`, `indexOf(...) != -1`,
        //    `equals(...) == true`, etc.
        if matches!(
            op,
            BinOp::Eq | BinOp::Ne | BinOp::Ge | BinOp::Lt | BinOp::Gt | BinOp::Le
        ) {
            let extract_const_cmp =
                |operand: &Operand, val: &MirVal| -> (Option<i128>, Option<bool>) {
                    match operand {
                        Operand::ConstBool(b) => (None, Some(*b)),
                        Operand::ConstInt(c, _) => (Some(*c), None),
                        _ if matches!(val.ty, MirType::Bool) => {
                            (None, val.num.exact_val().map(|n| n != 0))
                        }
                        _ => (val.num.exact_val(), None),
                    }
                };
            if let Some(pred) = &lv.pred_origin {
                let (c_int, c_bool) = extract_const_cmp(right, rv);
                if let Some(eff) =
                    crate::state::unwrap_pred_cmp(pred, op, c_int, c_bool, lv.zero_means_true)
                {
                    out.pred_origin = Some(eff);
                    return out;
                }
            }
            if let Some(pred) = &rv.pred_origin
                && let Some(flipped) = flip_cmp(op)
            {
                let (c_int, c_bool) = extract_const_cmp(left, lv);
                if let Some(eff) =
                    crate::state::unwrap_pred_cmp(pred, flipped, c_int, c_bool, rv.zero_means_true)
                {
                    out.pred_origin = Some(eff);
                    return out;
                }
            }

            // 1b. Absolute-value guards (`Math.abs(x) > 0.000001`, `Math.abs((long)data) <= (long)Math.sqrt(MAX)`).
            let extract_const_f64 = |val: &MirVal| -> Option<f64> {
                val.flt
                    .as_ref()
                    .and_then(|f| f.val)
                    .or_else(|| val.num.exact_val().map(|c| c as f64))
            };
            if let Some(abs_place) = lookup_abs_of(left, state)
                && let Some(rhs_f) = extract_const_f64(rv)
            {
                out.pred_origin = Some(PredOrigin::AbsCmp {
                    place: abs_place,
                    op,
                    rhs: rhs_f,
                });
                return out;
            }
            if let Some(abs_place) = lookup_abs_of(right, state)
                && let Some(lhs_f) = extract_const_f64(lv)
                && let Some(flipped) = flip_cmp(op)
            {
                out.pred_origin = Some(PredOrigin::AbsCmp {
                    place: abs_place,
                    op: flipped,
                    rhs: lhs_f,
                });
                return out;
            }
        }

        // 2. Null checks (`p == NULL`, `p != NULL`, `x is None`, `x is not None`).
        let left_is_null = matches!(left, Operand::ConstNull) || lv.definitely_null;
        let right_is_null = matches!(right, Operand::ConstNull) || rv.definitely_null;
        if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Is | BinOp::IsNot) {
            let is_eq = matches!(op, BinOp::Eq | BinOp::Is);
            if right_is_null && let Operand::Copy(lp) = left {
                out.pred_origin = Some(PredOrigin::NullCheck {
                    place: lp.clone(),
                    is_not_null: !is_eq,
                });
                if lv.definitely_null {
                    out.num = NumInterval::exact(i128::from(is_eq), MirType::Bool);
                } else if !lv.may_be_null && lv.ptr.is_some() {
                    out.num = NumInterval::exact(i128::from(!is_eq), MirType::Bool);
                }
                return out;
            }
            if left_is_null && let Operand::Copy(rp) = right {
                out.pred_origin = Some(PredOrigin::NullCheck {
                    place: rp.clone(),
                    is_not_null: !is_eq,
                });
                if rv.definitely_null {
                    out.num = NumInterval::exact(i128::from(is_eq), MirType::Bool);
                } else if !rv.may_be_null && rv.ptr.is_some() {
                    out.num = NumInterval::exact(i128::from(!is_eq), MirType::Bool);
                }
                return out;
            }
        }

        // 3. Membership / substring checks (`'../' in bar`, `bar in ('a', 'b')`).
        if matches!(op, BinOp::In | BinOp::NotIn) {
            let negated = op == BinOp::NotIn;
            if let (Some(needle), Operand::Copy(haystack)) = (&lv.str_dom.exact_lit, right) {
                out.pred_origin = Some(PredOrigin::StrContains {
                    place: haystack.clone(),
                    needle: needle.clone(),
                    negated,
                });
                return out;
            }
            if let Operand::Copy(elem_place) = left
                && let Some(lits) = extract_const_string_allowlist(rv, state)
            {
                out.pred_origin = Some(PredOrigin::StrInAllowlist {
                    place: elem_place.clone(),
                    literals: lits,
                    negated,
                });
                return out;
            }
            return out;
        }

        // 4. Regex match binary ops (`x =~ /pat/`, `x !~ /pat/`).
        if matches!(op, BinOp::RegexMatch | BinOp::RegexNotMatch) {
            let negated = op == BinOp::RegexNotMatch;
            let pat = rv
                .regex_pat
                .clone()
                .or_else(|| rv.str_dom.exact_lit.clone());
            if let (Operand::Copy(subj), Some(pattern)) = (left, pat) {
                out.pred_origin = Some(PredOrigin::RegexMatch {
                    place: subj.clone(),
                    pattern,
                    negated,
                });
            }
            return out;
        }

        // 5. String equality (`x == "asc"`, `"asc" == x`).
        if matches!(op, BinOp::Eq | BinOp::Ne) {
            let negated = op == BinOp::Ne;
            if let (Operand::Copy(lp), Some(rs)) = (left, &rv.str_dom.exact_lit) {
                out.pred_origin = Some(PredOrigin::StrEq {
                    place: lp.clone(),
                    literal: rs.clone(),
                    negated,
                });
                if let Some(ls) = &lv.str_dom.exact_lit {
                    let eq = ls == rs;
                    out.num = NumInterval::exact(
                        i128::from(if negated { !eq } else { eq }),
                        MirType::Bool,
                    );
                }
                return out;
            }
            if let (Some(ls), Operand::Copy(rp)) = (&lv.str_dom.exact_lit, right) {
                out.pred_origin = Some(PredOrigin::StrEq {
                    place: rp.clone(),
                    literal: ls.clone(),
                    negated,
                });
                return out;
            }
        }

        // 6. Standard numeric comparison (`x < n`, `n <= 5`, `a == b`, `x != 0.0`).
        let (cmp_num, _) = NumInterval::eval_binop(op, &lv.num, &rv.num, MirType::Bool);
        out.num = cmp_num;
        let lhs_place = match left {
            Operand::Copy(p) => Some(p.clone()),
            _ => None,
        };
        let rhs_place = match right {
            Operand::Copy(p) => Some(p.clone()),
            _ => None,
        };
        let extract_cmp_const =
            |cmp_op: BinOp, val: &MirVal, other_is_float: bool| -> Option<(BinOp, i128)> {
                if let Some(fv) = val.flt.as_ref().and_then(|f| f.val) {
                    if !fv.is_finite() {
                        return None;
                    }
                    if fv.fract() == 0.0 && fv >= i64::MIN as f64 && fv <= i64::MAX as f64 {
                        return Some((cmp_op, fv as i128));
                    }
                    if other_is_float {
                        if matches!(cmp_op, BinOp::Gt | BinOp::Ge) && fv > 0.0 && fv < 1.0 {
                            return Some((BinOp::Gt, 0));
                        }
                        if matches!(cmp_op, BinOp::Lt | BinOp::Le) && fv < 0.0 && fv > -1.0 {
                            return Some((BinOp::Lt, 0));
                        }
                        return None;
                    }
                    return match cmp_op {
                        BinOp::Le | BinOp::Lt => Some((BinOp::Le, float_to_i128_sat(fv.floor()))),
                        BinOp::Ge | BinOp::Gt => Some((BinOp::Ge, float_to_i128_sat(fv.ceil()))),
                        _ => None,
                    };
                }
                val.num.exact_val().map(|c| (cmp_op, c))
            };

        if lhs_place.is_some() {
            let lhs_is_float = lv.ty.is_float() || lv.flt.is_some();
            let (eff_op, rhs_const) = match extract_cmp_const(op, rv, lhs_is_float) {
                Some((eo, c)) => (eo, Some(c)),
                None => (op, None),
            };
            out.pred_origin = Some(PredOrigin::Cmp {
                op: eff_op,
                lhs: lhs_place,
                rhs_const,
                rhs_place,
                rhs_str: rv.str_dom.exact_lit.clone(),
            });
        } else if rhs_place.is_some()
            && let Some(flipped) = flip_cmp(op)
        {
            let rhs_is_float = rv.ty.is_float() || rv.flt.is_some();
            let (eff_op, rhs_const) = match extract_cmp_const(flipped, lv, rhs_is_float) {
                Some((eo, c)) => (eo, Some(c)),
                None => (flipped, None),
            };
            out.pred_origin = Some(PredOrigin::Cmp {
                op: eff_op,
                lhs: rhs_place,
                rhs_const,
                rhs_place: None,
                rhs_str: lv.str_dom.exact_lit.clone(),
            });
        }
        out
    }

    pub(super) fn eval_unary_op(
        &mut self,
        dest: LocalId,
        op: UnaryOp,
        operand: &Operand,
        ty: &MirType,
        state: &mut ExecState,
        span: (u32, u32),
    ) -> MirVal {
        let (inner, fault) = self.eval_operand(operand, state, span);
        if let Some(f) = fault {
            self.emit_mem_fault(f, span, state);
        }

        if op == UnaryOp::Not {
            state.negated_operands.insert(dest, operand.clone());
            let (num, _) = NumInterval::eval_unary(UnaryOp::Not, &inner.num, MirType::Bool);
            let mut out = MirVal::unknown(MirType::Bool);
            out.num = num;
            out.str_dom = StrDomain::numeric_clean();
            if let Some(pred) = &inner.pred_origin {
                out.pred_origin = Some(if inner.zero_means_true {
                    pred.clone()
                } else {
                    pred.negate()
                });
            } else if let Operand::Copy(place) = operand {
                if matches!(inner.ty, MirType::Ptr { .. })
                    || inner.may_be_null
                    || inner.ptr.is_some()
                {
                    out.pred_origin = Some(PredOrigin::NullCheck {
                        place: place.clone(),
                        is_not_null: false,
                    });
                } else if matches!(inner.ty, MirType::Bool | MirType::Int { .. }) {
                    out.pred_origin = Some(PredOrigin::Cmp {
                        op: BinOp::Eq,
                        lhs: Some(place.clone()),
                        rhs_const: Some(0),
                        rhs_place: None,
                        rhs_str: None,
                    });
                }
            }
            return out;
        }

        let (num, nfault) = NumInterval::eval_unary(op, &inner.num, ty.clone());
        if let Some(nf) = nfault {
            let is_ext_or_def = nf.is_definite() || inner.num.external;
            self.emit_numeric_fault(nf, span, state, is_ext_or_def);
        }
        if op == UnaryOp::Neg
            && let Some(le) = state.operand_linear_expr(operand, self.module)
            && let Some(neg) = le.scale(-1)
        {
            state.linear_exprs.insert(dest, neg);
        }
        let mut out = MirVal::unknown(if ty.is_numeric() {
            ty.clone()
        } else {
            inner.ty.clone()
        });
        out.num = num;
        if let Some(ref f) = inner.flt {
            out.flt = Some(match op {
                UnaryOp::Neg => {
                    let mut nf = FloatState::range(-f.hi, -f.lo, f.external);
                    nf.may_be_zero = f.may_be_zero;
                    nf
                }
                _ => f.clone(),
            });
        }
        out.str_dom = StrDomain::numeric_clean();
        out
    }

    pub(super) fn eval_format(
        &mut self,
        fmt_op: &Operand,
        args: &[Operand],
        state: &ExecState,
        span: (u32, u32),
    ) -> MirVal {
        let (fmt_val, fault) = self.eval_operand(fmt_op, state, span);
        if let Some(f) = fault {
            self.emit_mem_fault(f, span, state);
        }
        let mut arg_vals = Vec::with_capacity(args.len());
        for a in args {
            let (av, af) = self.eval_operand(a, state, span);
            if let Some(f) = af {
                self.emit_mem_fault(f, span, state);
            }
            arg_vals.push(av);
        }

        // Externally-controlled format string check (`RULE_FORMAT_STRING`).
        let fmt_dom = state.mir.resolve_str_domain(&fmt_val);
        if fmt_dom.source_bits != 0 {
            self.verify_and_emit_injection_sink(
                &fmt_val,
                SinkCheckSpec {
                    rule_id: RULE_FORMAT_STRING,
                    hazard_mask: ALL_INJECTION_HAZ,
                    grammar: Some(SinkGrammar::FormatString),
                    recv_expr_lower: None,
                    span,
                    custom_trace: None,
                },
                state,
            );
        }

        let mut out = MirVal::unknown(MirType::Str);
        out.str_dom = format_str_domain(&fmt_dom, &arg_vals, &state.mir);
        let mut conf_inputs: Vec<&MirVal> = Vec::with_capacity(arg_vals.len() + 1);
        conf_inputs.push(&fmt_val);
        conf_inputs.extend(arg_vals.iter());
        out.propagate_conf_from(&conf_inputs);
        out
    }

    pub(super) fn exec_store(
        &mut self,
        place: &Place,
        value: &Operand,
        state: &mut ExecState,
        span: (u32, u32),
    ) {
        let (val, eval_fault) = self.eval_operand(value, state, span);
        if let Some(f) = eval_fault {
            self.emit_mem_fault(f, span, state);
        }
        let mut val = self.resolve_operand_bound(value, val);

        // Track copy aliases, linear expressions, abs links, and cast sources on local stores.
        let copy_src = match value {
            Operand::Copy(src) => Some(src.clone()),
            _ => None,
        };
        let src_linear = state.operand_linear_expr(value, self.module);
        let src_neg = match value {
            Operand::Copy(Place::Local(id)) => state.negated_operands.get(id).cloned(),
            _ => None,
        };
        let src_abs = match value {
            Operand::Copy(Place::Local(id)) => state.abs_of.get(id).cloned(),
            _ => None,
        };
        let src_cast = match value {
            Operand::Copy(Place::Local(id)) => state.cast_sources.get(id).cloned(),
            _ => None,
        };

        // Check field / index assignment sinks (`el.innerHTML = x`, `cmd.CommandText = sql`, `session[k] = v`).
        self.check_store_sinks(place, &val, state, span);

        // Check hardcoded secret assignment on local/global/field stores.
        if let Some(ref lit) = val.str_dom.exact_lit
            && let Some(var_name) = self.store_target_leaf_name(place)
            && !var_name.starts_with("_t")
            && catalog::is_hardcoded_secret_assignment(&var_name, lit)
            && state.mir.is_fault_feasible(&[])
        {
            self.emit_finding(
                RULE_HARDCODED_SECRET,
                span,
                format!("Hardcoded credential assigned to `{var_name}`."),
                format!("secret literal assigned to `{var_name}`"),
                true,
                vec![MirTraceStep {
                    file_id: self.module.file_id,
                    span,
                    label: format!("hardcoded secret assigned to `{var_name}`"),
                }],
            );
        }

        // Check TLS disable field assignment (`cfg.InsecureSkipVerify = true`, etc.).
        if let Place::Field { field, .. } = place {
            let bool_v = if matches!(val.ty, MirType::Bool) {
                val.num.exact_val().map(|n| n != 0)
            } else {
                None
            };
            let int_v = val.num.exact_val().and_then(|n| i64::try_from(n).ok());
            if catalog::is_tls_disable_kv(field, bool_v, int_v) && state.mir.is_fault_feasible(&[])
            {
                self.emit_finding(
                    RULE_TLS_BYPASS,
                    span,
                    format!("TLS verification disabled via `{field}`."),
                    format!("field `{field}` disables TLS certificate verification"),
                    true,
                    vec![MirTraceStep {
                        file_id: self.module.file_id,
                        span,
                        label: format!("TLS verification disabled (`{field}`)"),
                    }],
                );
            }
        }

        // Enforce declared fixed-width numeric types on local stores in statically-typed languages
        // (prevents wide `i64` intervals leaking into `char`/`byte`/`short`, and catches implicit `f64 -> f32` truncation).
        if !matches!(
            self.module.language,
            "python" | "typescript" | "javascript" | "php" | "php_only" | "ruby" | "bash"
        ) && val.ptr.is_none()
            && let Place::Local(dest) = place
            && let Some(loc) = self.func.locals.get(dest.index())
            && !loc.name.starts_with("_t")
        {
            if matches!(loc.ty, MirType::Float { bits: 32 })
                && let Some(ref f) = val.flt
                && matches!(val.ty, MirType::Float { bits: 64 })
            {
                let (narrow_f, nf) = f.cast_to_float(&val.ty, loc.ty.clone());
                if let Some(fault) = nf {
                    let ext_or_def =
                        fault.is_definite() || f.external || val.str_dom.source_bits != 0;
                    self.emit_numeric_fault(fault, span, state, ext_or_def);
                }
                val.flt = Some(narrow_f);
                val.ty = loc.ty.clone();
            } else if loc.ty.is_int() && val.flt.is_none() {
                if val.str_dom.source_bits != 0 {
                    val.num.external = true;
                }
                val.ty = loc.ty.clone();
                val.num = val.num.clamp_to_type(loc.ty.clone());
                if val.str_dom.exact_lit.is_none() {
                    val.str_dom = StrDomain::numeric_clean();
                }
            }
        }

        if let Some(fault) = self.write_place_exec(place, val, span, state) {
            self.emit_mem_fault(fault, span, state);
        }

        if let Place::Local(dest) = place {
            if let Operand::Copy(Place::Local(src_id)) = value {
                state.obligations.propagate_copy(*dest, *src_id);
            }
            if let Some(src) = copy_src
                && src != Place::Local(*dest)
            {
                state.copy_aliases.insert(*dest, src);
            }
            if let Some(le) = src_linear {
                state.linear_exprs.insert(*dest, le);
            }
            if let Some(neg) = src_neg {
                state.negated_operands.insert(*dest, neg);
            }
            if let Some(abs_p) = src_abs {
                state.abs_of.insert(*dest, abs_p);
            }
            if let Some(cast_p) = src_cast {
                state.cast_sources.insert(*dest, cast_p);
            }
        }
    }

    pub(super) fn check_uncontrolled_alloc_count(
        &mut self,
        count_val: &MirVal,
        elem_bytes: u32,
        coll_label: Option<&str>,
        state: &ExecState,
        span: (u32, u32),
    ) {
        let eb = i128::from(elem_bytes.max(1));
        let max_elems = MAX_SAFE_ALLOC_BYTES / eb;
        let is_ext = count_val.num.external || count_val.str_dom.source_bits != 0;
        let is_ext_huge = is_ext && (!count_val.num.is_known || count_val.num.hi > max_elems);
        let is_const_huge =
            count_val.num.is_known && count_val.num.lo >= EXCESSIVE_CONST_ALLOC_COUNT;
        if !(is_ext_huge || is_const_huge) {
            return;
        }
        let extra = if is_const_huge {
            Vec::new()
        } else {
            count_val
                .num
                .sym
                .as_ref()
                .map(|s| {
                    vec![SmtAtom::LinearCmp {
                        lhs: LinearExpr::from_var(SmtVar(s.clone())),
                        op: CmpOp::Gt,
                        rhs: max_elems,
                    }]
                })
                .unwrap_or_default()
        };
        if state.mir.is_fault_feasible(&extra) {
            let (msg, step_lbl) = match (coll_label, is_const_huge && !is_ext) {
                (Some(lbl), true) => (
                    format!("Excessive constant initial capacity passed to `{lbl}`."),
                    format!("excessive `{lbl}` allocation"),
                ),
                (Some(lbl), false) => (
                    format!("Unbounded external initial capacity passed to `{lbl}`."),
                    format!("unbounded `{lbl}` allocation"),
                ),
                (None, true) => (
                    "Excessive constant size passed to heap or array allocation.".to_string(),
                    "excessive constant allocation".to_string(),
                ),
                (None, false) => (
                    "External unbounded size passed to heap or array allocation without an upper bound.".to_string(),
                    "unbounded allocation".to_string(),
                ),
            };
            self.emit_finding(
                RULE_UNCONTROLLED_ALLOC,
                span,
                msg,
                format!(
                    "allocation count bound {} exceeds safe limit",
                    count_val.num.hi
                ),
                true,
                vec![MirTraceStep {
                    file_id: self.module.file_id,
                    span,
                    label: step_lbl,
                }],
            );
        } else {
            self.refuted_count += 1;
        }
    }

    fn resolve_operand_bound(&self, op: &Operand, val: MirVal) -> MirVal {
        if !val.num.is_known
            && val.flt.is_none()
            && let Some(path) = self.operand_expr_path(op)
            && let Some(bound) = resolve_primitive_type_bound(&path)
        {
            return primitive_bound_to_val(bound);
        }
        val
    }
}

/// Soundly over-approximates real-number overflow beyond `f32::MAX` (and below `-f32::MAX`)
/// when IEEE-754 `f64` ULP absorption would otherwise collapse `(f32::MAX as f64) + k` back to
/// `f32::MAX as f64`.
fn bump_f32_ulp_overflow(op: BinOp, a: &FloatState, b: &FloatState, res: &mut FloatState) {
    const F32_MAX: f64 = f32::MAX as f64;
    const F32_OVER: f64 = (f32::MAX as f64) * 1.0001;
    let (hi_over, lo_over, lo_under, hi_under) = match op {
        BinOp::Add => (
            (a.hi >= F32_MAX && b.hi > 0.0) || (b.hi >= F32_MAX && a.hi > 0.0),
            (a.lo >= F32_MAX && b.lo > 0.0) || (b.lo >= F32_MAX && a.lo > 0.0),
            (a.lo <= -F32_MAX && b.lo < 0.0) || (b.lo <= -F32_MAX && a.lo < 0.0),
            (a.hi <= -F32_MAX && b.hi < 0.0) || (b.hi <= -F32_MAX && a.hi < 0.0),
        ),
        BinOp::Sub => (
            a.hi >= F32_MAX && b.lo < 0.0,
            a.lo >= F32_MAX && b.hi < 0.0,
            a.lo <= -F32_MAX && b.hi > 0.0,
            a.hi <= -F32_MAX && b.lo > 0.0,
        ),
        _ => return,
    };
    if hi_over && res.hi <= F32_MAX {
        res.hi = F32_OVER;
        if lo_over {
            res.lo = F32_OVER;
            res.val = Some(F32_OVER);
        } else {
            res.val = None;
        }
    }
    if lo_under && res.lo >= -F32_MAX {
        res.lo = -F32_OVER;
        if hi_under {
            res.hi = -F32_OVER;
            res.val = Some(-F32_OVER);
        } else {
            res.val = None;
        }
    }
}

fn lookup_abs_of(op: &Operand, state: &ExecState) -> Option<Place> {
    let Operand::Copy(Place::Local(mut id)) = *op else {
        return None;
    };
    for _ in 0..8 {
        if let Some(p) = state.abs_of.get(&id) {
            return Some(p.clone());
        }
        if let Some(Place::Local(prev)) = state.cast_sources.get(&id) {
            id = *prev;
            continue;
        }
        if let Some(Place::Local(prev)) = state.copy_aliases.get(&id) {
            id = *prev;
            continue;
        }
        break;
    }
    None
}

pub(super) fn primitive_bound_to_val(bound: PrimitiveBound) -> MirVal {
    match bound {
        PrimitiveBound::Int { val, ty } => MirVal::from_int(val, ty),
        PrimitiveBound::Float { val, ty } => MirVal::from_float(val, ty),
    }
}

/// Extracts the finite set of compile-time constant string literals from a local array/set
/// region (or pre-existing allowlist) iff EVERY element is a clean compile-time string literal.
pub(super) fn extract_const_string_allowlist(
    val: &MirVal,
    state: &ExecState,
) -> Option<Vec<String>> {
    if let Some(ref lits) = val.str_dom.allowlist
        && !lits.is_empty()
    {
        return Some(lits.clone());
    }
    let ptr = val.ptr.as_ref()?;
    let reg = state.mir.regions.get(ptr.region.index())?;
    if let Some(ref unk) = reg.any_elem {
        if unk.str_dom.source_bits != 0 {
            return None;
        }
        if unk.str_dom.exact_lit.is_none() && unk.str_dom.allowlist.is_none() {
            return None;
        }
    }

    let mut out: Vec<String> = Vec::new();
    let mut keys: Vec<i64> = reg.elems.keys().copied().collect();
    keys.sort_unstable();
    for k in keys {
        let ev = reg.elems.get(&k)?;
        let lit = ev.str_dom.exact_lit.as_ref()?;
        if ev.str_dom.source_bits != 0 {
            return None;
        }
        if !out.contains(lit) && out.len() < MAX_ALLOWLIST_ENTRIES {
            out.push(lit.clone());
        }
    }
    let mut fkeys: Vec<&String> = reg.fields.keys().collect();
    fkeys.sort_unstable();
    for fk in fkeys {
        if fk.starts_with("__") {
            continue;
        }
        let fv = reg.fields.get(fk)?;
        let lit = fv.str_dom.exact_lit.as_ref()?;
        if fv.str_dom.source_bits != 0 {
            return None;
        }
        if !out.contains(lit) && out.len() < MAX_ALLOWLIST_ENTRIES {
            out.push(lit.clone());
        }
    }
    if let Some(ref unk) = reg.any_elem
        && let Some(ref lit) = unk.str_dom.exact_lit
        && !out.contains(lit)
        && out.len() < MAX_ALLOWLIST_ENTRIES
    {
        out.push(lit.clone());
    }
    (!out.is_empty()).then_some(out)
}

pub(super) fn resolve_membership_needle_place(
    op: &Operand,
    val: &MirVal,
    state: &ExecState,
) -> Option<Place> {
    if let Some(p) = val
        .ptr
        .as_ref()
        .and_then(|ptr| state.addr_aliases.get(&ptr.region))
    {
        return Some(p.clone());
    }
    match op {
        Operand::Copy(p) => Some(p.clone()),
        _ => None,
    }
}

pub(super) fn resolve_numeric_parser_ext(
    lang: &str,
    leaf: &str,
    full: &str,
    is_random_recv: bool,
) -> Option<(MirType, bool)> {
    if matches!(lang, "javascript" | "typescript") && matches!(leaf, "parsefloat" | "number") {
        return Some((MirType::Float { bits: 64 }, false));
    }
    if let Some(hit) = resolve_numeric_parser_type(lang, leaf, full, is_random_recv) {
        return Some(hit);
    }
    let mk_i = |bits: u8, signed: bool| Some((MirType::Int { bits, signed }, false));
    let mk_f = |bits: u8| Some((MirType::Float { bits }, false));
    match leaf {
        "stoi" => mk_i(32, true),
        "stol" | "stoll" | "strtoimax" => mk_i(64, true),
        "stoul" | "stoull" | "strtoumax" | "parseuint" | "parseunsignedlong" => mk_i(64, false),
        "parseunsignedint" => mk_i(32, false),
        "stof" => mk_f(32),
        "stod" | "stold" | "strtold" => mk_f(64),
        "valueof" | "decode" if matches!(lang, "java" | "kotlin") => {
            let base = full
                .rsplit_once('.')
                .map(|(p, _)| p.rsplit('.').next().unwrap_or(p))
                .unwrap_or("");
            match base {
                "byte" => mk_i(8, true),
                "short" => mk_i(16, true),
                "integer" => mk_i(32, true),
                "long" => mk_i(64, true),
                "float" => mk_f(32),
                "double" => mk_f(64),
                _ => None,
            }
        }
        "parse" if lang == "rust" => {
            if full.contains("f32") {
                mk_f(32)
            } else if full.contains("f64") {
                mk_f(64)
            } else if full.contains("i8") {
                mk_i(8, true)
            } else if full.contains("u8") {
                mk_i(8, false)
            } else if full.contains("i16") {
                mk_i(16, true)
            } else if full.contains("u16") {
                mk_i(16, false)
            } else if full.contains("i32") {
                mk_i(32, true)
            } else if full.contains("u32") {
                mk_i(32, false)
            } else if full.contains("i64") || full.contains("isize") {
                mk_i(64, true)
            } else if full.contains("u64") || full.contains("usize") {
                mk_i(64, false)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn build_parsed_numeric_val(
    target_ty: MirType,
    is_external: bool,
    inherently_external: bool,
    first_arg: Option<&MirVal>,
    state: &ExecState,
    sym: Option<String>,
) -> MirVal {
    let mut ret = if target_ty.is_float() {
        let exact_f = first_arg
            .and_then(|a0| state.mir.resolve_str_domain(a0).exact_lit)
            .and_then(|lit| lit.trim().parse::<f64>().ok());
        if let Some(fv) = exact_f
            && !inherently_external
        {
            MirVal::from_float(fv, target_ty)
        } else {
            let mut v = MirVal::unknown(target_ty);
            v.flt = Some(FloatState::top(is_external));
            v.num.external = is_external;
            v.str_dom = StrDomain::numeric_clean();
            v
        }
    } else {
        let mut v = if is_external {
            MirVal::tainted_int(target_ty.clone(), sym.clone())
        } else {
            let mut u = MirVal::unknown(target_ty.clone());
            u.str_dom = StrDomain::numeric_clean();
            u
        };
        if !inherently_external
            && let Some(a0) = first_arg
            && let Some(lit) = state.mir.resolve_str_domain(a0).exact_lit
            && let Ok(parsed) = lit.trim().parse::<i128>()
        {
            v = MirVal::from_int(parsed, target_ty);
        }
        v
    };
    if ret.num.sym.is_none() {
        ret.num.sym = sym;
    }
    ret
}

#[cfg(test)]
mod tests {
    use super::super::{
        RULE_CMDI, RULE_DIV_BY_ZERO, RULE_INT_OVERFLOW, analyze_workspace_mir, lower_file_to_mir,
    };

    fn scan(lang: &'static str, src: &str) -> Vec<u32> {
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
    fn abs_sqrt_type_bound_and_char_inc_dec_guards() {
        let cs_sqrt = r#"
class GuardedSquare {
    public byte Square(byte data) {
        if (Math.Abs((long)data) <= (long)Math.Sqrt(byte.MaxValue)) {
            byte r = (byte)(data * data);
            return r;
        }
        return 0;
    }
}
"#;
        assert!(!scan("csharp", cs_sqrt).contains(&RULE_INT_OVERFLOW));

        let cs_float_abs = r#"
class FloatDivGuard {
    public double SafeDiv() {
        string env = Environment.GetEnvironmentVariable("VAL");
        float data = float.Parse(env);
        if (Math.Abs(data) > 0.000001) {
            return 100.0 / data;
        }
        return 0.0;
    }
}
"#;
        assert!(!scan("csharp", cs_float_abs).contains(&RULE_DIV_BY_ZERO));

        let c_char_safe = r#"
void safe_dec(char data) {
    if (data > CHAR_MIN) { data--; }
    if (data < CHAR_MAX) { data++; }
}
"#;
        assert!(!scan("c", c_char_safe).contains(&RULE_INT_OVERFLOW));

        let c_char_underflow = r#"
void bad_dec() {
    char data = CHAR_MIN;
    data--;
}
"#;
        assert!(scan("c", c_char_underflow).contains(&RULE_INT_OVERFLOW));
    }

    #[test]
    fn f64_to_f32_truncation_rand_overflow_and_finite_set_narrowing() {
        let c_f64_f32 = "float narrow_env(){char *s=getenv(\"VAL\");double d=strtod(s,NULL);float f=d;return f;}";
        assert!(scan("c", c_f64_f32).contains(&RULE_INT_OVERFLOW));
        let c_rand_ovf = "int rand_add(){int n=rand();return n+1;}";
        assert!(scan("c", c_rand_ovf).contains(&RULE_INT_OVERFLOW));
        let php_in = "<?php $cmd=$_GET['mode']; $allowed=array(\"status\",\"version\"); if(in_array($cmd,$allowed)){system(\"tool \".$cmd);} ?>";
        assert!(!scan("php", php_in).contains(&RULE_CMDI));
        let js_inc = "const cp=require(\"child_process\"); function run(req){const m=req.query.mode; const a=[\"status\",\"version\"]; if(a.includes(m)){cp.execSync(\"tool \"+m);}}";
        assert!(!scan("javascript", js_inc).contains(&RULE_CMDI));
    }
}
