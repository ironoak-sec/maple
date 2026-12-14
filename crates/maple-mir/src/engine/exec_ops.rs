//! Address-of, allocation, arithmetic/comparison/unary/format evaluation,
//! and store execution for [`FnAnalyzer`].

use ironoak_hir::{BinOp, UnaryOp};
use maple_abi::ALL_INJECTION_HAZ;
use maple_lower::catalog;
use maple_vm::oracle::SinkGrammar;
use maple_vm::smt::{CmpOp, LinearExpr, SmtAtom, SmtVar};

use crate::ir::{AllocKind, LocalId, MirType, Operand, Place};
use crate::state::{
    FloatState, InitState, MirVal, NumInterval, NumericFault, PredOrigin, PtrVal, RegionLife,
    StrDomain,
};

use super::exec::ExecState;
use super::helpers::{flip_cmp, format_str_domain, i64_type, simple_type_name, u64_type};
use super::{
    BinOpSpec, FnAnalyzer, MAX_SAFE_ALLOC_BYTES, MirTraceStep, RULE_FORMAT_STRING,
    RULE_HARDCODED_SECRET, RULE_TLS_BYPASS, RULE_UNCONTROLLED_ALLOC, SinkCheckSpec,
};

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

        // Uncontrolled allocation check (`RULE_UNCONTROLLED_ALLOC = 40`, CWE-789) on unbounded external allocations.
        if matches!(
            kind,
            AllocKind::Malloc | AllocKind::NewArray | AllocKind::Object
        ) && count_val.num.external
            && (!count_val.num.is_known
                || count_val.num.hi.saturating_mul(i128::from(eb)) > MAX_SAFE_ALLOC_BYTES)
        {
            let max_elems = MAX_SAFE_ALLOC_BYTES / i128::from(eb);
            let extra = count_val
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
                .unwrap_or_default();
            if state.mir.is_fault_feasible(&extra) {
                self.emit_finding(
                    RULE_UNCONTROLLED_ALLOC,
                    span,
                    "External unbounded size passed to heap or array allocation without an upper bound."
                        .to_string(),
                    format!(
                        "allocation count upper bound {} exceeds safe limit",
                        count_val.num.hi
                    ),
                    true,
                    vec![MirTraceStep {
                        file_id: self.module.file_id,
                        span,
                        label: "unbounded allocation".to_string(),
                    }],
                );
            } else {
                self.refuted_count += 1;
            }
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
        let (rv, rfault) = self.eval_operand(right, state, span);
        if let Some(f) = rfault {
            self.emit_mem_fault(f, span, state);
        }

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
            return self.eval_comparison(op, left, &lv, right, &rv, state);
        }

        // Logical And / Or combining PredOrigins.
        if matches!(op, BinOp::And | BinOp::Or) {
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
            return out;
        }

        // Floating-point arithmetic.
        if ty.is_float() || lv.flt.is_some() || rv.flt.is_some() {
            let lf = lv.flt.clone().unwrap_or_else(|| {
                if lv.num.is_known {
                    FloatState::range(lv.num.lo as f64, lv.num.hi as f64, lv.num.external)
                } else {
                    FloatState::top(lv.num.external || lv.str_dom.source_bits != 0)
                }
            });
            let rf = rv.flt.clone().unwrap_or_else(|| {
                if rv.num.is_known {
                    FloatState::range(rv.num.lo as f64, rv.num.hi as f64, rv.num.external)
                } else {
                    FloatState::top(rv.num.external || rv.str_dom.source_bits != 0)
                }
            });
            let (fres, nfault) = FloatState::eval_binop(op, &lf, &rf);
            if let Some(nf) = nfault {
                let div_zero_external = rf.external || rf.val == Some(0.0);
                self.emit_numeric_fault(nf, span, state, div_zero_external);
            }
            let out_ty = if ty.is_float() {
                ty.clone()
            } else {
                MirType::Float { bits: 64 }
            };
            let mut out = MirVal::unknown(out_ty);
            out.flt = Some(fres);
            // Universal numeric type theorem: arithmetic produces numeric-clean strings.
            out.str_dom = StrDomain::numeric_clean();
            return out;
        }

        // Integer arithmetic (`Add`, `Sub`, `Mul`, `Div`, `Mod`, bitwise, shifts).
        let (res_num, nfault) = NumInterval::eval_binop(op, &lv.num, &rv.num, ty.clone());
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
            if let Operand::Copy(Place::Local(lid)) = left
                && let Some(abs_place) = state.abs_of.get(lid)
                && let Some(rhs_f) = extract_const_f64(rv)
            {
                out.pred_origin = Some(PredOrigin::AbsCmp {
                    place: abs_place.clone(),
                    op,
                    rhs: rhs_f,
                });
                return out;
            }
            if let Operand::Copy(Place::Local(rid)) = right
                && let Some(abs_place) = state.abs_of.get(rid)
                && let Some(lhs_f) = extract_const_f64(lv)
                && let Some(flipped) = flip_cmp(op)
            {
                out.pred_origin = Some(PredOrigin::AbsCmp {
                    place: abs_place.clone(),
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
            if let (Operand::Copy(elem_place), Some(lits)) = (left, &rv.str_dom.allowlist) {
                out.pred_origin = Some(PredOrigin::StrInAllowlist {
                    place: elem_place.clone(),
                    literals: lits.clone(),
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
        let extract_cmp_const = |cmp_op: BinOp, val: &MirVal| -> Option<(BinOp, i128)> {
            if let Some(c) = val.num.exact_val() {
                return Some((cmp_op, c));
            }
            let fv = val.flt.as_ref().and_then(|f| f.val)?;
            if !fv.is_finite() {
                return None;
            }
            if fv.fract() == 0.0 && fv >= i64::MIN as f64 && fv <= i64::MAX as f64 {
                return Some((cmp_op, fv as i128));
            }
            // Sound weakening for non-integer float thresholds (`x > 0.000001` => `x > 0`, `x < -0.000001` => `x < 0`).
            if matches!(cmp_op, BinOp::Gt | BinOp::Ge) && fv > 0.0 && fv < 1.0 {
                return Some((BinOp::Gt, 0));
            }
            if matches!(cmp_op, BinOp::Lt | BinOp::Le) && fv < 0.0 && fv > -1.0 {
                return Some((BinOp::Lt, 0));
            }
            None
        };

        if lhs_place.is_some() {
            let (eff_op, rhs_const) = match extract_cmp_const(op, rv) {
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
            let (eff_op, rhs_const) = match extract_cmp_const(flipped, lv) {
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

        if let Some(fault) = self.write_place_exec(place, val, span, state) {
            self.emit_mem_fault(fault, span, state);
        }

        if let Place::Local(dest) = place {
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
}
