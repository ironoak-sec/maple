//! Exact bit-width numeric interval (`NumInterval`), floating-point (`FloatState`), and
//! arithmetic/conversion fault (`NumericFault`) abstract domains.

use ironoak_hir::{BinOp, UnaryOp};

use crate::ir::MirType;

/// Sound arithmetic or numeric conversion fault detected by abstract evaluation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NumericFault {
    IntOverflow {
        op: BinOp,
        min: i128,
        max: i128,
        ty_min: i128,
        ty_max: i128,
    },
    IntUnderflow {
        op: BinOp,
        min: i128,
        max: i128,
        ty_min: i128,
        ty_max: i128,
    },
    NarrowingTruncation {
        src_lo: i128,
        src_hi: i128,
        dst_ty: MirType,
    },
    DivByZero {
        is_float: bool,
    },
    InvalidShift {
        shift_lo: i128,
        shift_hi: i128,
        width_bits: u8,
    },
}

impl NumericFault {
    /// Returns `true` iff this fault is mathematically guaranteed for every concrete value in the
    /// abstract interval (e.g. `127 + 1` in `i8`, `Short.MIN_VALUE - 1`, or `(byte)128`),
    /// independent of external taint provenance.
    pub const fn is_definite(&self) -> bool {
        match self {
            Self::IntOverflow { min, ty_max, .. } => *min > *ty_max,
            Self::IntUnderflow { max, ty_min, .. } => *max < *ty_min,
            Self::NarrowingTruncation {
                src_lo,
                src_hi,
                dst_ty,
            } => match dst_ty.int_bounds() {
                Some((ty_min, ty_max)) => *src_hi < ty_min || *src_lo > ty_max,
                None if matches!(dst_ty, MirType::Float { bits: 32 }) => {
                    (*src_lo == i128::MAX && *src_hi == i128::MAX)
                        || (*src_lo == i128::MIN && *src_hi == i128::MIN)
                }
                None => false,
            },
            Self::DivByZero { .. } => false,
            Self::InvalidShift {
                shift_lo,
                shift_hi,
                width_bits,
            } => *shift_hi < 0 || *shift_lo >= (*width_bits as i128),
        }
    }
}

/// Abstract floating-point value and closed interval `[lo, hi]`.
#[derive(Clone, Debug, PartialEq)]
pub struct FloatState {
    pub val: Option<f64>,
    pub may_be_zero: bool,
    pub external: bool,
    pub lo: f64,
    pub hi: f64,
}

impl FloatState {
    /// Exact floating-point constant.
    #[inline]
    pub fn exact(v: f64) -> Self {
        Self {
            val: Some(v),
            may_be_zero: v == 0.0 || v.is_nan(),
            external: false,
            lo: v,
            hi: v,
        }
    }

    /// Closed floating-point interval `[lo, hi]`.
    pub fn range(lo: f64, hi: f64, external: bool) -> Self {
        if lo.is_nan() || hi.is_nan() {
            return Self::top(external);
        }
        let (a, b) = if lo <= hi { (lo, hi) } else { (hi, lo) };
        let val = if a == b { Some(a) } else { None };
        let may_be_zero = a <= 0.0 && b >= 0.0;
        Self {
            val,
            may_be_zero,
            external,
            lo: a,
            hi: b,
        }
    }

    /// Unconstrained floating-point value.
    #[inline]
    pub fn top(external: bool) -> Self {
        Self {
            val: None,
            may_be_zero: true,
            external,
            lo: f64::NEG_INFINITY,
            hi: f64::INFINITY,
        }
    }

    /// Sound lattice join of two floating-point states.
    pub fn join(&self, other: &Self) -> Self {
        let val = match (self.val, other.val) {
            (Some(a), Some(b)) if a == b => Some(a),
            _ => None,
        };
        let lo = if self.lo.is_nan() || other.lo.is_nan() {
            f64::NEG_INFINITY
        } else {
            self.lo.min(other.lo)
        };
        let hi = if self.hi.is_nan() || other.hi.is_nan() {
            f64::INFINITY
        } else {
            self.hi.max(other.hi)
        };
        Self {
            val,
            may_be_zero: self.may_be_zero || other.may_be_zero,
            external: self.external || other.external,
            lo,
            hi,
        }
    }

    /// Evaluates a floating-point binary operation with division-by-zero detection.
    pub fn eval_binop(op: BinOp, a: &Self, b: &Self) -> (Self, Option<NumericFault>) {
        let external = a.external || b.external;
        match op {
            BinOp::Div | BinOp::Mod => {
                if b.val == Some(0.0) || (b.may_be_zero && b.external) {
                    return (
                        Self::top(external),
                        Some(NumericFault::DivByZero { is_float: true }),
                    );
                }
                if let (Some(av), Some(bv)) = (a.val, b.val) {
                    let res = if op == BinOp::Div { av / bv } else { av % bv };
                    return (Self::exact(res), None);
                }
                (Self::top(external), None)
            }
            BinOp::Add => {
                if let (Some(av), Some(bv)) = (a.val, b.val) {
                    return (Self::exact(av + bv), None);
                }
                (Self::range(a.lo + b.lo, a.hi + b.hi, external), None)
            }
            BinOp::Sub => {
                if let (Some(av), Some(bv)) = (a.val, b.val) {
                    return (Self::exact(av - bv), None);
                }
                (Self::range(a.lo - b.hi, a.hi - b.lo, external), None)
            }
            BinOp::Mul => {
                if let (Some(av), Some(bv)) = (a.val, b.val) {
                    return (Self::exact(av * bv), None);
                }
                if a.lo.is_finite() && a.hi.is_finite() && b.lo.is_finite() && b.hi.is_finite() {
                    let c1 = a.lo * b.lo;
                    let c2 = a.lo * b.hi;
                    let c3 = a.hi * b.lo;
                    let c4 = a.hi * b.hi;
                    let lo = c1.min(c2).min(c3).min(c4);
                    let hi = c1.max(c2).max(c3).max(c4);
                    return (Self::range(lo, hi, external), None);
                }
                (Self::top(external), None)
            }
            _ => (Self::top(external), None),
        }
    }

    /// Converts a floating-point value to an integer type, detecting narrowing truncation.
    pub fn cast_to_int(&self, dst_ty: MirType) -> (NumInterval, Option<NumericFault>) {
        let Some((ty_min, ty_max)) = dst_ty.int_bounds() else {
            return (NumInterval::top(dst_ty, self.external), None);
        };
        if self.lo.is_finite() && self.hi.is_finite() {
            let src_lo = float_to_i128_sat(self.lo.trunc());
            let src_hi = float_to_i128_sat(self.hi.trunc());
            if src_lo < ty_min || src_hi > ty_max {
                let fault = NumericFault::NarrowingTruncation {
                    src_lo,
                    src_hi,
                    dst_ty: dst_ty.clone(),
                };
                let res = if src_lo == src_hi {
                    let wrapped = truncate_int_to_type(src_lo, &dst_ty);
                    NumInterval {
                        lo: wrapped,
                        hi: wrapped,
                        ty: dst_ty,
                        external: self.external,
                        is_known: true,
                        non_zero: wrapped != 0,
                        sym: None,
                    }
                } else {
                    NumInterval::top(dst_ty, self.external)
                };
                return (res, Some(fault));
            }
            return (
                NumInterval::range(src_lo, src_hi, dst_ty, self.external),
                None,
            );
        }
        // Unbounded floating-point value cast to a fixed-width integer narrows the domain.
        let fault = NumericFault::NarrowingTruncation {
            src_lo: i64::MIN as i128,
            src_hi: i64::MAX as i128,
            dst_ty: dst_ty.clone(),
        };
        (NumInterval::top(dst_ty, self.external), Some(fault))
    }

    /// Converts a floating-point value to another floating-point width, detecting `f64 -> f32`
    /// narrowing truncation (`CWE-197`) when the interval exceeds IEEE-754 binary32 finite bounds.
    pub fn cast_to_float(&self, src_ty: &MirType, dst_ty: MirType) -> (Self, Option<NumericFault>) {
        if matches!(dst_ty, MirType::Float { bits: 32 })
            && matches!(src_ty, MirType::Float { bits: 64 } | MirType::Unknown)
        {
            const F32_MAX: f64 = f32::MAX as f64;
            const F32_MIN: f64 = -(f32::MAX as f64);
            let exceeds = !self.lo.is_finite()
                || !self.hi.is_finite()
                || self.lo < F32_MIN
                || self.hi > F32_MAX;
            if exceeds {
                let src_lo = if self.lo < F32_MIN || !self.lo.is_finite() {
                    if self.lo.is_sign_positive() && self.lo.is_infinite() {
                        i128::MAX
                    } else {
                        i128::MIN
                    }
                } else {
                    float_to_i128_sat(self.lo)
                };
                let src_hi = if self.hi > F32_MAX || !self.hi.is_finite() {
                    if self.hi.is_sign_negative() && self.hi.is_infinite() {
                        i128::MIN
                    } else {
                        i128::MAX
                    }
                } else {
                    float_to_i128_sat(self.hi)
                };
                let fault = NumericFault::NarrowingTruncation {
                    src_lo,
                    src_hi,
                    dst_ty,
                };
                let narrowed = if let Some(v) = self.val {
                    let mut f = Self::exact(f64::from(v as f32));
                    f.external = self.external;
                    f
                } else {
                    Self::top(self.external)
                };
                return (narrowed, Some(fault));
            }
        }
        (self.clone(), None)
    }

    /// Exact abstract absolute value `|x|` on a closed floating-point interval.
    pub fn abs(&self) -> Self {
        if let Some(v) = self.val {
            let mut f = Self::exact(v.abs());
            f.external = self.external;
            return f;
        }
        if self.lo.is_finite() && self.hi.is_finite() {
            let (alo, ahi) = if self.lo <= 0.0 && self.hi >= 0.0 {
                (0.0, (-self.lo).max(self.hi))
            } else {
                (
                    self.lo.abs().min(self.hi.abs()),
                    self.lo.abs().max(self.hi.abs()),
                )
            };
            let mut f = Self::range(alo, ahi, self.external);
            f.may_be_zero = self.may_be_zero && alo <= 0.0;
            return f;
        }
        let mut f = Self::range(0.0, f64::INFINITY, self.external);
        f.may_be_zero = self.may_be_zero;
        f
    }

    /// Exact abstract square root `sqrt(x)` returning both the closed floating-point interval
    /// and the corresponding integer floor interval `[floor(sqrt(lo)), floor(sqrt(hi))]`.
    pub fn sqrt(&self) -> (Self, NumInterval) {
        let i64_ty = MirType::Int {
            bits: 64,
            signed: true,
        };
        if let Some(v) = self.val
            && v >= 0.0
            && v.is_finite()
        {
            let s = v.sqrt();
            let mut f = Self::exact(s);
            f.external = self.external;
            let fl = float_to_i128_sat(s.floor());
            return (f, NumInterval::range(fl, fl, i64_ty, self.external));
        }
        if self.lo >= 0.0 && self.hi >= self.lo && self.lo.is_finite() && self.hi.is_finite() {
            let slo = self.lo.sqrt();
            let shi = self.hi.sqrt();
            let f = Self::range(slo, shi, self.external);
            let nlo = float_to_i128_sat(slo.floor());
            let nhi = float_to_i128_sat(shi.floor());
            return (f, NumInterval::range(nlo, nhi, i64_ty, self.external));
        }
        (
            Self::range(0.0, f64::INFINITY, self.external),
            NumInterval::range(0, i64::MAX as i128, i64_ty, self.external),
        )
    }
}

pub fn float_to_i128_sat(v: f64) -> i128 {
    if v.is_nan() {
        0
    } else if v <= i128::MIN as f64 {
        i128::MIN
    } else if v >= i128::MAX as f64 {
        i128::MAX
    } else {
        v as i128
    }
}

/// Exact integer interval `[lo, hi]` with bit-width type, provenance, non-zero exclusion,
/// and optional SMT symbol.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NumInterval {
    pub lo: i128,
    pub hi: i128,
    pub ty: MirType,
    pub external: bool,
    pub is_known: bool,
    pub non_zero: bool,
    pub sym: Option<String>,
}

impl NumInterval {
    /// Exact constant integer `[v, v]`.
    #[inline]
    pub fn exact(v: i128, ty: MirType) -> Self {
        Self {
            lo: v,
            hi: v,
            ty,
            external: false,
            is_known: true,
            non_zero: v != 0,
            sym: None,
        }
    }

    /// Closed integer interval `[lo, hi]`.
    #[inline]
    pub fn range(lo: i128, hi: i128, ty: MirType, external: bool) -> Self {
        let (a, b) = if lo <= hi { (lo, hi) } else { (hi, lo) };
        Self {
            lo: a,
            hi: b,
            ty,
            external,
            is_known: true,
            non_zero: a > 0 || b < 0,
            sym: None,
        }
    }

    /// Full representable range for `ty`.
    pub fn top(ty: MirType, external: bool) -> Self {
        if let Some((lo, hi)) = ty.int_bounds() {
            Self {
                lo,
                hi,
                ty,
                external,
                is_known: true,
                non_zero: false,
                sym: None,
            }
        } else if matches!(ty, MirType::Bool) {
            Self {
                lo: 0,
                hi: 1,
                ty,
                external,
                is_known: true,
                non_zero: false,
                sym: None,
            }
        } else {
            Self {
                lo: i64::MIN as i128,
                hi: i64::MAX as i128,
                ty,
                external,
                is_known: false,
                non_zero: false,
                sym: None,
            }
        }
    }

    /// Completely unknown numeric interval.
    #[inline]
    pub fn unknown() -> Self {
        Self {
            lo: i64::MIN as i128,
            hi: i64::MAX as i128,
            ty: MirType::Unknown,
            external: false,
            is_known: false,
            non_zero: false,
            sym: None,
        }
    }

    /// Attaches a symbolic variable name for relational SMT/DBM tracking.
    #[inline]
    pub fn with_sym(mut self, sym: impl Into<String>) -> Self {
        self.sym = Some(sym.into());
        self
    }

    /// Returns the exact integer value iff this interval is a singleton `[v, v]`.
    #[inline]
    pub const fn exact_val(&self) -> Option<i128> {
        if self.is_known && self.lo == self.hi {
            Some(self.lo)
        } else {
            None
        }
    }

    /// Returns `true` iff `0` lies inside this interval (and has not been excluded).
    #[inline]
    pub const fn may_be_zero(&self) -> bool {
        !self.non_zero && (!self.is_known || (self.lo <= 0 && self.hi >= 0))
    }

    /// Alias for [`Self::may_be_zero`].
    #[inline]
    pub const fn contains_zero(&self) -> bool {
        self.may_be_zero()
    }

    /// Returns `true` iff this interval is definitely `[0, 0]`.
    #[inline]
    pub const fn is_definitely_zero(&self) -> bool {
        !self.non_zero && self.is_known && self.lo == 0 && self.hi == 0
    }

    /// Sound lattice join of two intervals.
    pub fn join(&self, other: &Self) -> Self {
        let ty = join_mir_type(&self.ty, &other.ty);
        let is_known = self.is_known && other.is_known;
        let lo = self.lo.min(other.lo);
        let hi = self.hi.max(other.hi);
        let external = self.external || other.external;
        let non_zero = self.non_zero && other.non_zero;
        let sym = if self.sym == other.sym {
            self.sym.clone()
        } else {
            None
        };
        Self {
            lo,
            hi,
            ty,
            external,
            is_known,
            non_zero,
            sym,
        }
    }

    /// Intersects this interval with the representable bounds of fixed-width integer type `ty`.
    pub fn clamp_to_type(&self, ty: MirType) -> Self {
        let Some((ty_min, ty_max)) = ty.int_bounds() else {
            return Self { ty, ..self.clone() };
        };
        if !self.is_known {
            return Self {
                lo: ty_min,
                hi: ty_max,
                ty,
                external: self.external,
                is_known: true,
                non_zero: self.non_zero,
                sym: self.sym.clone(),
            };
        }
        let lo = self.lo.max(ty_min);
        let hi = self.hi.min(ty_max);
        if lo <= hi {
            Self {
                lo,
                hi,
                ty,
                external: self.external,
                is_known: true,
                non_zero: self.non_zero || lo > 0 || hi < 0,
                sym: self.sym.clone(),
            }
        } else {
            Self {
                lo: ty_min,
                hi: ty_max,
                ty,
                external: self.external,
                is_known: true,
                non_zero: false,
                sym: self.sym.clone(),
            }
        }
    }

    /// Exact abstract absolute value `|x|` on an integer interval.
    pub fn abs(&self, ty: MirType) -> Self {
        if let Some(c) = self.exact_val() {
            let a = c.saturating_abs();
            return Self::range(a, a, ty, self.external);
        }
        if self.is_known {
            let alo = if self.lo <= 0 && self.hi >= 0 {
                i128::from(self.non_zero)
            } else {
                let a = self.lo.unsigned_abs().min(self.hi.unsigned_abs());
                i128::try_from(a).unwrap_or(i128::MAX)
            };
            let ahi = {
                let b = self.lo.unsigned_abs().max(self.hi.unsigned_abs());
                i128::try_from(b).unwrap_or(i128::MAX)
            };
            return Self::range(alo, ahi, ty, self.external);
        }
        let (_, ty_max) = ty.int_bounds().unwrap_or((0, i64::MAX as i128));
        Self::range(i128::from(self.non_zero), ty_max, ty, self.external)
    }

    /// Exact abstract square root `sqrt(x)` on a non-negative integer interval, returning
    /// `(FloatState, NumInterval::range(floor(sqrt(lo)), floor(sqrt(hi)), i64, external))`.
    pub fn sqrt(&self) -> (FloatState, Self) {
        let i64_ty = MirType::Int {
            bits: 64,
            signed: true,
        };
        if self.is_known && self.lo >= 0 {
            let slo = (self.lo as f64).sqrt();
            let shi = (self.hi as f64).sqrt();
            let flt = if self.lo == self.hi {
                let mut f = FloatState::exact(slo);
                f.external = self.external;
                f
            } else {
                FloatState::range(slo, shi, self.external)
            };
            let nlo = float_to_i128_sat(slo.floor());
            let nhi = float_to_i128_sat(shi.floor());
            return (flt, Self::range(nlo, nhi, i64_ty, self.external));
        }
        (
            FloatState::range(0.0, f64::INFINITY, self.external),
            Self::range(0, i64::MAX as i128, i64_ty, self.external),
        )
    }

    /// Refines this interval under `self <op> rhs_const`.
    ///
    /// Returns `None` if the refined interval is empty (UNSAT).
    pub fn refine_cmp(&self, op: BinOp, rhs_const: i128) -> Option<Self> {
        let (base_lo, base_hi) = if self.is_known {
            (self.lo, self.hi)
        } else if let Some(b) = self.ty.int_bounds() {
            b
        } else if matches!(self.ty, MirType::Bool) {
            (0, 1)
        } else {
            (i128::MIN, i128::MAX)
        };

        let (new_lo, new_hi) = match op {
            BinOp::Eq => (base_lo.max(rhs_const), base_hi.min(rhs_const)),
            BinOp::Ne => {
                if base_lo == rhs_const && base_hi == rhs_const {
                    return None;
                } else if base_lo == rhs_const {
                    (rhs_const.checked_add(1)?, base_hi)
                } else if base_hi == rhs_const {
                    (base_lo, rhs_const.checked_sub(1)?)
                } else {
                    (base_lo, base_hi)
                }
            }
            BinOp::Lt => (base_lo, base_hi.min(rhs_const.checked_sub(1)?)),
            BinOp::Le => (base_lo, base_hi.min(rhs_const)),
            BinOp::Gt => (base_lo.max(rhs_const.checked_add(1)?), base_hi),
            BinOp::Ge => (base_lo.max(rhs_const), base_hi),
            _ => (base_lo, base_hi),
        };

        if new_lo > new_hi {
            return None;
        }
        if op == BinOp::Eq && rhs_const == 0 && self.non_zero {
            return None;
        }

        let is_known = self.is_known
            || matches!(
                op,
                BinOp::Eq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
            );
        let non_zero = self.non_zero
            || (op == BinOp::Ne && rhs_const == 0)
            || (is_known && (new_lo > 0 || new_hi < 0));
        Some(Self {
            lo: new_lo,
            hi: new_hi,
            ty: self.ty.clone(),
            external: self.external,
            is_known,
            non_zero,
            sym: self.sym.clone(),
        })
    }

    /// Sound abstract binary arithmetic with overflow, underflow, div-zero, and shift-UB detection.
    pub fn eval_binop(
        op: BinOp,
        a: &Self,
        b: &Self,
        res_ty: MirType,
    ) -> (Self, Option<NumericFault>) {
        let eff_ty = if res_ty != MirType::Unknown {
            res_ty
        } else if a.ty.is_int() {
            a.ty.clone()
        } else if b.ty.is_int() {
            b.ty.clone()
        } else {
            MirType::Unknown
        };
        let external = a.external || b.external;

        match op {
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let (lo, hi) = eval_cmp_interval(op, a, b);
                return (Self::range(lo, hi, MirType::Bool, external), None);
            }
            BinOp::And => {
                if a.is_definitely_zero() || b.is_definitely_zero() {
                    return (Self::exact(0, MirType::Bool), None);
                }
                if a.is_known && b.is_known && (a.lo > 0 || a.hi < 0) && (b.lo > 0 || b.hi < 0) {
                    return (Self::exact(1, MirType::Bool), None);
                }
                return (Self::range(0, 1, MirType::Bool, external), None);
            }
            BinOp::Or => {
                if (a.is_known && (a.lo > 0 || a.hi < 0)) || (b.is_known && (b.lo > 0 || b.hi < 0))
                {
                    return (Self::exact(1, MirType::Bool), None);
                }
                if a.is_definitely_zero() && b.is_definitely_zero() {
                    return (Self::exact(0, MirType::Bool), None);
                }
                return (Self::range(0, 1, MirType::Bool, external), None);
            }
            _ => {}
        }

        if !a.is_known || !b.is_known {
            // Even when one side is unknown, still check definite div-by-zero or external div-by-zero.
            if matches!(op, BinOp::Div | BinOp::Mod)
                && (b.is_definitely_zero() || (b.may_be_zero() && b.external))
            {
                return (
                    Self::top(eff_ty, external),
                    Some(NumericFault::DivByZero { is_float: false }),
                );
            }
            if matches!(op, BinOp::Shl | BinOp::Shr) {
                let width_bits = int_width_bits(&eff_ty);
                if (b.is_known && (b.lo < 0 || b.hi >= i128::from(width_bits)))
                    || (!b.is_known && b.external)
                {
                    return (
                        Self::top(eff_ty, external),
                        Some(NumericFault::InvalidShift {
                            shift_lo: b.lo,
                            shift_hi: b.hi,
                            width_bits,
                        }),
                    );
                }
            }
            return (Self::top(eff_ty, external), None);
        }

        match op {
            BinOp::Add => {
                let raw_lo = a.lo.saturating_add(b.lo);
                let raw_hi = a.hi.saturating_add(b.hi);
                let i128_ovf = a.hi.checked_add(b.hi).is_none() && a.hi > 0 && b.hi > 0;
                let i128_udf = a.lo.checked_add(b.lo).is_none() && a.lo < 0 && b.lo < 0;
                finalize_arith_bounds(op, raw_lo, raw_hi, i128_ovf, i128_udf, eff_ty, external)
            }
            BinOp::Sub => {
                let raw_lo = a.lo.saturating_sub(b.hi);
                let raw_hi = a.hi.saturating_sub(b.lo);
                let i128_ovf = a.hi.checked_sub(b.lo).is_none() && a.hi > 0 && b.lo < 0;
                let i128_udf = a.lo.checked_sub(b.hi).is_none() && a.lo < 0 && b.hi > 0;
                finalize_arith_bounds(op, raw_lo, raw_hi, i128_ovf, i128_udf, eff_ty, external)
            }
            BinOp::Mul => {
                let corners = [(a.lo, b.lo), (a.lo, b.hi), (a.hi, b.lo), (a.hi, b.hi)];
                let mut i128_ovf = false;
                let mut i128_udf = false;
                let mut raw_lo = i128::MAX;
                let mut raw_hi = i128::MIN;
                for (x, y) in corners {
                    match x.checked_mul(y) {
                        Some(p) => {
                            raw_lo = raw_lo.min(p);
                            raw_hi = raw_hi.max(p);
                        }
                        None => {
                            if (x > 0) == (y > 0) {
                                i128_ovf = true;
                                raw_hi = i128::MAX;
                            } else {
                                i128_udf = true;
                                raw_lo = i128::MIN;
                            }
                        }
                    }
                }
                if raw_lo > raw_hi {
                    raw_lo = i128::MIN;
                    raw_hi = i128::MAX;
                }
                finalize_arith_bounds(op, raw_lo, raw_hi, i128_ovf, i128_udf, eff_ty, external)
            }
            BinOp::Div => {
                if b.may_be_zero() {
                    return (
                        Self::top(eff_ty, external),
                        Some(NumericFault::DivByZero { is_float: false }),
                    );
                }
                let mut i128_ovf = false;
                let mut raw_lo = i128::MAX;
                let mut raw_hi = i128::MIN;
                let divs: &[i128] = if b.lo < 0 && b.hi > 0 {
                    &[b.lo, -1, 1, b.hi]
                } else {
                    &[b.lo, b.hi]
                };
                for &num in &[a.lo, a.hi] {
                    for &den in divs {
                        match num.checked_div(den) {
                            Some(q) => {
                                raw_lo = raw_lo.min(q);
                                raw_hi = raw_hi.max(q);
                            }
                            None => {
                                i128_ovf = true;
                                raw_hi = i128::MAX;
                            }
                        }
                    }
                }
                finalize_arith_bounds(op, raw_lo, raw_hi, i128_ovf, false, eff_ty, external)
            }
            BinOp::Mod => {
                if b.may_be_zero() {
                    return (
                        Self::top(eff_ty, external),
                        Some(NumericFault::DivByZero { is_float: false }),
                    );
                }
                if let (Some(av), Some(bv)) = (a.exact_val(), b.exact_val()) {
                    let rem = av.checked_rem(bv).unwrap_or(0);
                    return (Self::range(rem, rem, eff_ty, external), None);
                }
                let max_mag =
                    b.lo.unsigned_abs()
                        .max(b.hi.unsigned_abs())
                        .saturating_sub(1);
                let bound = i128::try_from(max_mag).unwrap_or(i128::MAX);
                let (lo, hi) = if a.lo >= 0 {
                    (0, bound)
                } else if a.hi <= 0 {
                    (-bound, 0)
                } else {
                    (-bound, bound)
                };
                (Self::range(lo, hi, eff_ty, external), None)
            }
            BinOp::Shl => {
                let width_bits = int_width_bits(&eff_ty);
                if b.lo < 0 || b.hi >= i128::from(width_bits) {
                    return (
                        Self::top(eff_ty, external),
                        Some(NumericFault::InvalidShift {
                            shift_lo: b.lo,
                            shift_hi: b.hi,
                            width_bits,
                        }),
                    );
                }
                let s_lo = b.lo as u32;
                let s_hi = b.hi as u32;
                let c1 = checked_shl_i128(a.lo, s_lo);
                let c2 = checked_shl_i128(a.lo, s_hi);
                let c3 = checked_shl_i128(a.hi, s_lo);
                let c4 = checked_shl_i128(a.hi, s_hi);
                let raw_lo = c1.min(c2).min(c3).min(c4);
                let raw_hi = c1.max(c2).max(c3).max(c4);
                finalize_arith_bounds(op, raw_lo, raw_hi, false, false, eff_ty, external)
            }
            BinOp::Shr => {
                let width_bits = int_width_bits(&eff_ty);
                if b.lo < 0 || b.hi >= i128::from(width_bits) {
                    return (
                        Self::top(eff_ty, external),
                        Some(NumericFault::InvalidShift {
                            shift_lo: b.lo,
                            shift_hi: b.hi,
                            width_bits,
                        }),
                    );
                }
                let s_lo = b.lo as u32;
                let s_hi = b.hi as u32;
                let c1 = a.lo >> s_lo;
                let c2 = a.lo >> s_hi;
                let c3 = a.hi >> s_lo;
                let c4 = a.hi >> s_hi;
                let lo = c1.min(c2).min(c3).min(c4);
                let hi = c1.max(c2).max(c3).max(c4);
                (Self::range(lo, hi, eff_ty, external), None)
            }
            BinOp::BitAnd => {
                if let (Some(av), Some(bv)) = (a.exact_val(), b.exact_val()) {
                    let v = av & bv;
                    return (Self::range(v, v, eff_ty, external), None);
                }
                if a.lo >= 0 && b.lo >= 0 {
                    return (Self::range(0, a.hi.min(b.hi), eff_ty, external), None);
                }
                if let Some(mask) = b.exact_val()
                    && mask >= 0
                {
                    return (Self::range(0, mask, eff_ty, external), None);
                }
                if let Some(mask) = a.exact_val()
                    && mask >= 0
                {
                    return (Self::range(0, mask, eff_ty, external), None);
                }
                (Self::top(eff_ty, external), None)
            }
            BinOp::BitOr => {
                if let (Some(av), Some(bv)) = (a.exact_val(), b.exact_val()) {
                    let v = av | bv;
                    return (Self::range(v, v, eff_ty, external), None);
                }
                (Self::top(eff_ty, external), None)
            }
            BinOp::BitXor => {
                if let (Some(av), Some(bv)) = (a.exact_val(), b.exact_val()) {
                    let v = av ^ bv;
                    return (Self::range(v, v, eff_ty, external), None);
                }
                (Self::top(eff_ty, external), None)
            }
            _ => (Self::top(eff_ty, external), None),
        }
    }

    /// Sound abstract unary arithmetic (`-x`, `+x`, `!x`, `~x`).
    pub fn eval_unary(op: UnaryOp, a: &Self, res_ty: MirType) -> (Self, Option<NumericFault>) {
        let eff_ty = if res_ty != MirType::Unknown {
            res_ty
        } else {
            a.ty.clone()
        };
        match op {
            UnaryOp::Plus => (
                Self {
                    ty: eff_ty,
                    ..a.clone()
                },
                None,
            ),
            UnaryOp::Neg => {
                if !a.is_known {
                    return (Self::top(eff_ty, a.external), None);
                }
                let raw_lo = a.hi.saturating_neg();
                let raw_hi = a.lo.saturating_neg();
                let i128_ovf = a.lo == i128::MIN;
                finalize_arith_bounds(
                    BinOp::Sub,
                    raw_lo,
                    raw_hi,
                    i128_ovf,
                    false,
                    eff_ty,
                    a.external,
                )
            }
            UnaryOp::Not => {
                if a.is_definitely_zero() {
                    (Self::exact(1, MirType::Bool), None)
                } else if a.is_known && (a.lo > 0 || a.hi < 0) {
                    (Self::exact(0, MirType::Bool), None)
                } else {
                    (Self::range(0, 1, MirType::Bool, a.external), None)
                }
            }
            UnaryOp::BitNot => {
                if let Some(v) = a.exact_val() {
                    let res = truncate_int_to_type(!v, &eff_ty);
                    (Self::range(res, res, eff_ty, a.external), None)
                } else {
                    (Self::top(eff_ty, a.external), None)
                }
            }
        }
    }

    /// Sound integer narrowing / widening cast with exact constant-boundary and external
    /// truncation detection.
    pub fn eval_cast(a: &Self, dst_ty: MirType) -> (Self, Option<NumericFault>) {
        if matches!(dst_ty, MirType::Bool) {
            let res = if a.is_definitely_zero() {
                Self::exact(0, MirType::Bool)
            } else if a.is_known && (a.lo > 0 || a.hi < 0) {
                Self::exact(1, MirType::Bool)
            } else {
                Self::range(0, 1, MirType::Bool, a.external)
            };
            return (res, None);
        }

        let Some((ty_min, ty_max)) = dst_ty.int_bounds() else {
            return (
                Self {
                    ty: dst_ty,
                    ..a.clone()
                },
                None,
            );
        };

        if a.is_known {
            if a.lo < ty_min || a.hi > ty_max {
                let fault = NumericFault::NarrowingTruncation {
                    src_lo: a.lo,
                    src_hi: a.hi,
                    dst_ty: dst_ty.clone(),
                };
                let res = if a.lo == a.hi {
                    let wrapped = truncate_int_to_type(a.lo, &dst_ty);
                    Self {
                        lo: wrapped,
                        hi: wrapped,
                        ty: dst_ty,
                        external: a.external,
                        is_known: true,
                        non_zero: wrapped != 0,
                        sym: None,
                    }
                } else {
                    Self::top(dst_ty, a.external)
                };
                return (res, Some(fault));
            }
            return (
                Self {
                    lo: a.lo,
                    hi: a.hi,
                    ty: dst_ty,
                    external: a.external,
                    is_known: true,
                    non_zero: a.non_zero || a.lo > 0 || a.hi < 0,
                    sym: a.sym.clone(),
                },
                None,
            );
        }

        if a.external
            && let MirType::Int { bits, signed } = dst_ty
            && (bits < 64
                || matches!(
                    a.ty,
                    MirType::Int {
                        bits: src_bits,
                        signed: src_signed,
                    } if bits < src_bits || signed != src_signed
                ))
        {
            let fault = NumericFault::NarrowingTruncation {
                src_lo: i64::MIN as i128,
                src_hi: i64::MAX as i128,
                dst_ty: dst_ty.clone(),
            };
            return (Self::top(dst_ty, true), Some(fault));
        }

        (Self::top(dst_ty, a.external), None)
    }
}

fn int_width_bits(ty: &MirType) -> u8 {
    match *ty {
        MirType::Int { bits, .. } if bits > 0 => bits,
        _ => 32,
    }
}

fn checked_shl_i128(val: i128, shift: u32) -> i128 {
    if shift >= 127 {
        return if val >= 0 { i128::MAX } else { i128::MIN };
    }
    let mul = 1i128 << shift;
    val.saturating_mul(mul)
}

fn truncate_int_to_type(val: i128, ty: &MirType) -> i128 {
    match *ty {
        MirType::Int {
            bits,
            signed: false,
        } => match bits {
            0 => 0,
            128 => val,
            b if b < 128 => val & ((1i128 << b) - 1),
            _ => val,
        },
        MirType::Int { bits, signed: true } => match bits {
            0 => 0,
            128 => val,
            b if b < 128 => {
                let shift = 128 - u32::from(b);
                (val << shift) >> shift
            }
            _ => val,
        },
        MirType::Bool => i128::from(val != 0),
        _ => val,
    }
}

fn finalize_arith_bounds(
    op: BinOp,
    raw_lo: i128,
    raw_hi: i128,
    i128_ovf: bool,
    i128_udf: bool,
    eff_ty: MirType,
    external: bool,
) -> (NumInterval, Option<NumericFault>) {
    let Some((ty_min, ty_max)) = eff_ty.int_bounds() else {
        return (NumInterval::range(raw_lo, raw_hi, eff_ty, external), None);
    };

    if i128_ovf || raw_hi > ty_max {
        let fault = NumericFault::IntOverflow {
            op,
            min: raw_lo,
            max: raw_hi,
            ty_min,
            ty_max,
        };
        let res = if !i128_ovf && raw_lo == raw_hi {
            let wrapped = truncate_int_to_type(raw_lo, &eff_ty);
            NumInterval::range(wrapped, wrapped, eff_ty, external)
        } else {
            NumInterval::top(eff_ty, external)
        };
        return (res, Some(fault));
    }

    if i128_udf || raw_lo < ty_min {
        let fault = NumericFault::IntUnderflow {
            op,
            min: raw_lo,
            max: raw_hi,
            ty_min,
            ty_max,
        };
        let res = if !i128_udf && raw_lo == raw_hi {
            let wrapped = truncate_int_to_type(raw_lo, &eff_ty);
            NumInterval::range(wrapped, wrapped, eff_ty, external)
        } else {
            NumInterval::top(eff_ty, external)
        };
        return (res, Some(fault));
    }

    (NumInterval::range(raw_lo, raw_hi, eff_ty, external), None)
}

fn eval_cmp_interval(op: BinOp, a: &NumInterval, b: &NumInterval) -> (i128, i128) {
    if !a.is_known || !b.is_known {
        return (0, 1);
    }
    match op {
        BinOp::Eq => {
            if a.lo == a.hi && b.lo == b.hi && a.lo == b.lo {
                (1, 1)
            } else if a.hi < b.lo || b.hi < a.lo {
                (0, 0)
            } else {
                (0, 1)
            }
        }
        BinOp::Ne => {
            if a.lo == a.hi && b.lo == b.hi && a.lo == b.lo {
                (0, 0)
            } else if a.hi < b.lo || b.hi < a.lo {
                (1, 1)
            } else {
                (0, 1)
            }
        }
        BinOp::Lt => {
            if a.hi < b.lo {
                (1, 1)
            } else if a.lo >= b.hi {
                (0, 0)
            } else {
                (0, 1)
            }
        }
        BinOp::Le => {
            if a.hi <= b.lo {
                (1, 1)
            } else if a.lo > b.hi {
                (0, 0)
            } else {
                (0, 1)
            }
        }
        BinOp::Gt => {
            if a.lo > b.hi {
                (1, 1)
            } else if a.hi <= b.lo {
                (0, 0)
            } else {
                (0, 1)
            }
        }
        BinOp::Ge => {
            if a.lo >= b.hi {
                (1, 1)
            } else if a.hi < b.lo {
                (0, 0)
            } else {
                (0, 1)
            }
        }
        _ => (0, 1),
    }
}

pub(super) fn join_mir_type(a: &MirType, b: &MirType) -> MirType {
    if a == b {
        return a.clone();
    }
    if matches!(a, MirType::Unknown) {
        return b.clone();
    }
    if matches!(b, MirType::Unknown) {
        return a.clone();
    }
    match (a, b) {
        (
            MirType::Int {
                bits: ba,
                signed: sa,
            },
            MirType::Int {
                bits: bb,
                signed: sb,
            },
        ) => MirType::Int {
            bits: (*ba).max(*bb),
            signed: *sa || *sb,
        },
        (MirType::Float { bits: ba }, MirType::Float { bits: bb }) => MirType::Float {
            bits: (*ba).max(*bb),
        },
        _ => MirType::Unknown,
    }
}

/// Exact language-specification primitive type-bound constant.
#[derive(Clone, Debug, PartialEq)]
pub enum PrimitiveBound {
    Int { val: i128, ty: MirType },
    Float { val: f64, ty: MirType },
}

/// Resolves standard C/C++, Java, C#, and Rust primitive numeric type-bound constants
/// (e.g. `CHAR_MAX`, `CHAR_MIN`, `INT8_MAX`, `UINT64_MAX`, `SIZE_MAX`, `Byte.MAX_VALUE`,
/// `Character.MAX_VALUE`, `byte.MaxValue`, `sbyte.MinValue`, `Int32.MaxValue`, `Double.MAX_VALUE`).
pub fn resolve_primitive_type_bound(path: &str) -> Option<PrimitiveBound> {
    let mk_i = |val: i128, bits: u8, signed: bool| {
        Some(PrimitiveBound::Int {
            val,
            ty: MirType::Int { bits, signed },
        })
    };
    let mk_f = |val: f64, bits: u8| {
        Some(PrimitiveBound::Float {
            val,
            ty: MirType::Float { bits },
        })
    };

    let norm_owned = path.trim().replace("::", ".");
    let norm = norm_owned
        .strip_prefix("java.lang.")
        .or_else(|| norm_owned.strip_prefix("System."))
        .or_else(|| norm_owned.strip_prefix("std."))
        .unwrap_or(norm_owned.as_str());

    match norm {
        "Byte.MAX_VALUE" | "sbyte.MaxValue" | "SByte.MaxValue" | "SCHAR_MAX" | "CHAR_MAX"
        | "INT8_MAX" | "i8.MAX" => mk_i(i128::from(i8::MAX), 8, true),
        "Byte.MIN_VALUE" | "sbyte.MinValue" | "SByte.MinValue" | "SCHAR_MIN" | "CHAR_MIN"
        | "INT8_MIN" | "i8.MIN" => mk_i(i128::from(i8::MIN), 8, true),
        "byte.MaxValue" | "Byte.MaxValue" | "UCHAR_MAX" | "UINT8_MAX" | "u8.MAX" => {
            mk_i(i128::from(u8::MAX), 8, false)
        }
        "byte.MinValue" | "Byte.MinValue" | "u8.MIN" => mk_i(0, 8, false),
        "Short.MAX_VALUE" | "short.MaxValue" | "Int16.MaxValue" | "SHRT_MAX" | "INT16_MAX"
        | "i16.MAX" => mk_i(i128::from(i16::MAX), 16, true),
        "Short.MIN_VALUE" | "short.MinValue" | "Int16.MinValue" | "SHRT_MIN" | "INT16_MIN"
        | "i16.MIN" => mk_i(i128::from(i16::MIN), 16, true),
        "ushort.MaxValue"
        | "UInt16.MaxValue"
        | "USHRT_MAX"
        | "UINT16_MAX"
        | "Character.MAX_VALUE"
        | "char.MaxValue"
        | "Char.MaxValue"
        | "u16.MAX" => mk_i(i128::from(u16::MAX), 16, false),
        "ushort.MinValue"
        | "UInt16.MinValue"
        | "Character.MIN_VALUE"
        | "char.MinValue"
        | "Char.MinValue"
        | "u16.MIN" => mk_i(0, 16, false),
        "Integer.MAX_VALUE" | "int.MaxValue" | "Int32.MaxValue" | "INT_MAX" | "INT32_MAX"
        | "i32.MAX" => mk_i(i128::from(i32::MAX), 32, true),
        "Integer.MIN_VALUE" | "int.MinValue" | "Int32.MinValue" | "INT_MIN" | "INT32_MIN"
        | "i32.MIN" => mk_i(i128::from(i32::MIN), 32, true),
        "uint.MaxValue" | "UInt32.MaxValue" | "UINT_MAX" | "UINT32_MAX" | "u32.MAX" => {
            mk_i(i128::from(u32::MAX), 32, false)
        }
        "uint.MinValue" | "UInt32.MinValue" | "u32.MIN" => mk_i(0, 32, false),
        "Long.MAX_VALUE" | "long.MaxValue" | "Int64.MaxValue" | "LONG_MAX" | "LLONG_MAX"
        | "INT64_MAX" | "i64.MAX" => mk_i(i128::from(i64::MAX), 64, true),
        "Long.MIN_VALUE" | "long.MinValue" | "Int64.MinValue" | "LONG_MIN" | "LLONG_MIN"
        | "INT64_MIN" | "i64.MIN" => mk_i(i128::from(i64::MIN), 64, true),
        "ulong.MaxValue" | "UInt64.MaxValue" | "ULONG_MAX" | "ULLONG_MAX" | "UINT64_MAX"
        | "SIZE_MAX" | "u64.MAX" => mk_i(i128::from(u64::MAX), 64, false),
        "ulong.MinValue" | "UInt64.MinValue" | "u64.MIN" => mk_i(0, 64, false),
        "Float.MAX_VALUE" | "float.MaxValue" | "Single.MaxValue" | "FLT_MAX" | "f32.MAX" => {
            mk_f(f64::from(f32::MAX), 32)
        }
        "Float.MIN_VALUE" | "FLT_MIN" => mk_f(f64::from(f32::MIN_POSITIVE), 32),
        "float.MinValue" | "Single.MinValue" | "f32.MIN" => mk_f(f64::from(f32::MIN), 32),
        "Double.MAX_VALUE" | "double.MaxValue" | "Double.MaxValue" | "DBL_MAX" | "f64.MAX" => {
            mk_f(f64::MAX, 64)
        }
        "Double.MIN_VALUE" | "DBL_MIN" => mk_f(f64::MIN_POSITIVE, 64),
        "double.MinValue" | "Double.MinValue" | "f64.MIN" => mk_f(f64::MIN, 64),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primitive_type_bounds_and_sqrt_interval_exactness() {
        let i8_t = MirType::Int {
            bits: 8,
            signed: true,
        };
        let u8_t = MirType::Int {
            bits: 8,
            signed: false,
        };
        let u16_t = MirType::Int {
            bits: 16,
            signed: false,
        };
        let u64_t = MirType::Int {
            bits: 64,
            signed: false,
        };
        assert_eq!(
            resolve_primitive_type_bound("CHAR_MAX"),
            Some(PrimitiveBound::Int { val: 127, ty: i8_t })
        );
        assert_eq!(
            resolve_primitive_type_bound("UINT64_MAX"),
            Some(PrimitiveBound::Int {
                val: i128::from(u64::MAX),
                ty: u64_t
            })
        );
        assert_eq!(
            resolve_primitive_type_bound("Character.MAX_VALUE"),
            Some(PrimitiveBound::Int {
                val: 65535,
                ty: u16_t
            })
        );
        assert_eq!(
            resolve_primitive_type_bound("byte.MaxValue"),
            Some(PrimitiveBound::Int {
                val: 255,
                ty: u8_t.clone()
            })
        );
        let (flt, iv) = NumInterval::exact(255, u8_t).sqrt();
        assert_eq!(iv.exact_val(), Some(15));
        assert!(flt.val.is_some_and(|v| (v - 255.0f64.sqrt()).abs() < 1e-12));
    }

    #[test]
    fn f64_to_f32_narrowing_truncation_and_nonzero_int_div() {
        let f64_ty = MirType::Float { bits: 64 };
        let f32_ty = MirType::Float { bits: 32 };
        let (_, fault) = FloatState::top(true).cast_to_float(&f64_ty, f32_ty.clone());
        assert!(matches!(
            fault,
            Some(NumericFault::NarrowingTruncation {
                dst_ty: MirType::Float { bits: 32 },
                ..
            })
        ));
        let (_, def_fault) = FloatState::exact(f64::MAX).cast_to_float(&f64_ty, f32_ty.clone());
        assert!(def_fault.as_ref().is_some_and(NumericFault::is_definite));
        let (_, safe_fault) = FloatState::range(-100.0, 100.0, true).cast_to_float(&f64_ty, f32_ty);
        assert!(safe_fault.is_none());

        let i32_ty = MirType::Int {
            bits: 32,
            signed: true,
        };
        let refined = NumInterval::top(i32_ty.clone(), true)
            .refine_cmp(BinOp::Ne, 0)
            .expect("non-zero feasible");
        assert!(!refined.contains_zero());
        let (_, div_fault) = NumInterval::eval_binop(
            BinOp::Div,
            &NumInterval::exact(100, i32_ty.clone()),
            &refined,
            i32_ty,
        );
        assert!(div_fault.is_none());
    }
}
