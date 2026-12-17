//! Unified abstract value (`MirVal`) stored in MIR locals, globals, fields, array elements, and
//! union cells.

use maple_abi::TS_MAYBE_NULL;

use crate::ir::MirType;

use super::guard::PredOrigin;
use super::memory::{InitState, PtrVal};
use super::numeric::{FloatState, NumInterval, NumericFault, join_mir_type};
use super::string::StrDomain;

/// Typestate bit marking a pointer/string measured or populated as narrow (`char`, 1-byte) text.
pub const TS_CHAR_NARROW: u64 = 1u64 << 54;
/// Typestate bit marking a pointer/string measured or populated as wide (`wchar_t`, 4-byte) text.
pub const TS_CHAR_WIDE: u64 = 1u64 << 55;
/// Must-safe bit (`ts_must_safe`, AND-joined across CFG edges) marking an integer derived from
/// an already-in-memory buffer/string/collection length (`s.Length`, `s.length()`, `strlen(s)`,
/// `len(s)`). Iterating up to an already-resident buffer's own length is O(|s|) linear traversal,
/// not an amplifying CWE-400 integer loop bound.
pub const TS_LINEAR_LEN: u64 = 1u64 << 56;
/// Denning confidentiality bit (`typestate`, OR-joined): high-confidentiality secret/credential.
pub const TS_CONF_SECRET: u64 = 1u64 << 57;
/// Dolev-Yao confidentiality bit (`typestate`, OR-joined): data read from a cleartext network channel.
pub const TS_CONF_PLAIN_NET_DATA: u64 = 1u64 << 58;
/// Dolev-Yao channel bit (`typestate`, OR-joined): unencrypted network socket/connection/stream handle.
pub const TS_CONF_PLAIN_NET_CHAN: u64 = 1u64 << 59;
/// Dolev-Yao channel bit (`typestate`, OR-joined): TLS/SSL-encrypted network channel handle.
pub const TS_CONF_TLS_CHAN: u64 = 1u64 << 60;
/// Bitmask of confidentiality data provenance bits (secret or cleartext network data).
pub const TS_CONF_DATA_MASK: u64 = TS_CONF_SECRET | TS_CONF_PLAIN_NET_DATA;
/// Bitmask of all Denning-Dolev-Yao confidentiality bits in `typestate`.
pub const TS_CONF_MASK: u64 =
    TS_CONF_SECRET | TS_CONF_PLAIN_NET_DATA | TS_CONF_PLAIN_NET_CHAN | TS_CONF_TLS_CHAN;
/// Must-safe bit (`ts_must_safe`, AND-joined): value cryptographically encrypted, decrypted, or hashed.
pub const TS_CONF_DECLASSIFIED: u64 = 1u64 << 57;

/// Dual-boundary HTTP I/O channel provenance for zero-rule request/response algebra.
///
/// - [`ChannelKind::InputHttp`]: inbound HTTP request handle (or derived sub-handle such as
///   `req.query`, `r.URL.Query()`, `req.cookies`). Field/index reads and non-predicate calls
///   monotonically yield tainted input preserving `InputHttp`.
/// - [`ChannelKind::OutputHttp`]: outbound HTTP response handle (or derived writer/stream such
///   as `resp.getWriter()`, `resp.getOutputStream()`). Derived return handles inherit
///   `OutputHttp`; tainted writes verify redirect/header/XSS sinks via differential oracles.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub enum ChannelKind {
    #[default]
    None,
    InputHttp,
    OutputHttp,
}

impl ChannelKind {
    /// Sound lattice join: a concrete HTTP channel dominates `None`, while distinct
    /// channels (`InputHttp` vs `OutputHttp`) stay distinct.
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::None, x) | (x, Self::None) => x,
            (Self::InputHttp, Self::InputHttp) => Self::InputHttp,
            (Self::OutputHttp, Self::OutputHttp) => Self::OutputHttp,
            (Self::InputHttp, Self::OutputHttp) | (Self::OutputHttp, Self::InputHttp) => Self::None,
        }
    }
}

/// Unified abstract value stored in MIR locals, globals, fields, array elements, and union cells.
#[derive(Clone, Debug, PartialEq)]
pub struct MirVal {
    pub ty: MirType,
    pub init: InitState,
    pub num: NumInterval,
    pub flt: Option<FloatState>,
    pub str_dom: StrDomain,
    pub ptr: Option<PtrVal>,
    pub may_be_null: bool,
    pub definitely_null: bool,
    pub fn_ref: Option<String>,
    pub typestate: u64,
    pub ts_must_safe: u64,
    pub regex_pat: Option<String>,
    pub pred_origin: Option<PredOrigin>,
    /// True when a zero return value represents predicate satisfaction (e.g. `strcmp`/`regexec`).
    pub zero_means_true: bool,
    /// Dual-boundary HTTP channel provenance (`InputHttp` / `OutputHttp` / `None`).
    pub channel: ChannelKind,
}

impl MirVal {
    /// Uninitialized value of type `ty`.
    pub fn uninit(ty: MirType) -> Self {
        let str_dom = if ty.is_numeric() || matches!(ty, MirType::Bool) {
            StrDomain::numeric_clean()
        } else {
            StrDomain::unknown_clean()
        };
        let flt = if ty.is_float() {
            Some(FloatState::top(false))
        } else {
            None
        };
        Self {
            num: NumInterval::top(ty.clone(), false),
            ty,
            init: InitState::Uninit,
            flt,
            str_dom,
            ptr: None,
            may_be_null: false,
            definitely_null: false,
            fn_ref: None,
            typestate: 0,
            ts_must_safe: 0,
            regex_pat: None,
            pred_origin: None,
            zero_means_true: false,
            channel: ChannelKind::None,
        }
    }

    /// Returns the non-negative linear length value of an already-in-memory string or collection.
    pub fn linear_length_of(subj: &MirVal) -> Self {
        let i64_ty = MirType::Int {
            bits: 64,
            signed: true,
        };
        let mut v = if let Some(ref lit) = subj.str_dom.exact_lit {
            Self::from_int(lit.len() as i128, i64_ty)
        } else {
            let mut out = Self::unknown(i64_ty.clone());
            out.num = NumInterval::range(
                0,
                i32::MAX as i128,
                i64_ty,
                subj.str_dom.source_bits != 0 || subj.num.external,
            );
            out.str_dom = StrDomain::numeric_clean();
            out
        };
        v.ts_must_safe |= TS_LINEAR_LEN;
        v
    }

    /// Returns `true` if this scalar value carries string taint or confidentiality provenance.
    #[inline]
    pub const fn carries_str_or_conf(&self) -> bool {
        self.str_dom.source_bits != 0
            || (self.typestate & TS_CONF_DATA_MASK) != 0
            || (self.ts_must_safe & TS_CONF_DECLASSIFIED) != 0
    }

    /// Propagates Denning confidentiality data bits from input operands into `self`
    /// (for string concatenation, formatting, and non-barrier encodings).
    pub fn propagate_conf_from(&mut self, inputs: &[&MirVal]) {
        let mut data_bits = 0u64;
        let mut any_declass = false;
        for inp in inputs {
            data_bits |= inp.typestate & TS_CONF_DATA_MASK;
            if (inp.ts_must_safe & TS_CONF_DECLASSIFIED) != 0 {
                any_declass = true;
            }
        }
        if data_bits != 0 {
            self.typestate |= data_bits;
            self.ts_must_safe &= !TS_CONF_DECLASSIFIED;
        } else if any_declass {
            self.ts_must_safe |= TS_CONF_DECLASSIFIED;
        }
    }

    /// Initialized but otherwise unconstrained value of type `ty`.
    pub fn unknown(ty: MirType) -> Self {
        let mut v = Self::uninit(ty);
        v.init = InitState::Init;
        v
    }

    /// Exact integer constant.
    pub fn from_int(val: i128, ty: MirType) -> Self {
        Self {
            num: NumInterval::exact(val, ty.clone()),
            ty,
            init: InitState::Init,
            flt: None,
            str_dom: StrDomain::numeric_clean(),
            ptr: None,
            may_be_null: false,
            definitely_null: false,
            fn_ref: None,
            typestate: 0,
            ts_must_safe: 0,
            regex_pat: None,
            pred_origin: None,
            zero_means_true: false,
            channel: ChannelKind::None,
        }
    }

    /// Exact boolean constant.
    pub fn from_bool(b: bool) -> Self {
        Self::from_int(i128::from(b), MirType::Bool)
    }

    /// Exact floating-point constant.
    pub fn from_float(val: f64, ty: MirType) -> Self {
        Self {
            num: NumInterval::unknown(),
            ty,
            init: InitState::Init,
            flt: Some(FloatState::exact(val)),
            str_dom: StrDomain::numeric_clean(),
            ptr: None,
            may_be_null: false,
            definitely_null: false,
            fn_ref: None,
            typestate: 0,
            ts_must_safe: 0,
            regex_pat: None,
            pred_origin: None,
            zero_means_true: false,
            channel: ChannelKind::None,
        }
    }

    /// Exact constant string literal.
    pub fn from_string(s: impl Into<String>) -> Self {
        Self {
            ty: MirType::Str,
            init: InitState::Init,
            num: NumInterval::unknown(),
            flt: None,
            str_dom: StrDomain::constant(s),
            ptr: None,
            may_be_null: false,
            definitely_null: false,
            fn_ref: None,
            typestate: 0,
            ts_must_safe: 0,
            regex_pat: None,
            pred_origin: None,
            zero_means_true: false,
            channel: ChannelKind::None,
        }
    }

    /// Definite NULL pointer / null reference value.
    pub fn null(ty: MirType) -> Self {
        Self {
            ty,
            init: InitState::Init,
            num: NumInterval::exact(
                0,
                MirType::Int {
                    bits: 64,
                    signed: false,
                },
            ),
            flt: None,
            str_dom: StrDomain::unknown_clean(),
            ptr: None,
            may_be_null: true,
            definitely_null: true,
            fn_ref: None,
            typestate: TS_MAYBE_NULL,
            ts_must_safe: 0,
            regex_pat: None,
            pred_origin: None,
            zero_means_true: false,
            channel: ChannelKind::None,
        }
    }

    /// Non-null pointer value referencing a [`super::memory::MemoryRegion`].
    pub fn from_ptr(ptr: PtrVal, ty: MirType) -> Self {
        Self {
            ty,
            init: InitState::Init,
            num: NumInterval::unknown(),
            flt: None,
            str_dom: StrDomain::unknown_clean(),
            ptr: Some(ptr),
            may_be_null: false,
            definitely_null: false,
            fn_ref: None,
            typestate: 0,
            ts_must_safe: 0,
            regex_pat: None,
            pred_origin: None,
            zero_means_true: false,
            channel: ChannelKind::None,
        }
    }

    /// Function pointer / closure reference value.
    pub fn from_fn_ref(name: impl Into<String>) -> Self {
        Self {
            ty: MirType::Ptr { elem_bits: None },
            init: InitState::Init,
            num: NumInterval::unknown(),
            flt: None,
            str_dom: StrDomain::unknown_clean(),
            ptr: None,
            may_be_null: false,
            definitely_null: false,
            fn_ref: Some(name.into()),
            typestate: 0,
            ts_must_safe: 0,
            regex_pat: None,
            pred_origin: None,
            zero_means_true: false,
            channel: ChannelKind::None,
        }
    }

    /// Compiled regular-expression pattern value.
    pub fn from_regex(pattern: impl Into<String>) -> Self {
        Self {
            ty: MirType::Aggregate,
            init: InitState::Init,
            num: NumInterval::unknown(),
            flt: None,
            str_dom: StrDomain::unknown_clean(),
            ptr: None,
            may_be_null: false,
            definitely_null: false,
            fn_ref: None,
            typestate: 0,
            ts_must_safe: 0,
            regex_pat: Some(pattern.into()),
            pred_origin: None,
            zero_means_true: false,
            channel: ChannelKind::None,
        }
    }

    /// Untrusted symbolic string value with source provenance and active hazard bits.
    pub fn tainted_str(
        source_bits: u64,
        hazards: u64,
        origin_var: Option<String>,
        origin_span: Option<(u32, u32)>,
    ) -> Self {
        Self {
            ty: MirType::Str,
            init: InitState::Init,
            num: NumInterval::unknown(),
            flt: None,
            str_dom: StrDomain::tainted(source_bits, hazards, origin_var, origin_span),
            ptr: None,
            may_be_null: false,
            definitely_null: false,
            fn_ref: None,
            typestate: 0,
            ts_must_safe: 0,
            regex_pat: None,
            pred_origin: None,
            zero_means_true: false,
            channel: ChannelKind::None,
        }
    }

    /// Untrusted symbolic integer value (carries numeric cleanliness by the universal type theorem).
    pub fn tainted_int(ty: MirType, sym: Option<String>) -> Self {
        let mut num = NumInterval::top(ty.clone(), true);
        num.sym = sym;
        Self {
            ty,
            init: InitState::Init,
            num,
            flt: None,
            str_dom: StrDomain::numeric_clean(),
            ptr: None,
            may_be_null: false,
            definitely_null: false,
            fn_ref: None,
            typestate: 0,
            ts_must_safe: 0,
            regex_pat: None,
            pred_origin: None,
            zero_means_true: false,
            channel: ChannelKind::None,
        }
    }

    /// Boolean temporary carrying a semantic [`PredOrigin`].
    pub fn with_pred(mut self, pred: PredOrigin) -> Self {
        self.pred_origin = Some(pred);
        self
    }

    /// Marks whether a zero integer return value represents predicate satisfaction
    /// (`true` for C-style `strcmp`/`regexec`, `false` for `preg_match`/booleans).
    pub fn with_zero_means_true(mut self, zero_means_true: bool) -> Self {
        self.zero_means_true = zero_means_true;
        self
    }

    /// Attaches a dual-boundary HTTP [`ChannelKind`] to this value.
    pub fn with_channel(mut self, channel: ChannelKind) -> Self {
        self.channel = channel;
        self
    }

    /// Casts this value to `dst_ty`, applying the universal numeric type theorem and detecting
    /// integer or float-to-integer narrowing truncation.
    pub fn cast_to(&self, dst_ty: MirType) -> (Self, Option<NumericFault>) {
        if dst_ty.is_int() {
            if let Some(flt) = &self.flt {
                let (num, fault) = flt.cast_to_int(dst_ty.clone());
                let out = Self {
                    ty: dst_ty,
                    init: self.init,
                    num,
                    flt: None,
                    str_dom: StrDomain::numeric_clean(),
                    ptr: None,
                    may_be_null: false,
                    definitely_null: false,
                    fn_ref: None,
                    typestate: self.typestate & !TS_MAYBE_NULL,
                    ts_must_safe: self.ts_must_safe,
                    regex_pat: None,
                    pred_origin: None,
                    zero_means_true: false,
                    channel: ChannelKind::None,
                };
                return (out, fault);
            }
            if self.ty.is_float() {
                let flt = FloatState::top(self.num.external || self.str_dom.source_bits != 0);
                let (num, fault) = flt.cast_to_int(dst_ty.clone());
                let out = Self {
                    ty: dst_ty,
                    init: self.init,
                    num,
                    flt: None,
                    str_dom: StrDomain::numeric_clean(),
                    ptr: None,
                    may_be_null: false,
                    definitely_null: false,
                    fn_ref: None,
                    typestate: self.typestate & !TS_MAYBE_NULL,
                    ts_must_safe: self.ts_must_safe,
                    regex_pat: None,
                    pred_origin: None,
                    zero_means_true: false,
                    channel: ChannelKind::None,
                };
                return (out, fault);
            }
            let (num, fault) = NumInterval::eval_cast(&self.num, dst_ty.clone());
            let out = Self {
                ty: dst_ty,
                init: self.init,
                num,
                flt: None,
                str_dom: StrDomain::numeric_clean(),
                ptr: None,
                may_be_null: false,
                definitely_null: false,
                fn_ref: None,
                typestate: self.typestate & !TS_MAYBE_NULL,
                ts_must_safe: self.ts_must_safe,
                regex_pat: None,
                pred_origin: None,
                zero_means_true: false,
                channel: ChannelKind::None,
            };
            return (out, fault);
        }

        if matches!(dst_ty, MirType::Bool) {
            let (num, fault) = NumInterval::eval_cast(&self.num, MirType::Bool);
            let out = Self {
                ty: MirType::Bool,
                init: self.init,
                num,
                flt: None,
                str_dom: StrDomain::numeric_clean(),
                ptr: None,
                may_be_null: false,
                definitely_null: false,
                fn_ref: None,
                typestate: self.typestate & !TS_MAYBE_NULL,
                ts_must_safe: self.ts_must_safe,
                regex_pat: None,
                pred_origin: self.pred_origin.clone(),
                zero_means_true: self.zero_means_true,
                channel: ChannelKind::None,
            };
            return (out, fault);
        }

        if dst_ty.is_float() {
            let (flt, fault) = if let Some(f) = &self.flt {
                f.cast_to_float(&self.ty, dst_ty.clone())
            } else if self.num.is_known {
                (
                    FloatState::range(self.num.lo as f64, self.num.hi as f64, self.num.external),
                    None,
                )
            } else {
                (
                    FloatState::top(self.num.external || self.str_dom.source_bits != 0),
                    None,
                )
            };
            let out = Self {
                ty: dst_ty,
                init: self.init,
                num: NumInterval::unknown(),
                flt: Some(flt),
                str_dom: StrDomain::numeric_clean(),
                ptr: None,
                may_be_null: false,
                definitely_null: false,
                fn_ref: None,
                typestate: self.typestate & !TS_MAYBE_NULL,
                ts_must_safe: self.ts_must_safe,
                regex_pat: None,
                pred_origin: None,
                zero_means_true: false,
                channel: ChannelKind::None,
            };
            return (out, fault);
        }

        let mut out = self.clone();
        out.ty = dst_ty;
        (out, None)
    }

    /// Sound lattice join across all numeric, float, string, pointer, nullability, and typestate
    /// components.
    pub fn join(&self, other: &Self) -> Self {
        let ty = join_mir_type(&self.ty, &other.ty);
        let init = self.init.join(other.init);
        let num = self.num.join(&other.num);
        let flt = match (&self.flt, &other.flt) {
            (Some(a), Some(b)) => Some(a.join(b)),
            (Some(a), None) => Some(a.clone()),
            (None, Some(b)) => Some(b.clone()),
            (None, None) => None,
        };
        let str_dom = self.str_dom.join(&other.str_dom);
        let ptr = match (&self.ptr, &other.ptr) {
            (Some(a), Some(b)) => Some(a.join(b)),
            (Some(a), None) => Some(a.clone()),
            (None, Some(b)) => Some(b.clone()),
            (None, None) => None,
        };
        let may_be_null = self.may_be_null || other.may_be_null;
        let definitely_null = self.definitely_null && other.definitely_null;
        let fn_ref = if self.fn_ref == other.fn_ref {
            self.fn_ref.clone()
        } else {
            None
        };
        let typestate = self.typestate | other.typestate;
        let ts_must_safe = self.ts_must_safe & other.ts_must_safe;
        let regex_pat = if self.regex_pat == other.regex_pat {
            self.regex_pat.clone()
        } else {
            None
        };
        let pred_origin = if self.pred_origin == other.pred_origin {
            self.pred_origin.clone()
        } else {
            None
        };

        Self {
            ty,
            init,
            num,
            flt,
            str_dom,
            ptr,
            may_be_null,
            definitely_null,
            fn_ref,
            typestate,
            ts_must_safe,
            regex_pat,
            pred_origin,
            zero_means_true: self.zero_means_true && other.zero_means_true,
            channel: self.channel.join(other.channel),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn channel_kind_lattice_join() {
        assert_eq!(ChannelKind::None.join(ChannelKind::None), ChannelKind::None);
        assert_eq!(
            ChannelKind::None.join(ChannelKind::InputHttp),
            ChannelKind::InputHttp
        );
        assert_eq!(
            ChannelKind::InputHttp.join(ChannelKind::None),
            ChannelKind::InputHttp
        );
        assert_eq!(
            ChannelKind::None.join(ChannelKind::OutputHttp),
            ChannelKind::OutputHttp
        );
        assert_eq!(
            ChannelKind::OutputHttp.join(ChannelKind::None),
            ChannelKind::OutputHttp
        );
        assert_eq!(
            ChannelKind::InputHttp.join(ChannelKind::InputHttp),
            ChannelKind::InputHttp
        );
        assert_eq!(
            ChannelKind::OutputHttp.join(ChannelKind::OutputHttp),
            ChannelKind::OutputHttp
        );
        assert_eq!(
            ChannelKind::InputHttp.join(ChannelKind::OutputHttp),
            ChannelKind::None
        );
        assert_eq!(
            ChannelKind::OutputHttp.join(ChannelKind::InputHttp),
            ChannelKind::None
        );

        let a = MirVal::unknown(MirType::Aggregate).with_channel(ChannelKind::OutputHttp);
        let b = MirVal::unknown(MirType::Aggregate);
        assert_eq!(a.join(&b).channel, ChannelKind::OutputHttp);
        let (casted, _) = a.cast_to(MirType::Int {
            bits: 32,
            signed: true,
        });
        assert_eq!(casted.channel, ChannelKind::None);

        let pa = MirVal::from_ptr(
            PtrVal::new(super::super::memory::RegionId(3)),
            MirType::Ptr {
                elem_bits: Some(32),
            },
        );
        let pb = MirVal::from_ptr(
            PtrVal::new(super::super::memory::RegionId(1)),
            MirType::Ptr {
                elem_bits: Some(32),
            },
        );
        let pj = pa.join(&pb);
        let p = pj.ptr.as_ref().expect("joined ptr");
        assert_eq!(p.region, super::super::memory::RegionId(1));
        assert_eq!(p.alt_regions, vec![super::super::memory::RegionId(3)]);
    }
}
