//! Pure Algebraic Abstract Domains for Maple v4 (`DE-WPDS + Hardened CSMI`).
//!
//! 1. `DualInterval`: Dual-approximation interval `(must_interval, may_interval)` over `i128`.
//! 2. `Typestate`: Dual pointer/resource lifecycle (`Uninit`, `Null`, `MaybeNull`, `Live`, `Freed`, `MaybeFreed`, `Unknown`).
//! 3. `DualAlphabet` (`(C^flat, C^sharp) in u16 x u16`) + `CharSet` + 64-bit `AlphabetEndomorphism` `(M, G)`.
//! 4. `StringTemplate`: Symbolic concatenation/format template with alphabet-annotated holes & strict `DirectRaw` provenance.
//! 5. `GuardWorld` (`S_guard`, `K <= 4` correlated guard disjuncts) inside `Env` to preserve correlated branch flags.

use std::collections::{BTreeMap, BTreeSet};

use ironoak_hir::HirType;

pub const INF: i128 = 100_000_000_000_000_000_000;
pub const NEG_INF: i128 = -INF;
pub const MAX_GUARD_WORLDS: usize = 4;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Interval {
    pub lo: i128,
    pub hi: i128,
}

impl Interval {
    pub const TOP: Self = Self {
        lo: NEG_INF,
        hi: INF,
    };

    #[inline]
    pub const fn exact(v: i128) -> Self {
        let clamped = clamp_inf(v);
        Self {
            lo: clamped,
            hi: clamped,
        }
    }

    #[inline]
    pub const fn range(lo: i128, hi: i128) -> Self {
        Self {
            lo: clamp_inf(lo),
            hi: clamp_inf(hi),
        }
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.lo > self.hi
    }

    #[inline]
    pub const fn is_top(self) -> bool {
        self.lo <= NEG_INF && self.hi >= INF
    }

    #[inline]
    pub const fn as_exact(self) -> Option<i128> {
        if self.lo == self.hi && !self.is_top() {
            Some(self.lo)
        } else {
            None
        }
    }

    #[inline]
    pub fn join(self, other: Self) -> Self {
        if self.is_empty() {
            return other;
        }
        if other.is_empty() {
            return self;
        }
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }

    #[inline]
    pub fn meet(self, other: Self) -> Self {
        Self {
            lo: self.lo.max(other.lo),
            hi: self.hi.min(other.hi),
        }
    }

    pub fn add_iv(self, other: Self) -> Self {
        if self.is_empty() || other.is_empty() {
            return Self { lo: 1, hi: 0 };
        }
        let lo = if self.lo <= NEG_INF || other.lo <= NEG_INF {
            NEG_INF
        } else {
            clamp_inf(self.lo.saturating_add(other.lo))
        };
        let hi = if self.hi >= INF || other.hi >= INF {
            INF
        } else {
            clamp_inf(self.hi.saturating_add(other.hi))
        };
        Self { lo, hi }
    }

    pub fn sub_iv(self, other: Self) -> Self {
        self.add_iv(other.neg_iv())
    }

    pub fn neg_iv(self) -> Self {
        if self.is_empty() {
            return self;
        }
        let lo = if self.hi >= INF {
            NEG_INF
        } else {
            clamp_inf(-self.hi)
        };
        let hi = if self.lo <= NEG_INF {
            INF
        } else {
            clamp_inf(-self.lo)
        };
        Self { lo, hi }
    }

    pub fn mul_iv(self, other: Self) -> Self {
        if self.is_empty() || other.is_empty() {
            return Self { lo: 1, hi: 0 };
        }
        if self.as_exact() == Some(0) || other.as_exact() == Some(0) {
            return Self::exact(0);
        }
        if self.is_top() || other.is_top() {
            return Self::TOP;
        }
        let prods = [
            sat_mul_inf(self.lo, other.lo),
            sat_mul_inf(self.lo, other.hi),
            sat_mul_inf(self.hi, other.lo),
            sat_mul_inf(self.hi, other.hi),
        ];
        let lo = *prods.iter().min().unwrap_or(&NEG_INF);
        let hi = *prods.iter().max().unwrap_or(&INF);
        Self { lo, hi }
    }

    pub fn div_iv(self, other: Self) -> Self {
        if self.is_empty() || other.is_empty() {
            return Self { lo: 1, hi: 0 };
        }
        if other.lo <= 0 && other.hi >= 0 {
            return Self::TOP;
        }
        if self.is_top() {
            return Self::TOP;
        }
        let quots = [
            self.lo / other.lo,
            self.lo / other.hi,
            self.hi / other.lo,
            self.hi / other.hi,
        ];
        Self::range(
            *quots.iter().min().unwrap_or(&NEG_INF),
            *quots.iter().max().unwrap_or(&INF),
        )
    }

    pub fn rem_iv(self, other: Self) -> Self {
        if let (Some(a), Some(b)) = (self.as_exact(), other.as_exact())
            && b != 0
        {
            return Self::exact(a % b);
        }
        if other.lo > 0 && other.hi < INF {
            if self.lo >= 0 {
                return Self::range(0, other.hi - 1);
            }
            return Self::range(-(other.hi - 1), other.hi - 1);
        }
        Self::TOP
    }
}

#[inline]
const fn clamp_inf(v: i128) -> i128 {
    if v < NEG_INF {
        NEG_INF
    } else if v > INF {
        INF
    } else {
        v
    }
}

fn sat_mul_inf(a: i128, b: i128) -> i128 {
    if a == 0 || b == 0 {
        return 0;
    }
    if a <= NEG_INF || a >= INF || b <= NEG_INF || b >= INF {
        return if (a < 0) ^ (b < 0) { NEG_INF } else { INF };
    }
    clamp_inf(a.saturating_mul(b))
}

/// Dual-Approximation Interval `(I_under, I_over)`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct DualInterval {
    pub must: Option<Interval>,
    pub may: Interval,
}

impl Default for DualInterval {
    fn default() -> Self {
        Self::TOP
    }
}

impl DualInterval {
    pub const TOP: Self = Self {
        must: None,
        may: Interval::TOP,
    };

    #[inline]
    pub const fn exact(v: i128) -> Self {
        let iv = Interval::exact(v);
        Self {
            must: Some(iv),
            may: iv,
        }
    }

    #[inline]
    pub const fn inductive_range(lo: i128, hi: i128) -> Self {
        let iv = Interval::range(lo, hi);
        Self {
            must: Some(iv),
            may: iv,
        }
    }

    #[inline]
    pub const fn may_only(lo: i128, hi: i128) -> Self {
        Self {
            must: None,
            may: Interval::range(lo, hi),
        }
    }

    #[inline]
    pub fn as_exact(self) -> Option<i128> {
        self.may.as_exact()
    }

    pub fn join(self, other: Self) -> Self {
        let may = self.may.join(other.may);
        let must = match (self.must, other.must) {
            (Some(a), Some(b)) if a == b => Some(a),
            _ => None,
        };
        Self { must, may }
    }

    pub fn refine_ne(self, c: i128) -> Self {
        let refine_iv = |iv: Interval| -> Interval {
            if iv.is_empty() {
                return iv;
            }
            if iv.lo == c && iv.hi == c {
                Interval { lo: 1, hi: 0 }
            } else if iv.lo == c {
                Interval::range(c.saturating_add(1), iv.hi)
            } else if iv.hi == c {
                Interval::range(iv.lo, c.saturating_sub(1))
            } else {
                iv
            }
        };
        let may = refine_iv(self.may);
        let must = self.must.and_then(|m| {
            let r = refine_iv(m);
            if r.is_empty() { None } else { Some(r) }
        });
        Self { must, may }
    }

    pub fn refine(self, bound: Interval) -> Self {
        let may = self.may.meet(bound);
        let must = self.must.and_then(|m| {
            let r = m.meet(bound);
            if r.is_empty() { None } else { Some(r) }
        });
        Self { must, may }
    }

    pub fn add_iv(self, other: Self) -> Self {
        let may = self.may.add_iv(other.may);
        let must = match (self.must, other.must) {
            (Some(a), Some(b)) if a.lo > NEG_INF && a.hi < INF && b.lo > NEG_INF && b.hi < INF => {
                if a.as_exact().is_some() || b.as_exact().is_some() {
                    Some(a.add_iv(b))
                } else {
                    None
                }
            }
            _ => None,
        };
        Self { must, may }
    }

    pub fn sub_iv(self, other: Self) -> Self {
        let may = self.may.sub_iv(other.may);
        let must = match (self.must, other.must) {
            (Some(a), Some(b)) if a.lo > NEG_INF && a.hi < INF && b.lo > NEG_INF && b.hi < INF => {
                if a.as_exact().is_some() || b.as_exact().is_some() {
                    Some(a.sub_iv(b))
                } else {
                    None
                }
            }
            _ => None,
        };
        Self { must, may }
    }

    pub fn neg_iv(self) -> Self {
        Self {
            must: self.must.map(Interval::neg_iv),
            may: self.may.neg_iv(),
        }
    }

    pub fn mul_iv(self, other: Self) -> Self {
        let may = self.may.mul_iv(other.may);
        let must = match (self.must, other.must) {
            (Some(a), Some(b)) if a.lo > NEG_INF && a.hi < INF && b.lo > NEG_INF && b.hi < INF => {
                if a.as_exact().is_some() || b.as_exact().is_some() {
                    Some(a.mul_iv(b))
                } else {
                    None
                }
            }
            _ => None,
        };
        Self { must, may }
    }

    pub fn div_iv(self, other: Self) -> Self {
        let may = self.may.div_iv(other.may);
        let must = match (self.must, other.must) {
            (Some(a), Some(b))
                if a.as_exact().is_some() && b.as_exact().is_some() && b.as_exact() != Some(0) =>
            {
                Some(a.div_iv(b))
            }
            _ => None,
        };
        Self { must, may }
    }

    pub fn rem_iv(self, other: Self) -> Self {
        let may = self.may.rem_iv(other.may);
        let must = match (self.must, other.must) {
            (Some(a), Some(b))
                if a.as_exact().is_some() && b.as_exact().is_some() && b.as_exact() != Some(0) =>
            {
                Some(a.rem_iv(b))
            }
            _ => None,
        };
        Self { must, may }
    }
}

/// Allocation origin for C/C++ CWE-590 (free non-heap) and CWE-762 (mismatched alloc/free).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum AllocOrigin {
    Stack,
    GlobalOrLit,
    HeapMalloc,
    HeapNewScalar,
    HeapNewArray,
    /// C++ non-`new` pointer-returning call (e.g. `(T*)fn(sz)` such as `alloca`/`ALLOCA`),
    /// which is illegal to pass to `delete` or `delete[]` under ISO C++ `[expr.delete]`.
    CppNonNewCall,
    Unknown,
}

impl AllocOrigin {
    pub fn join(self, other: Self) -> Self {
        if self == other { self } else { Self::Unknown }
    }
}

/// Dual Pointer / Resource Lifecycle Typestate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Typestate {
    Uninit,
    Null,
    MaybeNull {
        cap_bytes: Option<DualInterval>,
        cap_elems: Option<DualInterval>,
        elem_size: Option<usize>,
        from_malloc: bool,
    },
    Live {
        cap_bytes: Option<DualInterval>,
        cap_elems: Option<DualInterval>,
        elem_size: Option<usize>,
        is_stack: bool,
        pointee_var: Option<String>,
        offset_elems: DualInterval,
    },
    Freed,
    MaybeFreed,
    Unknown,
}

impl Typestate {
    /// Raw element capacity upper bound of the underlying allocation (before pointer offset).
    pub fn raw_cap_elems_upper(&self) -> Option<i128> {
        match self {
            Typestate::Live {
                cap_elems: Some(c), ..
            }
            | Typestate::MaybeNull {
                cap_elems: Some(c), ..
            } => {
                if c.may.hi < INF {
                    Some(c.may.hi.max(0))
                } else {
                    None
                }
            }
            Typestate::Live {
                cap_bytes: Some(cb),
                elem_size: Some(es),
                ..
            }
            | Typestate::MaybeNull {
                cap_bytes: Some(cb),
                elem_size: Some(es),
                ..
            } if *es > 0 && cb.may.hi < INF => Some((cb.may.hi / (*es as i128)).max(0)),
            _ => None,
        }
    }

    pub fn cap_elems_upper(&self) -> Option<i128> {
        let raw = self.raw_cap_elems_upper()?;
        let off = match self {
            Typestate::Live { offset_elems, .. } => offset_elems.may.lo.max(0),
            _ => 0,
        };
        Some((raw - off).max(0))
    }

    /// Remaining byte capacity upper bound of the underlying allocation (accounting for positive offset).
    pub fn cap_bytes_upper(&self) -> Option<i128> {
        match self {
            Typestate::Live {
                cap_bytes: Some(cb),
                elem_size,
                offset_elems,
                ..
            } if cb.may.hi < INF => {
                let es = elem_size.unwrap_or(1).max(1) as i128;
                let off_b = offset_elems.may.lo.max(0).saturating_mul(es);
                Some((cb.may.hi - off_b).max(0))
            }
            Typestate::MaybeNull {
                cap_bytes: Some(cb),
                ..
            } if cb.may.hi < INF => Some(cb.may.hi.max(0)),
            Typestate::Live {
                cap_elems: Some(ce),
                elem_size: Some(es),
                offset_elems,
                ..
            } if *es > 0 && ce.may.hi < INF => {
                let rem = (ce.may.hi - offset_elems.may.lo.max(0)).max(0);
                Some(rem.saturating_mul(*es as i128))
            }
            Typestate::MaybeNull {
                cap_elems: Some(ce),
                elem_size: Some(es),
                ..
            } if *es > 0 && ce.may.hi < INF => Some(ce.may.hi.max(0).saturating_mul(*es as i128)),
            _ => None,
        }
    }

    /// Minimum feasible byte capacity across joined concrete allocations (e.g. `if (c) malloc(10) else malloc(40)`).
    pub fn min_cap_bytes_feasible(&self) -> Option<i128> {
        match self {
            Typestate::Live {
                cap_bytes: Some(cb),
                ..
            }
            | Typestate::MaybeNull {
                cap_bytes: Some(cb),
                ..
            } if cb.may.lo > 0 && cb.may.hi < INF && cb.may.lo < cb.may.hi => Some(cb.may.lo),
            _ => None,
        }
    }

    /// Minimum feasible element capacity across joined concrete allocations (e.g. CWE-131 `if (c) malloc(10) else malloc(40)`).
    /// Returns `Some(lo)` ONLY when the allocation has a concrete finite interval `[lo, hi]` with `0 < lo < hi < INF`.
    pub fn min_cap_elems_feasible(&self) -> Option<i128> {
        let (lo, hi) = match self {
            Typestate::Live {
                cap_elems: Some(c), ..
            }
            | Typestate::MaybeNull {
                cap_elems: Some(c), ..
            } if c.may.lo > 0 && c.may.hi < INF && c.may.lo < c.may.hi => (c.may.lo, c.may.hi),
            Typestate::Live {
                cap_bytes: Some(cb),
                elem_size: Some(es),
                ..
            }
            | Typestate::MaybeNull {
                cap_bytes: Some(cb),
                elem_size: Some(es),
                ..
            } if *es > 0 && cb.may.lo > 0 && cb.may.hi < INF => {
                let lo = cb.may.lo / (*es as i128);
                let hi = cb.may.hi / (*es as i128);
                if lo > 0 && lo < hi {
                    (lo, hi)
                } else {
                    return None;
                }
            }
            _ => return None,
        };
        let _ = hi;
        Some(lo)
    }

    pub fn promote_non_null(&self) -> Self {
        match self {
            Typestate::MaybeNull {
                cap_bytes,
                cap_elems,
                elem_size,
                ..
            } => Typestate::Live {
                cap_bytes: *cap_bytes,
                cap_elems: *cap_elems,
                elem_size: *elem_size,
                is_stack: false,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            },
            Typestate::Unknown => Typestate::Live {
                cap_bytes: None,
                cap_elems: None,
                elem_size: None,
                is_stack: false,
                pointee_var: None,
                offset_elems: DualInterval::exact(0),
            },
            other => other.clone(),
        }
    }

    pub fn join(&self, other: &Self) -> Self {
        if self == other {
            return self.clone();
        }
        match (self, other) {
            (Typestate::Freed, Typestate::Freed)
            | (Typestate::Freed, Typestate::Null)
            | (Typestate::Null, Typestate::Freed) => Typestate::Freed,
            (Typestate::Freed, _)
            | (_, Typestate::Freed)
            | (Typestate::MaybeFreed, _)
            | (_, Typestate::MaybeFreed) => Typestate::MaybeFreed,
            (
                Typestate::Null | Typestate::Uninit,
                Typestate::Live {
                    cap_bytes,
                    cap_elems,
                    elem_size,
                    ..
                },
            )
            | (
                Typestate::Live {
                    cap_bytes,
                    cap_elems,
                    elem_size,
                    ..
                },
                Typestate::Null | Typestate::Uninit,
            ) => Typestate::MaybeNull {
                cap_bytes: *cap_bytes,
                cap_elems: *cap_elems,
                elem_size: *elem_size,
                from_malloc: false,
            },
            (
                Typestate::Live {
                    cap_bytes: cb1,
                    cap_elems: ce1,
                    elem_size: es1,
                    is_stack: st1,
                    pointee_var: pv1,
                    offset_elems: o1,
                },
                Typestate::Live {
                    cap_bytes: cb2,
                    cap_elems: ce2,
                    elem_size: es2,
                    is_stack: st2,
                    pointee_var: pv2,
                    offset_elems: o2,
                },
            ) => Typestate::Live {
                cap_bytes: match (cb1, cb2) {
                    (Some(a), Some(b)) => Some(a.join(*b)),
                    _ => None,
                },
                cap_elems: match (ce1, ce2) {
                    (Some(a), Some(b)) => Some(a.join(*b)),
                    _ => None,
                },
                elem_size: if es1 == es2 { *es1 } else { None },
                is_stack: *st1 && *st2,
                pointee_var: if pv1 == pv2 { pv1.clone() } else { None },
                offset_elems: o1.join(*o2),
            },
            (
                Typestate::MaybeNull {
                    cap_bytes,
                    cap_elems,
                    elem_size,
                    from_malloc,
                },
                Typestate::Live { .. },
            )
            | (
                Typestate::Live { .. },
                Typestate::MaybeNull {
                    cap_bytes,
                    cap_elems,
                    elem_size,
                    from_malloc,
                },
            ) => Typestate::MaybeNull {
                cap_bytes: *cap_bytes,
                cap_elems: *cap_elems,
                elem_size: *elem_size,
                from_malloc: *from_malloc,
            },
            _ => Typestate::Unknown,
        }
    }
}

/// 16-bit metacharacter class bitmask for 32-bit Dual String-Alphabet `(C_flat, C_sharp)`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct CharSet(pub u16);

impl CharSet {
    pub const EMPTY: Self = Self(0);
    pub const ALPHA: Self = Self(1 << 0);
    pub const DIGIT: Self = Self(1 << 1);
    pub const SINGLE_QUOTE: Self = Self(1 << 2);
    pub const DOUBLE_QUOTE: Self = Self(1 << 3);
    pub const BACKTICK: Self = Self(1 << 4);
    pub const LT: Self = Self(1 << 5);
    pub const GT: Self = Self(1 << 6);
    pub const AMP_DOLLAR: Self = Self(1 << 7);
    pub const SEMI: Self = Self(1 << 8);
    pub const PIPE: Self = Self(1 << 9);
    pub const NEWLINE: Self = Self(1 << 10);
    pub const SPACE: Self = Self(1 << 11);
    pub const PAREN: Self = Self(1 << 12);
    pub const STAR: Self = Self(1 << 13);
    pub const SLASH: Self = Self(1 << 14);
    pub const PUNCT_SAFE: Self = Self(1 << 15);

    pub const ALL: Self = Self(u16::MAX);
    pub const NUMERIC: Self = Self(Self::DIGIT.0 | Self::PUNCT_SAFE.0);
    pub const ALNUM: Self = Self(Self::ALPHA.0 | Self::DIGIT.0);

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    pub const fn intersect(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    #[inline]
    pub const fn difference(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    #[inline]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    #[inline]
    pub const fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }

    pub fn from_char(c: char) -> Self {
        match c {
            'a'..='z' | 'A'..='Z' => Self::ALPHA,
            '0'..='9' => Self::DIGIT,
            '\'' => Self::SINGLE_QUOTE,
            '"' => Self::DOUBLE_QUOTE,
            '`' => Self::BACKTICK,
            '<' => Self::LT,
            '>' => Self::GT,
            '&' | '$' => Self::AMP_DOLLAR,
            ';' => Self::SEMI,
            '|' => Self::PIPE,
            '\n' | '\r' => Self::NEWLINE,
            ' ' | '\t' => Self::SPACE,
            '(' | ')' => Self::PAREN,
            '*' => Self::STAR,
            '/' | '\\' => Self::SLASH,
            _ => Self::PUNCT_SAFE,
        }
    }

    pub fn from_literal(s: &str) -> Self {
        let mut cs = Self::EMPTY;
        for c in s.chars() {
            cs = cs.union(Self::from_char(c));
        }
        cs
    }

    /// M1: Pure regex literal character-set upper bound for anchored regexes `/^...$/` or `^...$`.
    pub fn from_anchored_regex_literal(raw: &str) -> Option<Self> {
        let mut pat = raw.trim();
        if pat.len() >= 4 {
            let first = pat.as_bytes()[0];
            if matches!(first, b'/' | b'#' | b'~')
                && let Some(last_pos) = pat[1..].rfind(first as char)
            {
                let flags = &pat[1 + last_pos + 1..];
                if flags
                    .chars()
                    .all(|c| matches!(c, 'i' | 'm' | 's' | 'u' | 'x' | 'g'))
                {
                    pat = &pat[1..1 + last_pos];
                }
            }
        }
        let after_prefix = pat.strip_prefix('^').or_else(|| pat.strip_prefix("\\A"))?;
        let body = after_prefix
            .strip_suffix('$')
            .or_else(|| after_prefix.strip_suffix("\\z"))?;

        let mut allowed = Self::EMPTY;
        let bytes = body.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            match bytes[i] {
                b'.' => return Some(Self::ALL),
                b'\\' => {
                    i += 1;
                    if i >= bytes.len() {
                        return Some(Self::ALL);
                    }
                    match bytes[i] {
                        b'd' => allowed = allowed.union(Self::DIGIT),
                        b'w' => allowed = allowed.union(Self::ALNUM).union(Self::PUNCT_SAFE),
                        b's' => allowed = allowed.union(Self::SPACE).union(Self::NEWLINE),
                        b'D' | b'W' | b'S' => return Some(Self::ALL),
                        b'n' | b'r' => allowed = allowed.union(Self::NEWLINE),
                        b't' => allowed = allowed.union(Self::SPACE),
                        c => allowed = allowed.union(Self::from_char(c as char)),
                    }
                    i += 1;
                }
                b'[' => {
                    i += 1;
                    let mut negated = false;
                    if i < bytes.len() && bytes[i] == b'^' {
                        negated = true;
                        i += 1;
                    }
                    let mut cls = Self::EMPTY;
                    while i < bytes.len() && bytes[i] != b']' {
                        if bytes[i] == b'\\' && i + 1 < bytes.len() {
                            i += 1;
                            match bytes[i] {
                                b'd' => cls = cls.union(Self::DIGIT),
                                b'w' => cls = cls.union(Self::ALNUM).union(Self::PUNCT_SAFE),
                                b's' => cls = cls.union(Self::SPACE),
                                c => cls = cls.union(Self::from_char(c as char)),
                            }
                            i += 1;
                        } else if i + 2 < bytes.len()
                            && bytes[i + 1] == b'-'
                            && bytes[i + 2] != b']'
                        {
                            let start = bytes[i];
                            let end = bytes[i + 2];
                            if start <= end {
                                for c in start..=end {
                                    cls = cls.union(Self::from_char(c as char));
                                }
                            } else {
                                cls = Self::ALL;
                            }
                            i += 3;
                        } else {
                            cls = cls.union(Self::from_char(bytes[i] as char));
                            i += 1;
                        }
                    }
                    if i < bytes.len() && bytes[i] == b']' {
                        i += 1;
                    } else {
                        return Some(Self::ALL);
                    }
                    if negated {
                        allowed = allowed.union(Self::ALL.difference(cls));
                    } else {
                        allowed = allowed.union(cls);
                    }
                }
                b'*' | b'+' | b'?' | b'(' | b')' | b'|' | b'^' | b'$' => i += 1,
                b'{' => {
                    while i < bytes.len() && bytes[i] != b'}' {
                        i += 1;
                    }
                    if i < bytes.len() {
                        i += 1;
                    }
                }
                c => {
                    allowed = allowed.union(Self::from_char(c as char));
                    i += 1;
                }
            }
        }
        Some(allowed)
    }
}

/// 32-bit Dual String-Alphabet `(C_flat, C_sharp) in u16 x u16`:
/// - `must` (`C_flat`): metacharacter classes guaranteed present on all paths.
/// - `may` (`C_sharp`): metacharacter classes permitted on any path.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct DualAlphabet {
    pub must: CharSet,
    pub may: CharSet,
}

impl DualAlphabet {
    pub const TOP: Self = Self {
        must: CharSet::EMPTY,
        may: CharSet::ALL,
    };

    #[inline]
    pub fn from_literal(s: &str) -> Self {
        let cs = CharSet::from_literal(s);
        Self { must: cs, may: cs }
    }

    #[inline]
    pub const fn from_may(may: CharSet) -> Self {
        Self {
            must: CharSet::EMPTY,
            may,
        }
    }

    #[inline]
    pub const fn narrow(self, mask: CharSet) -> Self {
        Self {
            must: self.must.intersect(mask),
            may: self.may.intersect(mask),
        }
    }

    #[inline]
    pub const fn join(self, other: Self) -> Self {
        Self {
            must: self.must.intersect(other.must),
            may: self.may.union(other.may),
        }
    }

    #[inline]
    pub const fn concat(self, other: Self) -> Self {
        Self {
            must: self.must.union(other.must),
            may: self.may.union(other.may),
        }
    }
}

/// 64-bit `(M_flat, G_flat, M_sharp, G_sharp)` Dual-Alphabet Endomorphism for WPDS summaries.
///
/// Closed under composition: `apply((M, G), (c_flat, c_sharp)) = ((c_flat & M_f) | G_f, (c_sharp & M_s) | G_s)`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct AlphabetEndomorphism {
    pub mask_must: CharSet,
    pub gen_must: CharSet,
    pub mask_may: CharSet,
    pub gen_may: CharSet,
}

impl AlphabetEndomorphism {
    pub const IDENTITY: Self = Self {
        mask_must: CharSet::ALL,
        gen_must: CharSet::EMPTY,
        mask_may: CharSet::ALL,
        gen_may: CharSet::EMPTY,
    };

    #[inline]
    pub const fn filter_upper(allowed: CharSet) -> Self {
        Self {
            mask_must: allowed,
            gen_must: CharSet::EMPTY,
            mask_may: allowed,
            gen_may: CharSet::EMPTY,
        }
    }

    #[inline]
    pub const fn apply(self, a: DualAlphabet) -> DualAlphabet {
        DualAlphabet {
            must: a.must.intersect(self.mask_must).union(self.gen_must),
            may: a.may.intersect(self.mask_may).union(self.gen_may),
        }
    }

    #[inline]
    pub const fn compose(self, first: Self) -> Self {
        Self {
            mask_must: first.mask_must.intersect(self.mask_must),
            gen_must: first
                .gen_must
                .intersect(self.mask_must)
                .union(self.gen_must),
            mask_may: first.mask_may.intersect(self.mask_may),
            gen_may: first.gen_may.intersect(self.mask_may).union(self.gen_may),
        }
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Provenance {
    Const,
    NativeExternal,
    EntryParam,
    /// Returned by an external call that took ZERO dynamic non-constant string arguments
    /// (cannot be a string sanitizer; allowed strictly in SQL single-quoted / LDAP / XPath oracles).
    FreshExt,
    OpaqueExternal,
    LocalDerived,
}

impl Provenance {
    pub fn is_external(self) -> bool {
        matches!(
            self,
            Self::NativeExternal | Self::EntryParam | Self::FreshExt | Self::OpaqueExternal
        )
    }

    pub fn is_direct_raw_prov(self) -> bool {
        matches!(
            self,
            Self::NativeExternal | Self::EntryParam | Self::OpaqueExternal
        )
    }

    pub fn is_sql_ldap_xpath_prov(self) -> bool {
        matches!(
            self,
            Self::NativeExternal | Self::EntryParam | Self::FreshExt | Self::OpaqueExternal
        )
    }

    pub fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::NativeExternal, _) | (_, Self::NativeExternal) => Self::NativeExternal,
            (Self::EntryParam, _) | (_, Self::EntryParam) => Self::EntryParam,
            (Self::FreshExt, _) | (_, Self::FreshExt) => Self::FreshExt,
            (Self::OpaqueExternal, _) | (_, Self::OpaqueExternal) => Self::OpaqueExternal,
            (Self::LocalDerived, _) | (_, Self::LocalDerived) => Self::LocalDerived,
            (Self::Const, Self::Const) => Self::Const,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TemplateSeg {
    Lit(String),
    Hole {
        alphabet: DualAlphabet,
        provenance: Provenance,
        excluded: BTreeSet<String>,
        from_format_spec: bool,
        passed_opaque_call: bool,
        param_idx: Option<usize>,
    },
}

impl TemplateSeg {
    /// Strict `DirectRaw` provenance check: external provenance (excluding `FreshExt`) that has NOT passed an opaque call/validator.
    pub fn is_direct_raw(&self) -> bool {
        match self {
            Self::Lit(_) => false,
            Self::Hole {
                provenance,
                passed_opaque_call,
                ..
            } => provenance.is_direct_raw_prov() && !passed_opaque_call,
        }
    }

    /// Strict SQL single-quoted / LDAP / XPath provenance check: allows `DirectRaw` OR arity-certified `FreshExt`.
    pub fn is_sql_ldap_xpath_raw(&self) -> bool {
        match self {
            Self::Lit(_) => false,
            Self::Hole {
                provenance,
                passed_opaque_call,
                ..
            } => provenance.is_sql_ldap_xpath_prov() && !passed_opaque_call,
        }
    }
}

pub const MAX_TEMPLATE_SET: usize = 4;

fn normalize_template_segs(segs: Vec<TemplateSeg>) -> Vec<TemplateSeg> {
    let mut merged: Vec<TemplateSeg> = Vec::with_capacity(segs.len());
    for seg in segs {
        match seg {
            TemplateSeg::Lit(s) => {
                if s.is_empty() {
                    continue;
                }
                if let Some(TemplateSeg::Lit(prev)) = merged.last_mut() {
                    prev.push_str(&s);
                } else {
                    merged.push(TemplateSeg::Lit(s));
                }
            }
            hole => merged.push(hole),
        }
    }
    merged
}

fn push_segs(out: &mut Vec<Vec<TemplateSeg>>, segs: Vec<TemplateSeg>) -> bool {
    let norm = normalize_template_segs(segs);
    if out.iter().any(|existing| existing == &norm) {
        return true;
    }
    if out.len() >= MAX_TEMPLATE_SET {
        return false;
    }
    out.push(norm);
    true
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StringTemplate {
    Const(String),
    ConstSet(BTreeSet<String>),
    Template(Vec<TemplateSeg>),
    TemplateSet(Vec<Vec<TemplateSeg>>),
    Unknown {
        alphabet: DualAlphabet,
        provenance: Provenance,
        excluded: BTreeSet<String>,
        passed_opaque_call: bool,
        param_idx: Option<usize>,
    },
}

impl Default for StringTemplate {
    fn default() -> Self {
        Self::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::LocalDerived,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        }
    }
}

impl StringTemplate {
    pub fn iter_templates(&self) -> Vec<&[TemplateSeg]> {
        match self {
            Self::Template(segs) => vec![segs.as_slice()],
            Self::TemplateSet(variants) => variants.iter().map(Vec::as_slice).collect(),
            Self::Const(_) | Self::ConstSet(_) | Self::Unknown { .. } => Vec::new(),
        }
    }

    fn from_variants(mut variants: Vec<Vec<TemplateSeg>>) -> Self {
        if variants.is_empty() {
            return Self::Const(String::new());
        }
        if variants.len() == 1 {
            let mut single = variants.pop().unwrap_or_default();
            if single.is_empty() {
                return Self::Const(String::new());
            }
            if single.len() == 1
                && let TemplateSeg::Lit(s) = &single[0]
            {
                return Self::Const(s.clone());
            }
            return Self::Template(std::mem::take(&mut single));
        }
        Self::TemplateSet(variants)
    }

    fn segs_alphabet(segs: &[TemplateSeg]) -> DualAlphabet {
        let mut acc = DualAlphabet {
            must: CharSet::EMPTY,
            may: CharSet::EMPTY,
        };
        for seg in segs {
            match seg {
                TemplateSeg::Lit(s) => acc = acc.concat(DualAlphabet::from_literal(s)),
                TemplateSeg::Hole { alphabet, .. } => acc = acc.concat(*alphabet),
            }
        }
        acc
    }

    fn segs_provenance(segs: &[TemplateSeg]) -> Provenance {
        let mut p = Provenance::Const;
        for seg in segs {
            if let TemplateSeg::Hole { provenance, .. } = seg {
                p = p.join(*provenance);
            }
        }
        p
    }

    fn segs_has_hole(segs: &[TemplateSeg]) -> bool {
        segs.iter().any(|s| matches!(s, TemplateSeg::Hole { .. }))
    }

    fn segs_passed_opaque(segs: &[TemplateSeg]) -> bool {
        segs.iter().any(|s| {
            matches!(
                s,
                TemplateSeg::Hole {
                    passed_opaque_call: true,
                    ..
                }
            )
        })
    }

    fn is_const_only(&self) -> bool {
        match self {
            Self::Const(_) | Self::ConstSet(_) => true,
            Self::Template(segs) => !Self::segs_has_hole(segs),
            Self::TemplateSet(variants) => !variants.iter().any(|v| Self::segs_has_hole(v)),
            Self::Unknown { .. } => false,
        }
    }

    fn common_excluded_across_variants(variants: &[Vec<TemplateSeg>]) -> BTreeSet<String> {
        let mut acc: Option<BTreeSet<String>> = None;
        for v in variants {
            for s in v {
                if let TemplateSeg::Hole { excluded, .. } = s {
                    acc = Some(match acc {
                        None => excluded.clone(),
                        Some(prev) => prev.intersection(excluded).cloned().collect(),
                    });
                }
            }
        }
        acc.unwrap_or_default()
    }

    pub fn as_const(&self) -> Option<&str> {
        match self {
            Self::Const(s) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn any_const_matches(&self, pred: impl Fn(&str) -> bool) -> bool {
        match self {
            Self::Const(s) => pred(s),
            Self::ConstSet(set) => set.iter().any(|s| pred(s)),
            Self::TemplateSet(variants) => variants.iter().any(|v| match v.as_slice() {
                [] => pred(""),
                [TemplateSeg::Lit(s)] => pred(s),
                _ => false,
            }),
            _ => false,
        }
    }

    pub fn alphabet(&self) -> DualAlphabet {
        match self {
            Self::Const(s) => DualAlphabet::from_literal(s),
            Self::ConstSet(set) => {
                let mut iter = set.iter();
                let Some(first) = iter.next() else {
                    return DualAlphabet::from_may(CharSet::EMPTY);
                };
                let mut acc = DualAlphabet::from_literal(first);
                for s in iter {
                    acc = acc.join(DualAlphabet::from_literal(s));
                }
                acc
            }
            Self::Unknown { alphabet, .. } => *alphabet,
            Self::Template(segs) => Self::segs_alphabet(segs),
            Self::TemplateSet(variants) => {
                let mut iter = variants.iter();
                let Some(first) = iter.next() else {
                    return DualAlphabet::from_may(CharSet::EMPTY);
                };
                let mut acc = Self::segs_alphabet(first);
                for v in iter {
                    acc = acc.join(Self::segs_alphabet(v));
                }
                acc
            }
        }
    }

    pub fn charset(&self) -> CharSet {
        self.alphabet().may
    }

    pub fn provenance(&self) -> Provenance {
        match self {
            Self::Const(_) | Self::ConstSet(_) => Provenance::Const,
            Self::Unknown { provenance, .. } => *provenance,
            Self::Template(segs) => Self::segs_provenance(segs),
            Self::TemplateSet(variants) => {
                let mut p = Provenance::Const;
                for v in variants {
                    p = p.join(Self::segs_provenance(v));
                }
                p
            }
        }
    }

    pub fn passed_opaque_call(&self) -> bool {
        match self {
            Self::Const(_) | Self::ConstSet(_) => false,
            Self::Unknown {
                passed_opaque_call, ..
            } => *passed_opaque_call,
            Self::Template(segs) => Self::segs_passed_opaque(segs),
            Self::TemplateSet(variants) => {
                let mut saw_hole_variant = false;
                for v in variants {
                    if Self::segs_has_hole(v) {
                        saw_hole_variant = true;
                        if !Self::segs_passed_opaque(v) {
                            return false;
                        }
                    }
                }
                saw_hole_variant
            }
        }
    }

    pub fn is_direct_raw(&self) -> bool {
        self.as_const().is_none()
            && self.provenance().is_direct_raw_prov()
            && !self.passed_opaque_call()
    }

    pub fn is_sql_ldap_xpath_raw(&self) -> bool {
        self.as_const().is_none()
            && self.provenance().is_sql_ldap_xpath_prov()
            && !self.passed_opaque_call()
    }

    pub fn mark_passed_opaque_call(&self) -> Self {
        let map_segs = |segs: &[TemplateSeg]| -> Vec<TemplateSeg> {
            segs.iter()
                .map(|seg| match seg {
                    TemplateSeg::Lit(s) => TemplateSeg::Lit(s.clone()),
                    TemplateSeg::Hole {
                        alphabet,
                        provenance,
                        excluded,
                        from_format_spec,
                        param_idx,
                        ..
                    } => TemplateSeg::Hole {
                        alphabet: *alphabet,
                        provenance: *provenance,
                        excluded: excluded.clone(),
                        from_format_spec: *from_format_spec,
                        passed_opaque_call: true,
                        param_idx: *param_idx,
                    },
                })
                .collect()
        };
        match self {
            Self::Const(s) => Self::Const(s.clone()),
            Self::ConstSet(set) => Self::ConstSet(set.clone()),
            Self::Unknown {
                alphabet,
                provenance,
                excluded,
                param_idx,
                ..
            } => Self::Unknown {
                alphabet: *alphabet,
                provenance: *provenance,
                excluded: excluded.clone(),
                passed_opaque_call: true,
                param_idx: *param_idx,
            },
            Self::Template(segs) => Self::Template(map_segs(segs)),
            Self::TemplateSet(variants) => {
                Self::TemplateSet(variants.iter().map(|v| map_segs(v)).collect())
            }
        }
    }

    pub fn apply_endomorphism(&self, endo: AlphabetEndomorphism) -> Self {
        let map_segs = |segs: &[TemplateSeg]| -> Vec<TemplateSeg> {
            segs.iter()
                .map(|seg| match seg {
                    TemplateSeg::Lit(s) => TemplateSeg::Lit(s.clone()),
                    TemplateSeg::Hole {
                        alphabet,
                        provenance,
                        excluded,
                        from_format_spec,
                        passed_opaque_call,
                        param_idx,
                    } => TemplateSeg::Hole {
                        alphabet: endo.apply(*alphabet),
                        provenance: *provenance,
                        excluded: excluded.clone(),
                        from_format_spec: *from_format_spec,
                        passed_opaque_call: *passed_opaque_call,
                        param_idx: *param_idx,
                    },
                })
                .collect()
        };
        match self {
            Self::Const(s) => Self::Const(s.clone()),
            Self::ConstSet(set) => Self::ConstSet(set.clone()),
            Self::Unknown {
                alphabet,
                provenance,
                excluded,
                passed_opaque_call,
                param_idx,
            } => Self::Unknown {
                alphabet: endo.apply(*alphabet),
                provenance: *provenance,
                excluded: excluded.clone(),
                passed_opaque_call: *passed_opaque_call,
                param_idx: *param_idx,
            },
            Self::Template(segs) => Self::Template(map_segs(segs)),
            Self::TemplateSet(variants) => {
                Self::TemplateSet(variants.iter().map(|v| map_segs(v)).collect())
            }
        }
    }

    pub fn narrow_charset(&self, mask: CharSet) -> Self {
        self.apply_endomorphism(AlphabetEndomorphism::filter_upper(mask))
    }

    pub fn exclude_substring(&self, sub: &str) -> Self {
        let single_mask = if sub.chars().count() == 1 {
            let c = sub.chars().next().unwrap_or(' ');
            CharSet::ALL.difference(CharSet::from_char(c))
        } else {
            CharSet::ALL
        };
        let map_segs = |segs: &[TemplateSeg]| -> Vec<TemplateSeg> {
            segs.iter()
                .map(|seg| match seg {
                    TemplateSeg::Lit(s) => TemplateSeg::Lit(s.clone()),
                    TemplateSeg::Hole {
                        alphabet,
                        provenance,
                        excluded,
                        from_format_spec,
                        passed_opaque_call,
                        param_idx,
                    } => {
                        let mut ex = excluded.clone();
                        ex.insert(sub.to_string());
                        TemplateSeg::Hole {
                            alphabet: alphabet.narrow(single_mask),
                            provenance: *provenance,
                            excluded: ex,
                            from_format_spec: *from_format_spec,
                            passed_opaque_call: *passed_opaque_call,
                            param_idx: *param_idx,
                        }
                    }
                })
                .collect()
        };
        match self {
            Self::Const(s) => Self::Const(s.clone()),
            Self::ConstSet(set) => Self::ConstSet(set.clone()),
            Self::Unknown {
                alphabet,
                provenance,
                excluded,
                passed_opaque_call,
                param_idx,
            } => {
                let mut ex = excluded.clone();
                ex.insert(sub.to_string());
                Self::Unknown {
                    alphabet: alphabet.narrow(single_mask),
                    provenance: *provenance,
                    excluded: ex,
                    passed_opaque_call: *passed_opaque_call,
                    param_idx: *param_idx,
                }
            }
            Self::Template(segs) => Self::Template(map_segs(segs)),
            Self::TemplateSet(variants) => {
                Self::TemplateSet(variants.iter().map(|v| map_segs(v)).collect())
            }
        }
    }

    /// Substitutes formal parameter holes in a summarized return template with concrete call-site arguments.
    pub fn substitute_params(&self, arg_vals: &[AbstractVal]) -> Self {
        match self {
            Self::Const(s) => Self::Const(s.clone()),
            Self::ConstSet(set) => Self::ConstSet(set.clone()),
            Self::Unknown {
                param_idx: Some(idx),
                alphabet,
                passed_opaque_call,
                ..
            } => {
                if let Some(arg) = arg_vals.get(*idx) {
                    let mut s = arg.str_val.narrow_charset(alphabet.may);
                    if *passed_opaque_call {
                        s = s.mark_passed_opaque_call();
                    }
                    s
                } else {
                    self.clone()
                }
            }
            Self::Unknown { .. } => self.clone(),
            Self::Template(segs) => {
                let mut acc = Self::Const(String::new());
                for seg in segs {
                    match seg {
                        TemplateSeg::Lit(s) => acc = acc.concat(&Self::Const(s.clone())),
                        TemplateSeg::Hole {
                            param_idx: Some(idx),
                            alphabet,
                            passed_opaque_call,
                            ..
                        } => {
                            if let Some(arg) = arg_vals.get(*idx) {
                                let mut sub = arg.str_val.narrow_charset(alphabet.may);
                                if *passed_opaque_call {
                                    sub = sub.mark_passed_opaque_call();
                                }
                                acc = acc.concat(&sub);
                            } else {
                                acc = acc.concat(&Self::Template(vec![seg.clone()]));
                            }
                        }
                        TemplateSeg::Hole { .. } => {
                            acc = acc.concat(&Self::Template(vec![seg.clone()]));
                        }
                    }
                }
                acc
            }
            Self::TemplateSet(variants) => {
                let mut iter = variants.iter();
                let Some(first) = iter.next() else {
                    return Self::Const(String::new());
                };
                let mut acc = Self::Template(first.clone()).substitute_params(arg_vals);
                for v in iter {
                    acc = acc.join(&Self::Template(v.clone()).substitute_params(arg_vals));
                }
                acc
            }
        }
    }

    fn expand_for_concat(&self) -> Vec<Self> {
        match self {
            Self::TemplateSet(variants) => variants
                .iter()
                .map(|v| Self::from_variants(vec![v.clone()]))
                .collect(),
            Self::ConstSet(set) if set.len() <= MAX_TEMPLATE_SET => {
                set.iter().map(|s| Self::Const(s.clone())).collect()
            }
            _ => vec![self.clone()],
        }
    }

    fn widen_set_to_unknown(&self) -> Self {
        match self {
            Self::TemplateSet(variants) => Self::Unknown {
                alphabet: self.alphabet(),
                provenance: self.provenance(),
                excluded: Self::common_excluded_across_variants(variants),
                passed_opaque_call: self.passed_opaque_call(),
                param_idx: None,
            },
            Self::ConstSet(_) => Self::Unknown {
                alphabet: self.alphabet(),
                provenance: Provenance::Const,
                excluded: BTreeSet::new(),
                passed_opaque_call: false,
                param_idx: None,
            },
            _ => self.clone(),
        }
    }

    fn concat_overflow_fallback(&self, other: &Self) -> Self {
        let self_const = self.is_const_only();
        let other_const = other.is_const_only();
        let passed_opaque_call = match (self_const, other_const) {
            (false, true) => self.passed_opaque_call(),
            (true, false) => other.passed_opaque_call(),
            (false, false) => self.passed_opaque_call() && other.passed_opaque_call(),
            (true, true) => false,
        };
        Self::Unknown {
            alphabet: self.alphabet().concat(other.alphabet()),
            provenance: self.provenance().join(other.provenance()),
            excluded: BTreeSet::new(),
            passed_opaque_call,
            param_idx: None,
        }
    }

    fn concat_single(&self, other: &Self) -> Self {
        /// Soundness & DoS cap: prevents exponential string-doubling bombs (`b = a + a; ...`)
        /// from exhausting gigabytes of RAM by widening oversized constants/templates soundly
        /// to `Self::Unknown` while preserving exact `DualAlphabet` and `Provenance`.
        const MAX_CONST_STR_BYTES: usize = 16_384;
        const MAX_TEMPLATE_SEGS: usize = 64;

        if let (Self::Const(a), Self::Const(b)) = (self, other) {
            if a.len().saturating_add(b.len()) > MAX_CONST_STR_BYTES {
                return Self::Unknown {
                    alphabet: DualAlphabet::from_literal(a).concat(DualAlphabet::from_literal(b)),
                    provenance: Provenance::Const,
                    excluded: BTreeSet::new(),
                    passed_opaque_call: false,
                    param_idx: None,
                };
            }
            return Self::Const(format!("{a}{b}"));
        }
        let mut segs = Vec::new();
        self.push_segs(&mut segs);
        other.push_segs(&mut segs);
        let mut merged: Vec<TemplateSeg> = Vec::with_capacity(segs.len());
        let mut total_lit_bytes = 0usize;
        for seg in segs {
            if let (Some(TemplateSeg::Lit(prev)), TemplateSeg::Lit(next)) =
                (merged.last_mut(), &seg)
            {
                if prev.len().saturating_add(next.len()) <= MAX_CONST_STR_BYTES {
                    prev.push_str(next);
                    total_lit_bytes = total_lit_bytes.saturating_add(next.len());
                } else {
                    total_lit_bytes = MAX_CONST_STR_BYTES.saturating_add(1);
                }
            } else {
                if let TemplateSeg::Lit(ref s) = seg {
                    total_lit_bytes = total_lit_bytes.saturating_add(s.len());
                }
                merged.push(seg);
            }
        }
        if merged.len() > MAX_TEMPLATE_SEGS || total_lit_bytes > MAX_CONST_STR_BYTES {
            return self.concat_overflow_fallback(other);
        }
        if merged.is_empty() {
            return Self::Const(String::new());
        }
        if merged.len() == 1
            && let TemplateSeg::Lit(s) = &merged[0]
        {
            return Self::Const(s.clone());
        }
        Self::Template(merged)
    }

    pub fn concat(&self, other: &Self) -> Self {
        if matches!(
            (self, other),
            (
                Self::Const(_) | Self::Template(_) | Self::Unknown { .. },
                Self::Const(_) | Self::Template(_) | Self::Unknown { .. }
            )
        ) {
            return self.concat_single(other);
        }
        if let (Self::ConstSet(a), Self::Const(b)) = (self, other)
            && a.len() <= MAX_TEMPLATE_SET
        {
            return Self::ConstSet(a.iter().map(|s| format!("{s}{b}")).collect());
        }
        if let (Self::Const(a), Self::ConstSet(b)) = (self, other)
            && b.len() <= MAX_TEMPLATE_SET
        {
            return Self::ConstSet(b.iter().map(|s| format!("{a}{s}")).collect());
        }
        let lhs = self.expand_for_concat();
        let rhs = other.expand_for_concat();
        if lhs.len().saturating_mul(rhs.len()) <= MAX_TEMPLATE_SET {
            let mut out_variants: Vec<Vec<TemplateSeg>> = Vec::new();
            for l in &lhs {
                for r in &rhs {
                    match l.concat_single(r) {
                        Self::Const(s) => {
                            let segs = if s.is_empty() {
                                Vec::new()
                            } else {
                                vec![TemplateSeg::Lit(s)]
                            };
                            if !push_segs(&mut out_variants, segs) {
                                return self.concat_overflow_fallback(other);
                            }
                        }
                        Self::Template(segs) => {
                            if !push_segs(&mut out_variants, segs) {
                                return self.concat_overflow_fallback(other);
                            }
                        }
                        Self::Unknown { .. } | Self::ConstSet(_) | Self::TemplateSet(_) => {
                            return self.concat_overflow_fallback(other);
                        }
                    }
                }
            }
            return Self::from_variants(out_variants);
        }
        if lhs.len() > 1 && rhs.len() == 1 {
            return self.widen_set_to_unknown().concat_single(&rhs[0]);
        }
        if lhs.len() == 1 && rhs.len() > 1 {
            return lhs[0].concat_single(&other.widen_set_to_unknown());
        }
        self.concat_overflow_fallback(other)
    }

    pub fn push_segs(&self, out: &mut Vec<TemplateSeg>) {
        match self {
            Self::Const(s) => {
                if !s.is_empty() {
                    out.push(TemplateSeg::Lit(s.clone()));
                }
            }
            Self::ConstSet(set) => {
                if let Some(first) = set.iter().next()
                    && !first.is_empty()
                {
                    out.push(TemplateSeg::Lit(first.clone()));
                }
            }
            Self::Template(segs) => out.extend(segs.iter().cloned()),
            Self::TemplateSet(variants) => {
                if variants.len() == 1 {
                    out.extend(variants[0].iter().cloned());
                } else {
                    out.push(TemplateSeg::Hole {
                        alphabet: self.alphabet(),
                        provenance: self.provenance(),
                        excluded: Self::common_excluded_across_variants(variants),
                        from_format_spec: false,
                        passed_opaque_call: self.passed_opaque_call(),
                        param_idx: None,
                    });
                }
            }
            Self::Unknown {
                alphabet,
                provenance,
                excluded,
                passed_opaque_call,
                param_idx,
            } => out.push(TemplateSeg::Hole {
                alphabet: *alphabet,
                provenance: *provenance,
                excluded: excluded.clone(),
                from_format_spec: false,
                passed_opaque_call: *passed_opaque_call,
                param_idx: *param_idx,
            }),
        }
    }

    pub fn join(&self, other: &Self) -> Self {
        if self == other {
            return self.clone();
        }
        match (self, other) {
            (Self::Const(a), Self::Const(b)) if a == b => Self::Const(a.clone()),
            (Self::Const(a), Self::Const(b)) => {
                let mut set = BTreeSet::new();
                set.insert(a.clone());
                set.insert(b.clone());
                Self::ConstSet(set)
            }
            (Self::ConstSet(s), Self::Const(b)) | (Self::Const(b), Self::ConstSet(s))
                if s.len() < 8 =>
            {
                let mut set = s.clone();
                set.insert(b.clone());
                Self::ConstSet(set)
            }
            (Self::ConstSet(a), Self::ConstSet(b)) if a.union(b).count() <= 8 => {
                Self::ConstSet(a.union(b).cloned().collect())
            }
            (Self::Const(a), t @ Self::Template(segs))
            | (t @ Self::Template(segs), Self::Const(a))
                if a.is_empty()
                    || matches!(
                        segs.first(),
                        Some(TemplateSeg::Lit(prefix))
                            if prefix == a || (!prefix.is_empty() && a.starts_with(prefix))
                    ) =>
            {
                t.clone()
            }
            (Self::Const(a), t @ Self::TemplateSet(variants))
            | (t @ Self::TemplateSet(variants), Self::Const(a))
                if a.is_empty()
                    || variants.iter().all(|segs| {
                        matches!(
                            segs.first(),
                            Some(TemplateSeg::Lit(prefix))
                                if prefix == a || (!prefix.is_empty() && a.starts_with(prefix))
                        )
                    }) =>
            {
                t.clone()
            }
            (Self::Template(a), Self::Template(b)) => {
                let mut variants = Vec::new();
                push_segs(&mut variants, a.clone());
                push_segs(&mut variants, b.clone());
                Self::from_variants(variants)
            }
            (Self::TemplateSet(ts), Self::Template(b))
            | (Self::Template(b), Self::TemplateSet(ts)) => {
                let mut variants = Vec::new();
                for v in ts {
                    if !push_segs(&mut variants, v.clone()) {
                        return self.join_unknown_fallback(other);
                    }
                }
                if !push_segs(&mut variants, b.clone()) {
                    return self.join_unknown_fallback(other);
                }
                Self::from_variants(variants)
            }
            (Self::TemplateSet(a), Self::TemplateSet(b)) => {
                let mut variants = Vec::new();
                for v in a {
                    if !push_segs(&mut variants, v.clone()) {
                        return self.join_unknown_fallback(other);
                    }
                }
                for v in b {
                    if !push_segs(&mut variants, v.clone()) {
                        return self.join_unknown_fallback(other);
                    }
                }
                Self::from_variants(variants)
            }
            _ => self.join_unknown_fallback(other),
        }
    }

    fn join_unknown_fallback(&self, other: &Self) -> Self {
        let self_const = self.is_const_only();
        let other_const = other.is_const_only();
        // Joining a sanitized (`passed_opaque_call = true`) branch with a `Const` branch
        // (e.g. `if (validate($san)) $t = $san; else $t = "";`) MUST preserve `passed_opaque_call = true`!
        let passed_opaque_call = match (self_const, other_const) {
            (false, true) => self.passed_opaque_call(),
            (true, false) => other.passed_opaque_call(),
            (false, false) => self.passed_opaque_call() && other.passed_opaque_call(),
            (true, true) => false,
        };
        Self::Unknown {
            alphabet: self.alphabet().join(other.alphabet()),
            provenance: self.provenance().join(other.provenance()),
            excluded: BTreeSet::new(),
            passed_opaque_call,
            param_idx: None,
        }
    }
}

/// Abstract value attached to each variable or expression.
#[derive(Clone, Debug, PartialEq)]
pub struct AbstractVal {
    pub num: DualInterval,
    /// Under-approximate adversary-achievable core `I_under` (populated by W1/W2/Range-Span witnesses,
    /// monotonically unioned at branch joins and intersected at dominating guards!).
    pub feasible_core: Option<Interval>,
    /// True when produced by an epistemic parsing witness (`W1`, `W2a-strict`, `W2b-fmt`, or range-span).
    pub parse_witness: bool,
    pub typestate: Typestate,
    pub str_val: StringTemplate,
    pub hir_type: Option<HirType>,
    pub is_unsigned: bool,
    pub is_64bit: bool,
    pub signed_bits: Option<u8>,
    pub is_pointer: bool,
    pub is_exact_zero_float: bool,
    pub maybe_zero_fallthrough: bool,
    pub neg_witness: bool,
    pub from_mul_pair: Option<(String, String)>,
    pub checked_lower_nonneg: bool,
    pub checked_lower_gt_zero: bool,
    pub checked_upper: bool,
    pub checked_upper_lt_zero: bool,
    pub checked_nonnull: bool,
    pub checked_zero_inclusive_half_guard: bool,
    pub checked_nonzero: bool,
    /// Guarded by an opaque predicate (suppresses explicit nullable deref FP).
    pub opaque_guarded: bool,
    /// Go `(T, error)` channel: if `true`, `v` came from a fallible `(v, err)` call and was not reassigned.
    pub go_err_maybe_nil_ptr: bool,
    /// Allocation provenance for CWE-761, CWE-590, CWE-762, CWE-401, and distinct-base `p - q` UB.
    pub alloc_id: Option<u32>,
    pub alloc_origin: AllocOrigin,
    pub is_heap_alloc: bool,
    pub heap_escaped: bool,
    /// Pure-language keyed container entries.
    pub map_entries: BTreeMap<String, Box<AbstractVal>>,
    /// Pure-language list elements (`[]` literal tracking).
    pub list_elems: Vec<AbstractVal>,
    /// Structural container write-method name inferred on local objects.
    pub container_write_method: Option<String>,
    /// Wadler parametricity tracking for fresh non-escaping generic containers `new C<...>()`.
    pub wadler_fresh: bool,
    /// True when constructed via a 0-arg `new T()` expression (e.g. `Random r = new Random();`).
    pub is_zero_arg_new: bool,
    /// True when assigned from a 0-arg external C/C++ call into an unsigned `size_t` (checked strictly at `CWE-789` alloc sinks).
    pub is_c_zero_arg_size: bool,
    /// Anchored `M1` regex character-set mask carried along fluent schema-validator chains (`z.string().regex(/.../).safeParse(x)`).
    pub regex_chain_mask: Option<CharSet>,
    pub wadler_write_count: u8,
    pub wadler_singleton: Option<Box<AbstractVal>>,
    /// C++ reference alias (`T &ref = data;`) pointing to an in-scope variable name.
    pub ref_alias_of: Option<String>,
    /// Class/struct/function-pointer target name when known.
    pub class_name: Option<String>,
    /// Typed parameter identity tag used purely during summary construction.
    pub param_tag: Option<usize>,
    /// Last value written to a C `union` field.
    pub union_last: Option<Box<AbstractVal>>,
    /// Known NUL-terminated string length (`M_C2b/c/d/e`: string literal or 3-arg non-zero fill + NUL).
    pub known_str_len: Option<i128>,
    /// Maximum feasible NUL-terminated string length preserved across `if/else` joins (`CWE-806`).
    pub max_str_len_feasible: Option<i128>,
    /// True if pointer came from a 2-arg `calloc(n, sz)` without dominating NULL check (`M_C8_null2`).
    pub from_calloc_unchecked: bool,
    /// True iff value originates from a local `FreshExt` source (NOT an entry param — R4 `L7` gate).
    pub is_local_fresh_ext: bool,
    /// True iff value came from a 0-arg method call on a struct receiver (e.g. `u.String()`).
    pub from_zero_arg_method: bool,
    /// True if `new T[sz]` had feasible `sz == 0` under `W1`/`W2` (`L3` `CWE-129` `array_size` boundary).
    pub min_cap_zero_witness: bool,
    /// True if at least one feasible branch allocated this pointer from non-heap (`Stack`/`Global`/`CppNonNewCall`).
    pub may_be_non_heap: bool,
    /// Exact IEEE-754 floating-point constant (for `CWE-197` large float/double narrowing casts).
    pub float_const: Option<f64>,
    /// True when an intervening mutating method (e.g. `remove(0)`) invalidated Wadler container tracking.
    pub wadler_invalidated: bool,
    /// True when a C/C++ local scalar/pointer was uninitialized on at least one feasible branch (`CWE-457` `_12`).
    pub may_be_uninit: bool,
    /// True when a C/C++ `char dest[M]` was filled with `M` non-NUL bytes without NUL-termination (`CWE-126/170`).
    pub missing_nul_term: bool,
    /// Pure copy-alias provenance (`const char *arg = data;`) so dominating regex/allowlist
    /// guards on `data` refine unchanged copies `arg` as well.
    pub str_source_var: Option<String>,
    /// ISO C11 §6.4.5 wide (`Some(true)`, `L"..."` / `wchar_t*`) vs narrow (`Some(false)`, `"..."` / `char*`) string origin (`CWE-135`).
    pub is_wide_str: Option<bool>,
    /// True when a wide/narrow string was cast to the mismatched `char*`/`wchar_t*` type (`CWE-135`).
    pub wide_narrow_mismatch: bool,
    /// ISO C11 §6.3.2.1p2: true when a local C/C++ stack array or `malloc`/`alloca` buffer has uninitialized elements (`CWE-457`).
    pub elements_uninit: bool,
    /// ISO C11 §6.3.2.1p2: initialized element prefix length `K < N` after a partial counted loop (`CWE-457` `partial_init`).
    pub init_prefix_len: Option<i128>,
    /// ISO C11 §7.16: true when initialized as a variadic argument list inside a `...` function (`CWE-134`).
    pub is_va_list: bool,
    /// Dynamic string argument variable keys passed to an error-returning opaque call (`if err := f(x); err != nil { return }`).
    pub err_checked_args: Vec<String>,
    /// True when a local heap allocation was used by a non-escaping external display/copy call (`CWE-401` strict orphan gate).
    pub used_by_local_sink: bool,
    /// True when a local heap allocation passed a NULL check (`Live`) along a feasible path (`CWE-401` `_09`-`_14`).
    pub live_heap_on_feasible_path: bool,
    /// True when a PHP variable/array holds a stream/pipe handle opened from an absolute path/command (`fopen`/`popen`/`proc_open`).
    pub is_php_ext_handle: bool,
    /// True when a PHP value came from a 2+-arg command/output-param call (`system('ls', $retval)`).
    pub is_php_byref_cmd_ext: bool,
    /// True when an IEEE-754 `double` expression strictly exceeds `f32::MAX` (e.g. `float.MaxValue + 5`).
    pub exceeds_f32_max: bool,
    /// True when an IEEE-754 floating-point expression strictly exceeds `i64::MAX` / `i64::MIN` (e.g. `long.MaxValue + 5f`).
    pub exceeds_i64_max: bool,
    /// True when a `float`/`double` came from an unguarded 0-arg static external call (`IO.GetRandomDouble()`).
    pub is_static_ext_float: bool,
    /// True when an explicit `T::MAX` type-limit constant was assigned on a feasible branch (`_09`..`_14`).
    pub may_hit_type_max: bool,
    /// True when an explicit `T::MIN` type-limit constant was assigned on a feasible branch (`_09`..`_14`).
    pub may_hit_type_min: bool,
    /// Algebraic symbolic byte factor `(N, T)` for `N * sizeof(T)` when `sizeof(T)` is opaque (ISO C11 §6.5.3.4).
    pub sym_sizeof_factor: Option<(i128, String)>,
    /// Canonical opaque element type `T` for a buffer allocated with `N * sizeof(T)`.
    pub sym_sizeof_type: Option<String>,
    /// True if pointer had a negative offset (`p = buf - k`) preserved across `Null | Uninit` joins (`CWE-124`/`127`).
    pub has_neg_ptr_offset: bool,
    /// True if integer value derives from an explicit ISO C limit constant (`CHAR_MAX`/`SHRT_MAX`/`INT_MAX`).
    pub from_limit_const: bool,
    /// True if a tracked C/C++ heap allocation was passed as a raw pointer argument to any call (strict CWE-401 deref-only gate).
    pub passed_raw_to_call: bool,
    /// Go Language Spec §The zero value: local `var p *T` initialized to `nil` without explicit init.
    pub go_zero_nil_ptr: bool,
    /// Source string variable name parsed inside a `try` block (`int? parsedNum = int.Parse(data);`) so `if (parsedNum != null)` narrows `data` to `CharSet::NUMERIC`.
    pub parsed_from_var: Option<String>,
    /// ISO C §6.5(7) bit width of a single stack scalar whose address was taken (`&charBuffer` -> `Some(8)`, `&shortBuffer` -> `Some(16)`).
    pub pointee_scalar_bits: Option<u8>,
    /// True when a local heap allocation was stored into an escaping location (struct field, global, out-param, array, or returned).
    pub stored_to_escape: bool,
    /// True when a local `Typestate::Uninit` primitive scalar was assigned only in a top-level `if`/`else if` chain with an empty fallthrough `else`.
    pub may_be_uninit_missing_else: bool,
    /// True when a local container was initialized as a finite constant-key map (`std::unordered_map<K, V*>{...}`, `Map.of("k1", ...)`).
    pub is_finite_const_map: bool,
    /// True when a value came from a potentially-missing finite lookup or regex capture (`map[ext]`, `finiteMap.get(ext)`, `str.match(/...(...)/)`).
    pub maybe_null_lookup: bool,
    /// True when a container was produced by a pure delimiter split (`explode(',', x)`, `strings.Split(x, ",")`) so Wadler `C<T> -> T` pop preserves element provenance.
    pub is_split_container: bool,
    /// Raw external source passed into a Rust non-primitive turbofish deserializer (`deser::<Value>(&ext)`), recoverable on constant-key field extraction.
    pub rust_deser_src: Option<Box<AbstractVal>>,
    /// Unescaped external arg wrapped by a Java 1-arg static wrapper (`Optional.ofNullable(ext)`), recoverable solely on empty-string fallback `.m("")`.
    pub wrapped_ext_arg: Option<Box<AbstractVal>>,
    /// C/C++ anonymous local struct fields guaranteed still uninitialized (`struct { int id; int flags; } _rec;`).
    pub uninit_struct_fields: BTreeSet<String>,
    /// ISO C/C++ local pointer bound via `p = &x` while `x` is still `Typestate::Uninit`.
    pub points_to_uninit: Option<String>,
    /// ISO C/C++ local double-pointer bound via `pp = &p` while local pointer `p` is still `Typestate::Uninit`.
    pub points_to_uninit_ptr: Option<String>,
    /// True when a pointer value was loaded via `*pp` from an uninitialized inner pointer (`**pp` deref -> CWE-457).
    pub is_uninit_deref_ptr: bool,
    /// True when a signed C/C++ local `int` came from a 0-arg unresolved external call (`rand()`).
    pub is_c_zero_arg_int: bool,
    /// Java 2-arg `new` cookie candidate tracking distinct 1-arg `true` boolean setter method names.
    pub java_cookie_bool_setters: Option<BTreeSet<String>>,
    /// Java response object that received a 2-arg `new` cookie with <= 1 boolean `true` setter (missing `Secure`).
    pub java_resp_unsecured_cookie: bool,
    /// ISO C/C++ backing fixed-buffer byte size preserved across a struct-pointer cast (`(S *)buf`).
    pub cast_from_buf_bytes: Option<i128>,
    /// ISO C/C++ explicit function-pointer cast signature `(cast_ret_ty, cast_param_tys)` for CWE-843 checks.
    pub fn_ptr_cast_sig: Option<(String, Vec<String>)>,
}

impl Default for AbstractVal {
    fn default() -> Self {
        Self::unknown()
    }
}

impl AbstractVal {
    pub fn unknown() -> Self {
        Self {
            num: DualInterval::TOP,
            feasible_core: None,
            parse_witness: false,
            typestate: Typestate::Unknown,
            str_val: StringTemplate::default(),
            hir_type: None,
            is_unsigned: false,
            is_64bit: false,
            signed_bits: None,
            is_pointer: false,
            is_exact_zero_float: false,
            maybe_zero_fallthrough: false,
            neg_witness: false,
            from_mul_pair: None,
            checked_lower_nonneg: false,
            checked_lower_gt_zero: false,
            checked_upper: false,
            checked_upper_lt_zero: false,
            checked_nonnull: false,
            checked_zero_inclusive_half_guard: false,
            checked_nonzero: false,
            opaque_guarded: false,
            go_err_maybe_nil_ptr: false,
            alloc_id: None,
            alloc_origin: AllocOrigin::Unknown,
            is_heap_alloc: false,
            heap_escaped: false,
            map_entries: BTreeMap::new(),
            list_elems: Vec::new(),
            container_write_method: None,
            wadler_fresh: false,
            is_zero_arg_new: false,
            is_c_zero_arg_size: false,
            regex_chain_mask: None,
            wadler_write_count: 0,
            wadler_singleton: None,
            ref_alias_of: None,
            class_name: None,
            param_tag: None,
            union_last: None,
            known_str_len: None,
            max_str_len_feasible: None,
            from_calloc_unchecked: false,
            is_local_fresh_ext: false,
            from_zero_arg_method: false,
            min_cap_zero_witness: false,
            may_be_non_heap: false,
            float_const: None,
            wadler_invalidated: false,
            may_be_uninit: false,
            missing_nul_term: false,
            str_source_var: None,
            is_wide_str: None,
            wide_narrow_mismatch: false,
            elements_uninit: false,
            init_prefix_len: None,
            is_va_list: false,
            err_checked_args: Vec::new(),
            used_by_local_sink: false,
            live_heap_on_feasible_path: false,
            is_php_ext_handle: false,
            is_php_byref_cmd_ext: false,
            exceeds_f32_max: false,
            exceeds_i64_max: false,
            is_static_ext_float: false,
            may_hit_type_max: false,
            may_hit_type_min: false,
            sym_sizeof_factor: None,
            sym_sizeof_type: None,
            has_neg_ptr_offset: false,
            from_limit_const: false,
            passed_raw_to_call: false,
            go_zero_nil_ptr: false,
            parsed_from_var: None,
            pointee_scalar_bits: None,
            stored_to_escape: false,
            may_be_uninit_missing_else: false,
            is_finite_const_map: false,
            maybe_null_lookup: false,
            is_split_container: false,
            rust_deser_src: None,
            wrapped_ext_arg: None,
            uninit_struct_fields: BTreeSet::new(),
            points_to_uninit: None,
            points_to_uninit_ptr: None,
            is_uninit_deref_ptr: false,
            is_c_zero_arg_int: false,
            java_cookie_bool_setters: None,
            java_resp_unsecured_cookie: false,
            cast_from_buf_bytes: None,
            fn_ptr_cast_sig: None,
        }
    }

    pub fn exact_int(v: i128) -> Self {
        let mut a = Self::unknown();
        a.num = DualInterval::exact(v);
        a.neg_witness = v < 0;
        a
    }

    pub fn const_str(s: String) -> Self {
        let mut a = Self::unknown();
        a.known_str_len = Some(s.len() as i128);
        a.max_str_len_feasible = Some(s.len() as i128);
        a.str_val = StringTemplate::Const(s.clone());
        a.alloc_origin = AllocOrigin::GlobalOrLit;
        a.typestate = Typestate::Live {
            cap_bytes: Some(DualInterval::exact((s.len() + 1) as i128)),
            cap_elems: Some(DualInterval::exact((s.len() + 1) as i128)),
            elem_size: Some(1),
            is_stack: true,
            pointee_var: None,
            offset_elems: DualInterval::exact(0),
        };
        a
    }

    pub fn null_ptr() -> Self {
        let mut a = Self::unknown();
        a.num = DualInterval::exact(0);
        a.typestate = Typestate::Null;
        a.is_pointer = true;
        a
    }

    pub fn entry_param(hir_type: Option<HirType>) -> Self {
        let mut a = Self::unknown();
        if let Some(ref ty) = hir_type {
            a.is_unsigned = ty.is_signed_int() == Some(false);
            a.is_64bit = ty.bit_width().is_some_and(|w| w >= 64);
            if ty.is_signed_int() == Some(true) {
                a.signed_bits = ty.bit_width();
            } else if ty.kind == ironoak_hir::HirTypeKind::Char
                && !ty.is_pointer()
                && !ty.is_array()
            {
                a.signed_bits = Some(8);
            }
            a.is_pointer = ty.is_pointer();
            if a.is_unsigned {
                a.num = DualInterval::may_only(0, INF);
            }
            if let Some(len) = ty.fixed_array_len() {
                a.alloc_origin = AllocOrigin::Stack;
                a.typestate = Typestate::Live {
                    cap_bytes: ty
                        .element_byte_size()
                        .map(|es| DualInterval::exact((len * es) as i128)),
                    cap_elems: Some(DualInterval::exact(len as i128)),
                    elem_size: ty.element_byte_size(),
                    is_stack: true,
                    pointee_var: None,
                    offset_elems: DualInterval::exact(0),
                };
            }
        }
        a.hir_type = hir_type;
        a.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::EntryParam,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        a
    }

    pub fn join(&self, other: &Self) -> Self {
        let mut map_entries = BTreeMap::new();
        for (k, v1) in &self.map_entries {
            if let Some(v2) = other.map_entries.get(k) {
                map_entries.insert(k.clone(), Box::new(v1.join(v2)));
            } else {
                map_entries.insert(k.clone(), v1.clone());
            }
        }
        for (k, v2) in &other.map_entries {
            if !map_entries.contains_key(k) {
                map_entries.insert(k.clone(), v2.clone());
            }
        }
        let self_zero = self.is_exact_zero_float || self.num.as_exact() == Some(0);
        let other_zero = other.is_exact_zero_float || other.num.as_exact() == Some(0);
        let feasible_core = match (self.feasible_core, other.feasible_core) {
            (Some(a), Some(b)) => Some(a.join(b)),
            (Some(a), None) if self.parse_witness => Some(a),
            (None, Some(b)) if other.parse_witness => Some(b),
            _ => None,
        };
        let parse_witness = feasible_core.is_some() && (self.parse_witness || other.parse_witness);
        // Joining a sanitized (`passed_opaque_call = true`) branch with a constant numeric branch
        // (e.g. PHP `if (settype($t, "integer")) $t = $t; else $t = 0;`) MUST preserve `passed_opaque_call`!
        // Joining a `Typestate::Null` branch with a constant string branch (`if (c) data = null; else data = "5";`)
        // preserves the constant string (since null cannot supply a non-constant string to a parser).
        let mut joined_str = if self.typestate == Typestate::Null
            && matches!(
                other.str_val,
                StringTemplate::Const(_) | StringTemplate::ConstSet(_)
            ) {
            other.str_val.clone()
        } else if other.typestate == Typestate::Null
            && matches!(
                self.str_val,
                StringTemplate::Const(_) | StringTemplate::ConstSet(_)
            )
        {
            self.str_val.clone()
        } else {
            self.str_val.join(&other.str_val)
        };
        if (self.str_val.passed_opaque_call() && other.num.as_exact().is_some())
            || (other.str_val.passed_opaque_call() && self.num.as_exact().is_some())
        {
            joined_str = joined_str.mark_passed_opaque_call();
        }
        Self {
            num: self.num.join(other.num),
            feasible_core,
            parse_witness,
            typestate: self.typestate.join(&other.typestate),
            str_val: joined_str,
            hir_type: self.hir_type.clone().or_else(|| other.hir_type.clone()),
            is_unsigned: self.is_unsigned && other.is_unsigned,
            is_64bit: self.is_64bit || other.is_64bit,
            signed_bits: self.signed_bits.or(other.signed_bits),
            is_pointer: self.is_pointer || other.is_pointer,
            is_exact_zero_float: self.is_exact_zero_float && other.is_exact_zero_float,
            maybe_zero_fallthrough: self.maybe_zero_fallthrough
                || other.maybe_zero_fallthrough
                || (self_zero != other_zero),
            neg_witness: self.neg_witness || other.neg_witness,
            from_mul_pair: if self.from_mul_pair == other.from_mul_pair {
                self.from_mul_pair.clone()
            } else {
                None
            },
            checked_lower_nonneg: self.checked_lower_nonneg && other.checked_lower_nonneg,
            checked_lower_gt_zero: self.checked_lower_gt_zero && other.checked_lower_gt_zero,
            checked_upper: self.checked_upper && other.checked_upper,
            checked_upper_lt_zero: self.checked_upper_lt_zero && other.checked_upper_lt_zero,
            checked_nonnull: self.checked_nonnull && other.checked_nonnull,
            checked_zero_inclusive_half_guard: self.checked_zero_inclusive_half_guard
                && other.checked_zero_inclusive_half_guard,
            checked_nonzero: self.checked_nonzero && other.checked_nonzero,
            opaque_guarded: self.opaque_guarded && other.opaque_guarded,
            go_err_maybe_nil_ptr: self.go_err_maybe_nil_ptr || other.go_err_maybe_nil_ptr,
            go_zero_nil_ptr: (self.go_zero_nil_ptr || other.go_zero_nil_ptr)
                && !(matches!(self.typestate, Typestate::Live { .. })
                    && matches!(other.typestate, Typestate::Live { .. })),
            alloc_id: match (self.alloc_id, other.alloc_id) {
                (Some(a), Some(b)) if a == b => Some(a),
                (Some(a), None)
                    if matches!(other.typestate, Typestate::Null | Typestate::Uninit) =>
                {
                    Some(a)
                }
                (None, Some(a))
                    if matches!(self.typestate, Typestate::Null | Typestate::Uninit) =>
                {
                    Some(a)
                }
                _ => None,
            },
            alloc_origin: if self.alloc_origin == other.alloc_origin {
                self.alloc_origin
            } else if self.typestate == Typestate::Null {
                other.alloc_origin
            } else if other.typestate == Typestate::Null {
                self.alloc_origin
            } else {
                self.alloc_origin.join(other.alloc_origin)
            },
            is_heap_alloc: self.is_heap_alloc && other.is_heap_alloc,
            heap_escaped: self.heap_escaped || other.heap_escaped,
            map_entries,
            list_elems: if self.list_elems == other.list_elems {
                self.list_elems.clone()
            } else if self.list_elems.is_empty() && other.list_elems.len() <= 16 {
                other.list_elems.clone()
            } else if other.list_elems.is_empty() && self.list_elems.len() <= 16 {
                self.list_elems.clone()
            } else if self.list_elems.len() == other.list_elems.len()
                && !self.list_elems.is_empty()
                && self.list_elems.len() <= 16
            {
                self.list_elems
                    .iter()
                    .zip(other.list_elems.iter())
                    .map(|(a, b)| a.join(b))
                    .collect()
            } else {
                Vec::new()
            },
            container_write_method: self
                .container_write_method
                .clone()
                .or_else(|| other.container_write_method.clone()),
            wadler_fresh: self.wadler_fresh && other.wadler_fresh,
            is_zero_arg_new: self.is_zero_arg_new && other.is_zero_arg_new,
            is_c_zero_arg_size: (self.is_c_zero_arg_size || other.is_c_zero_arg_size)
                && !self.checked_upper
                && !other.checked_upper,
            regex_chain_mask: match (self.regex_chain_mask, other.regex_chain_mask) {
                (Some(a), Some(b)) => Some(a.union(b)),
                _ => None,
            },
            wadler_write_count: self.wadler_write_count.max(other.wadler_write_count),
            wadler_singleton: if self.wadler_singleton == other.wadler_singleton {
                self.wadler_singleton.clone()
            } else {
                None
            },
            ref_alias_of: if self.ref_alias_of == other.ref_alias_of {
                self.ref_alias_of.clone()
            } else {
                None
            },
            class_name: self.class_name.clone().or_else(|| other.class_name.clone()),
            param_tag: if self.param_tag == other.param_tag {
                self.param_tag
            } else {
                None
            },
            union_last: if self.union_last == other.union_last {
                self.union_last.clone()
            } else {
                None
            },
            known_str_len: if self.known_str_len == other.known_str_len {
                self.known_str_len
            } else {
                None
            },
            max_str_len_feasible: match (self.max_str_len_feasible, other.max_str_len_feasible) {
                (Some(a), Some(b)) => Some(a.max(b)),
                (Some(a), None) | (None, Some(a)) => Some(a),
                (None, None) => None,
            },
            from_calloc_unchecked: self.from_calloc_unchecked || other.from_calloc_unchecked,
            is_local_fresh_ext: self.is_local_fresh_ext || other.is_local_fresh_ext,
            from_zero_arg_method: self.from_zero_arg_method && other.from_zero_arg_method,
            min_cap_zero_witness: self.min_cap_zero_witness || other.min_cap_zero_witness,
            may_be_non_heap: self.may_be_non_heap || other.may_be_non_heap,
            float_const: match (self.float_const, other.float_const) {
                (Some(a), Some(b)) => Some(if a.abs() >= b.abs() { a } else { b }),
                (Some(a), None) if other.num.as_exact().is_some() => {
                    let b = other.num.as_exact().unwrap_or(0) as f64;
                    Some(if a.abs() >= b.abs() { a } else { b })
                }
                (None, Some(b)) if self.num.as_exact().is_some() => {
                    let a = self.num.as_exact().unwrap_or(0) as f64;
                    Some(if a.abs() >= b.abs() { a } else { b })
                }
                _ => None,
            },
            wadler_invalidated: self.wadler_invalidated || other.wadler_invalidated,
            may_be_uninit: self.may_be_uninit || other.may_be_uninit,
            missing_nul_term: self.missing_nul_term || other.missing_nul_term,
            str_source_var: if self.str_source_var == other.str_source_var {
                self.str_source_var.clone()
            } else {
                None
            },
            is_wide_str: if self.is_wide_str == other.is_wide_str {
                self.is_wide_str
            } else if self.typestate == Typestate::Null {
                other.is_wide_str
            } else if other.typestate == Typestate::Null {
                self.is_wide_str
            } else {
                None
            },
            wide_narrow_mismatch: self.wide_narrow_mismatch || other.wide_narrow_mismatch,
            elements_uninit: (self.elements_uninit && other.elements_uninit)
                || (self.elements_uninit
                    && matches!(other.typestate, Typestate::Null | Typestate::Uninit))
                || (other.elements_uninit
                    && matches!(self.typestate, Typestate::Null | Typestate::Uninit)),
            init_prefix_len: match (self.init_prefix_len, other.init_prefix_len) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (Some(a), None)
                    if other.elements_uninit
                        || matches!(other.typestate, Typestate::Null | Typestate::Uninit) =>
                {
                    Some(a)
                }
                (None, Some(b))
                    if self.elements_uninit
                        || matches!(self.typestate, Typestate::Null | Typestate::Uninit) =>
                {
                    Some(b)
                }
                _ => None,
            },
            is_va_list: self.is_va_list && other.is_va_list,
            err_checked_args: if self.err_checked_args == other.err_checked_args {
                self.err_checked_args.clone()
            } else {
                Vec::new()
            },
            used_by_local_sink: self.used_by_local_sink || other.used_by_local_sink,
            live_heap_on_feasible_path: !matches!(
                self.typestate,
                Typestate::Freed | Typestate::MaybeFreed
            ) && !matches!(
                other.typestate,
                Typestate::Freed | Typestate::MaybeFreed
            ) && ((self.live_heap_on_feasible_path
                && matches!(
                    other.typestate,
                    Typestate::Null
                        | Typestate::Uninit
                        | Typestate::Live { .. }
                        | Typestate::MaybeNull { .. }
                ))
                || (other.live_heap_on_feasible_path
                    && matches!(
                        self.typestate,
                        Typestate::Null
                            | Typestate::Uninit
                            | Typestate::Live { .. }
                            | Typestate::MaybeNull { .. }
                    ))),
            is_php_ext_handle: self.is_php_ext_handle || other.is_php_ext_handle,
            is_php_byref_cmd_ext: self.is_php_byref_cmd_ext || other.is_php_byref_cmd_ext,
            exceeds_f32_max: self.exceeds_f32_max || other.exceeds_f32_max,
            exceeds_i64_max: self.exceeds_i64_max || other.exceeds_i64_max,
            is_static_ext_float: self.is_static_ext_float || other.is_static_ext_float,
            may_hit_type_max: self.may_hit_type_max || other.may_hit_type_max,
            may_hit_type_min: self.may_hit_type_min || other.may_hit_type_min,
            sym_sizeof_factor: if self.sym_sizeof_factor == other.sym_sizeof_factor
                || matches!(other.typestate, Typestate::Null | Typestate::Uninit)
            {
                self.sym_sizeof_factor.clone()
            } else if matches!(self.typestate, Typestate::Null | Typestate::Uninit) {
                other.sym_sizeof_factor.clone()
            } else {
                None
            },
            sym_sizeof_type: if self.sym_sizeof_type == other.sym_sizeof_type
                || matches!(other.typestate, Typestate::Null | Typestate::Uninit)
            {
                self.sym_sizeof_type.clone()
            } else if matches!(self.typestate, Typestate::Null | Typestate::Uninit) {
                other.sym_sizeof_type.clone()
            } else {
                None
            },
            has_neg_ptr_offset: self.has_neg_ptr_offset || other.has_neg_ptr_offset,
            from_limit_const: self.from_limit_const || other.from_limit_const,
            passed_raw_to_call: self.passed_raw_to_call || other.passed_raw_to_call,
            parsed_from_var: if self.parsed_from_var == other.parsed_from_var {
                self.parsed_from_var.clone()
            } else if matches!(self.typestate, Typestate::Null | Typestate::Uninit) {
                other.parsed_from_var.clone()
            } else if matches!(other.typestate, Typestate::Null | Typestate::Uninit) {
                self.parsed_from_var.clone()
            } else {
                None
            },
            pointee_scalar_bits: if self.pointee_scalar_bits == other.pointee_scalar_bits {
                self.pointee_scalar_bits
            } else if matches!(self.typestate, Typestate::Null | Typestate::Uninit) {
                other.pointee_scalar_bits
            } else if matches!(other.typestate, Typestate::Null | Typestate::Uninit) {
                self.pointee_scalar_bits
            } else {
                None
            },
            stored_to_escape: self.stored_to_escape || other.stored_to_escape,
            may_be_uninit_missing_else: self.may_be_uninit_missing_else
                || other.may_be_uninit_missing_else,
            is_finite_const_map: self.is_finite_const_map && other.is_finite_const_map,
            maybe_null_lookup: self.maybe_null_lookup || other.maybe_null_lookup,
            is_split_container: self.is_split_container || other.is_split_container,
            rust_deser_src: match (&self.rust_deser_src, &other.rust_deser_src) {
                (Some(a), Some(b)) => Some(Box::new(a.join(b))),
                (Some(a), None) => Some(a.clone()),
                (None, Some(b)) => Some(b.clone()),
                (None, None) => None,
            },
            wrapped_ext_arg: match (&self.wrapped_ext_arg, &other.wrapped_ext_arg) {
                (Some(a), Some(b)) => Some(Box::new(a.join(b))),
                (Some(a), None) => Some(a.clone()),
                (None, Some(b)) => Some(b.clone()),
                (None, None) => None,
            },
            uninit_struct_fields: self
                .uninit_struct_fields
                .intersection(&other.uninit_struct_fields)
                .cloned()
                .collect(),
            points_to_uninit: if self.points_to_uninit == other.points_to_uninit {
                self.points_to_uninit.clone()
            } else {
                None
            },
            points_to_uninit_ptr: if self.points_to_uninit_ptr == other.points_to_uninit_ptr {
                self.points_to_uninit_ptr.clone()
            } else {
                None
            },
            is_uninit_deref_ptr: self.is_uninit_deref_ptr && other.is_uninit_deref_ptr,
            is_c_zero_arg_int: self.is_c_zero_arg_int || other.is_c_zero_arg_int,
            java_cookie_bool_setters: match (
                &self.java_cookie_bool_setters,
                &other.java_cookie_bool_setters,
            ) {
                (Some(a), Some(b)) => Some(a.intersection(b).cloned().collect()),
                _ => None,
            },
            java_resp_unsecured_cookie: self.java_resp_unsecured_cookie
                && other.java_resp_unsecured_cookie,
            cast_from_buf_bytes: match (self.cast_from_buf_bytes, other.cast_from_buf_bytes) {
                (Some(a), Some(b)) => Some(a.max(b)),
                _ => None,
            },
            fn_ptr_cast_sig: if self.fn_ptr_cast_sig == other.fn_ptr_cast_sig {
                self.fn_ptr_cast_sig.clone()
            } else {
                None
            },
        }
    }
}

/// One correlated guard disjunct (`S_guard`, `K <= 4`): tracks exact branch assumptions
/// `(predicate_key -> truth)` alongside the variable store realized under those assumptions.
#[derive(Clone, Debug, Default)]
pub struct GuardWorld {
    pub assumptions: BTreeMap<String, bool>,
    pub vars: BTreeMap<String, AbstractVal>,
    pub reachable: bool,
}

/// Abstract environment at a program point.
#[derive(Clone, Debug, Default)]
pub struct Env {
    pub vars: BTreeMap<String, AbstractVal>,
    pub reachable: bool,
    pub derefed_before_null_check: BTreeMap<String, ironoak_hir::Span>,
    pub mul_overflow_guarded: BTreeSet<(String, String)>,
    pub has_sibling_neg_check: bool,
    pub suppress_uninit: bool,
    pub addr_or_cond_assigned: BTreeSet<String>,
    /// Variables written inside any branch of an `if`/`switch` in this function (strict C `uninit_read` gate).
    pub written_in_any_branch: BTreeSet<String>,
    /// Buffers with at least one indexed element store (`arr[i] = ...`) anywhere in the current function.
    pub index_written_in_fn: BTreeSet<String>,
    /// Struct/object variables with at least one direct field store (`s.f = ...`) anywhere in the current function.
    pub field_written_in_fn: BTreeSet<String>,
    pub next_alloc_id: u32,
    pub in_conditional_branch: bool,
    /// Active C/C++ preprocessor `#ifdef/#else` arm commitments `(block_id -> arm_id)`.
    pub pp_committed: std::collections::HashMap<u32, u32>,
    /// Correlated Guard Disjuncts (`S_guard`, capped at `MAX_GUARD_WORLDS = 4`).
    pub guard_worlds: Vec<GuardWorld>,
    /// Go `(val_var, err_var)` pairings (`err_var -> val_var`).
    pub go_err_pairs: BTreeMap<String, String>,
    /// Go error variables known to be in the `err != nil` branch (for polarity deref check).
    pub go_err_active_nonnull: BTreeSet<String>,
    /// Local variables declared via `VarDecl` in the current function (C/C++ CWE-401 leak scope).
    pub local_vars: BTreeSet<String>,
    /// Reference parameters (`T&` / `int * &data`) whose assigned allocations escape to caller.
    pub ref_params: BTreeSet<String>,
    /// Local/parameter variables whose own declaration has `HirType::is_nullable == true`.
    pub local_nullable_vars: BTreeSet<String>,
    /// Local C/C++ `char buf[N]` buffers filled by an external multi-arg call or NUL-terminated (`W2a-strict`).
    pub c_filled_char_bufs: BTreeSet<String>,
    /// Nesting depth inside `HirStmt::Try::body` (R6 Gate #2: abstain on caught W1 hazards).
    pub in_try_depth: usize,
    /// R5 RFC 9110 `"text/html"` response entry parameter variable name (`owasp_java CWE-79`).
    pub html_response_var: Option<String>,
    /// R3 C/C++ buffers guarded by `1arg_call(src) < sizeof(dst)` (discharges fixed-buffer copy overflow).
    pub copy_len_guarded_vars: BTreeSet<String>,
    /// True iff the enclosing C/C++ function body contains any `free`/`delete` call (EAP-RP ownership gate).
    pub fn_has_dealloc: bool,
    /// Accumulated variable store reaching `break` statements inside the innermost enclosing loop.
    pub break_exit_vars: Option<BTreeMap<String, AbstractVal>>,
    /// Pure syntactic canonicalize-then-prefix-check suppression for the current statement only.
    pub suppress_path_traversal_once: bool,
    /// Local C/C++ variables directly freed via `free(v)` / `delete v` / `delete[] v` in the enclosing function (EAP-RP ownership).
    pub fn_freed_vars: BTreeSet<String>,
    /// Local C/C++ scalar variables whose branch writes occur in strictly one top-level `if`/`else if` chain in the function.
    pub single_if_chain_written: BTreeSet<String>,
    /// Nesting depth inside `HirStmt::Loop` bodies.
    pub loop_depth: usize,
    /// True iff an anchored domain/host allowlist regex guard (`^(a\.b|c\.d)$` / `\A(a\.b|c\.d)\z`)
    /// dominates the current path (discharges RFC 9110 `Location` open redirect).
    pub host_allowlist_guarded: bool,
    /// True iff the enclosing function/method carries attribute annotations (e.g. C# `[HttpGet]`).
    pub fn_has_annotations: bool,
}

impl Env {
    pub fn new_reachable() -> Self {
        Self {
            vars: BTreeMap::new(),
            reachable: true,
            derefed_before_null_check: BTreeMap::new(),
            mul_overflow_guarded: BTreeSet::new(),
            has_sibling_neg_check: false,
            suppress_uninit: false,
            addr_or_cond_assigned: BTreeSet::new(),
            written_in_any_branch: BTreeSet::new(),
            index_written_in_fn: BTreeSet::new(),
            field_written_in_fn: BTreeSet::new(),
            next_alloc_id: 1,
            in_conditional_branch: false,
            pp_committed: std::collections::HashMap::new(),
            guard_worlds: Vec::new(),
            go_err_pairs: BTreeMap::new(),
            go_err_active_nonnull: BTreeSet::new(),
            local_vars: BTreeSet::new(),
            ref_params: BTreeSet::new(),
            local_nullable_vars: BTreeSet::new(),
            c_filled_char_bufs: BTreeSet::new(),
            in_try_depth: 0,
            html_response_var: None,
            copy_len_guarded_vars: BTreeSet::new(),
            fn_has_dealloc: false,
            break_exit_vars: None,
            suppress_path_traversal_once: false,
            fn_freed_vars: BTreeSet::new(),
            single_if_chain_written: BTreeSet::new(),
            loop_depth: 0,
            host_allowlist_guarded: false,
            fn_has_annotations: false,
        }
    }

    pub fn fresh_alloc_id(&mut self) -> u32 {
        let id = self.next_alloc_id;
        self.next_alloc_id = self.next_alloc_id.wrapping_add(1).max(1);
        id
    }

    pub fn clear_derefs_for(&mut self, var: &str) {
        let prefix = format!("{var}.");
        self.derefed_before_null_check
            .retain(|k, _| k != var && !k.starts_with(&prefix));
    }

    /// Invalidates any correlated guard world assumptions that mention a mutated variable `var`.
    pub fn invalidate_guard_var(&mut self, var: &str) {
        if self.guard_worlds.is_empty() {
            return;
        }
        for w in &mut self.guard_worlds {
            w.assumptions
                .retain(|pred_k, _| !pred_key_mentions(pred_k, var));
        }
        self.guard_worlds.retain(|w| !w.assumptions.is_empty());
    }

    /// Updates a variable in both `self.vars` and every active `guard_world`.
    pub fn set_var_with_worlds(&mut self, name: String, val: AbstractVal) {
        self.invalidate_guard_var(&name);
        for w in &mut self.guard_worlds {
            w.vars.insert(name.clone(), val.clone());
        }
        self.vars.insert(name, val);
    }

    pub fn join(&self, other: &Self) -> Self {
        let merged_break = match (&self.break_exit_vars, &other.break_exit_vars) {
            (Some(a), Some(b)) => Some(join_var_maps(a, b)),
            (Some(a), None) => Some(a.clone()),
            (None, Some(b)) => Some(b.clone()),
            (None, None) => None,
        };
        if !self.reachable {
            let mut res = other.clone();
            res.break_exit_vars = merged_break;
            return res;
        }
        if !other.reachable {
            let mut res = self.clone();
            res.break_exit_vars = merged_break;
            return res;
        }
        let vars = join_var_maps(&self.vars, &other.vars);
        let mut derefed = BTreeMap::new();
        for (k, sp) in &self.derefed_before_null_check {
            if other.derefed_before_null_check.contains_key(k) {
                derefed.insert(k.clone(), *sp);
            }
        }
        let guarded: BTreeSet<_> = self
            .mul_overflow_guarded
            .intersection(&other.mul_overflow_guarded)
            .cloned()
            .collect();
        let mut pp_committed = std::collections::HashMap::new();
        for (&bid, &arm) in &self.pp_committed {
            if other.pp_committed.get(&bid) == Some(&arm) {
                pp_committed.insert(bid, arm);
            }
        }
        let mut go_err_pairs = BTreeMap::new();
        for (k, v) in &self.go_err_pairs {
            if other.go_err_pairs.get(k) == Some(v) {
                go_err_pairs.insert(k.clone(), v.clone());
            }
        }
        let go_err_active_nonnull: BTreeSet<_> = self
            .go_err_active_nonnull
            .intersection(&other.go_err_active_nonnull)
            .cloned()
            .collect();

        Self {
            vars,
            reachable: true,
            derefed_before_null_check: derefed,
            mul_overflow_guarded: guarded,
            has_sibling_neg_check: self.has_sibling_neg_check || other.has_sibling_neg_check,
            suppress_uninit: self.suppress_uninit || other.suppress_uninit,
            addr_or_cond_assigned: self
                .addr_or_cond_assigned
                .union(&other.addr_or_cond_assigned)
                .cloned()
                .collect(),
            written_in_any_branch: self
                .written_in_any_branch
                .union(&other.written_in_any_branch)
                .cloned()
                .collect(),
            index_written_in_fn: self
                .index_written_in_fn
                .union(&other.index_written_in_fn)
                .cloned()
                .collect(),
            field_written_in_fn: self
                .field_written_in_fn
                .union(&other.field_written_in_fn)
                .cloned()
                .collect(),
            next_alloc_id: self.next_alloc_id.max(other.next_alloc_id),
            in_conditional_branch: self.in_conditional_branch && other.in_conditional_branch,
            pp_committed,
            guard_worlds: Vec::new(),
            go_err_pairs,
            go_err_active_nonnull,
            local_vars: self.local_vars.union(&other.local_vars).cloned().collect(),
            ref_params: self.ref_params.union(&other.ref_params).cloned().collect(),
            local_nullable_vars: self
                .local_nullable_vars
                .union(&other.local_nullable_vars)
                .cloned()
                .collect(),
            c_filled_char_bufs: self
                .c_filled_char_bufs
                .union(&other.c_filled_char_bufs)
                .cloned()
                .collect(),
            in_try_depth: self.in_try_depth.min(other.in_try_depth),
            html_response_var: self
                .html_response_var
                .clone()
                .or_else(|| other.html_response_var.clone()),
            copy_len_guarded_vars: self
                .copy_len_guarded_vars
                .intersection(&other.copy_len_guarded_vars)
                .cloned()
                .collect(),
            fn_has_dealloc: self.fn_has_dealloc || other.fn_has_dealloc,
            break_exit_vars: merged_break,
            suppress_path_traversal_once: false,
            fn_freed_vars: self
                .fn_freed_vars
                .union(&other.fn_freed_vars)
                .cloned()
                .collect(),
            single_if_chain_written: self
                .single_if_chain_written
                .union(&other.single_if_chain_written)
                .cloned()
                .collect(),
            loop_depth: self.loop_depth.min(other.loop_depth),
            host_allowlist_guarded: self.host_allowlist_guarded && other.host_allowlist_guarded,
            fn_has_annotations: self.fn_has_annotations || other.fn_has_annotations,
        }
    }
}

pub fn join_var_maps(
    a: &BTreeMap<String, AbstractVal>,
    b: &BTreeMap<String, AbstractVal>,
) -> BTreeMap<String, AbstractVal> {
    let mut vars = BTreeMap::new();
    for (k, v1) in a {
        if let Some(v2) = b.get(k) {
            vars.insert(k.clone(), v1.join(v2));
        } else {
            vars.insert(k.clone(), v1.clone());
        }
    }
    for (k, v2) in b {
        if !vars.contains_key(k) {
            vars.insert(k.clone(), v2.clone());
        }
    }
    vars
}

fn pred_key_mentions(pred_key: &str, var: &str) -> bool {
    pred_key
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .any(|tok| tok == var)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ext_hole(passed_opaque_call: bool) -> TemplateSeg {
        TemplateSeg::Hole {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::NativeExternal,
            excluded: BTreeSet::new(),
            from_format_spec: false,
            passed_opaque_call,
            param_idx: None,
        }
    }

    #[test]
    fn template_set_join_and_overflow_semantics() {
        let t1 = StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from("SELECT * FROM a WHERE x='")),
            ext_hole(false),
            TemplateSeg::Lit(String::from("'")),
        ]);
        let t2 = StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from("SELECT * FROM b WHERE y='")),
            ext_hole(false),
            TemplateSeg::Lit(String::from("'")),
        ]);
        let joined = t1.join(&t2);
        assert!(matches!(joined, StringTemplate::TemplateSet(_)));
        assert_eq!(joined.iter_templates().len(), 2);
        assert!(joined.is_direct_raw());

        // Deduplicates identical variants
        assert_eq!(joined.join(&t1).iter_templates().len(), 2);

        // Const("") and prefix-matching Const("/tmp/") preserve Template; non-matching Const widens to Unknown
        let c_empty = StringTemplate::Const(String::new());
        let c_empty_join = c_empty.join(&t1);
        assert_eq!(c_empty_join, t1);

        let path_tpl = StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from("/tmp/")),
            ext_hole(false),
        ]);
        let path_const = StringTemplate::Const(String::from("/tmp/foo"));
        assert_eq!(path_const.join(&path_tpl), path_tpl);

        let c1 = StringTemplate::Const(String::from("SELECT 1"));
        let cj = c1.join(&t1);
        assert!(matches!(cj, StringTemplate::Unknown { .. }));
        assert_eq!(cj.iter_templates().len(), 0);

        let mut cs2 = BTreeSet::new();
        cs2.insert(String::from("SELECT 1"));
        cs2.insert(String::from("SELECT 2"));
        let cs_joined = StringTemplate::ConstSet(cs2).join(&t1);
        assert!(matches!(cs_joined, StringTemplate::Unknown { .. }));
        assert_eq!(cs_joined.iter_templates().len(), 0);

        // 5th distinct Template overflows to Unknown
        let t3 = StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from("SELECT * FROM c WHERE z=")),
            ext_hole(false),
        ]);
        let t4 = StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from("SELECT * FROM d WHERE w=")),
            ext_hole(false),
        ]);
        let t5 = StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from("SELECT * FROM e WHERE v=")),
            ext_hole(false),
        ]);
        let four = joined.join(&t3).join(&t4);
        assert_eq!(four.iter_templates().len(), 4);
        let five = four.join(&t5);
        assert!(matches!(five, StringTemplate::Unknown { .. }));
    }

    #[test]
    fn template_set_bounded_cartesian_concat_and_sanitization() {
        let a1 =
            StringTemplate::Template(vec![TemplateSeg::Lit(String::from("A")), ext_hole(false)]);
        let a2 =
            StringTemplate::Template(vec![TemplateSeg::Lit(String::from("B")), ext_hole(false)]);
        let b1 =
            StringTemplate::Template(vec![TemplateSeg::Lit(String::from("X")), ext_hole(false)]);
        let b2 =
            StringTemplate::Template(vec![TemplateSeg::Lit(String::from("Y")), ext_hole(false)]);
        let set_a = a1.join(&a2);
        let set_b = b1.join(&b2);
        let prod = set_a.concat(&set_b);
        assert_eq!(prod.iter_templates().len(), 4);

        // 3 * 2 = 6 > 4 falls back cleanly without panicking or exploding
        let a3 =
            StringTemplate::Template(vec![TemplateSeg::Lit(String::from("C")), ext_hole(false)]);
        let set_a3 = set_a.join(&a3);
        let overflow = set_a3.concat(&set_b);
        assert!(matches!(
            overflow,
            StringTemplate::Template(_) | StringTemplate::Unknown { .. }
        ));
        assert!(overflow.provenance().is_direct_raw_prov());

        // Sanitized + Unsanitized TemplateSet preserves rawness of unsanitized branch
        let san = StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from("SELECT * FROM a WHERE x='")),
            ext_hole(true),
        ]);
        let mixed = san.join(&t_raw());
        assert!(!mixed.passed_opaque_call());
        assert!(mixed.is_direct_raw());

        // Sanitized + Const preserves passed_opaque_call
        let san_plus_const = san.join(&StringTemplate::Const(String::from("SELECT 1")));
        assert!(san_plus_const.passed_opaque_call());
        assert!(!san_plus_const.is_direct_raw());
    }

    fn t_raw() -> StringTemplate {
        StringTemplate::Template(vec![
            TemplateSeg::Lit(String::from("SELECT * FROM b WHERE y='")),
            ext_hole(false),
        ])
    }

    #[test]
    fn exclude_substring_preserves_posix_single_quote_under_backslash() {
        let raw = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::NativeExternal,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: None,
        };
        let bs_sq = raw.exclude_substring("\\'");
        assert!(bs_sq.charset().contains(CharSet::SINGLE_QUOTE));
        if let StringTemplate::Unknown { excluded, .. } = &bs_sq {
            assert!(excluded.contains("\\'"));
        } else {
            panic!("expected Unknown");
        }

        let bs_dq = raw.exclude_substring("\\\"");
        assert!(bs_dq.charset().contains(CharSet::DOUBLE_QUOTE));
        if let StringTemplate::Unknown { excluded, .. } = &bs_dq {
            assert!(excluded.contains("\\\""));
        } else {
            panic!("expected Unknown");
        }

        let rem_sq = raw.exclude_substring("'");
        assert!(!rem_sq.charset().contains(CharSet::SINGLE_QUOTE));
        let rem_dq = raw.exclude_substring("\"");
        assert!(!rem_dq.charset().contains(CharSet::DOUBLE_QUOTE));
    }
}
