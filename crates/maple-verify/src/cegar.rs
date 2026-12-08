//! Maple-CEGAR: Language-agnostic, path-sensitive Interval + Difference-Bound +
//! Ownership Witness Prover operating directly over [`ironoak_hir::HirFile`].
//!
//! Instead of pattern-matching syntax or relying solely on forward taint bits,
//! every finding emitted here must construct a **concrete counterexample witness**
//! proving that a reachable execution violates one of two decidable micro-theories:
//!
//! 1. **Theory 1 — Interval & Difference-Bound Arithmetic** (`[lo, hi]` in `i128`
//!    plus relational `x - y <= k` constraints):
//!    - Integer overflow & underflow (`rule_id = 31`, CWE-190 / CWE-191)
//!    - Narrowing numeric truncation (`rule_id = 31`, CWE-197)
//!    - Array index & buffer bounds (`rule_id = 26 / 27`, CWE-121 / 122 / 124 / 126 / 127 / 129)
//!    - Divide / modulo by zero (`rule_id = 28`, CWE-369)
//!    - Uncontrolled memory / collection allocation (`rule_id = 26`, CWE-789 / CWE-400)
//!
//! 2. **Theory 2 — Path-Sensitive Ownership & Null Automaton**:
//!    - NULL pointer dereference (`rule_id = 22`, CWE-476)
//!    - Use-after-free (`rule_id = 23`, CWE-416)
//!    - Double free (`rule_id = 24`, CWE-415)
//!    - Free of stack/non-heap memory & mismatched `malloc`/`new`/`delete[]` (`rule_id = 30`, CWE-590 / CWE-762)
//!
//! Zero third-party dependencies, `#![forbid(unsafe_code)]`, strictly bounded in
//! path count and recursion depth for linear-time whole-repo execution.

use std::collections::{HashMap, HashSet};

use ironoak_hir::{
    AssignOp, BinOp, HirClass, HirExpr, HirField, HirFile, HirFn, HirLiteral, HirStmt, HirTarget,
    Span, UnaryOp,
};

const MAX_CALL_DEPTH: usize = 3;
const MAX_STMT_BUDGET: usize = 2048;
const MAX_UNBOUNDED_ALLOC: i128 = 1_000_000;

/// Proof-carrying vulnerability confirmed by Maple-CEGAR with a concrete witness.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CegarFinding {
    /// Built-in Maple SAST `rule_id` (`22..=31`).
    pub rule_id: u32,
    /// Exact UTF-8 byte span `(start, end)` of the violating operation.
    pub span: (u32, u32),
    /// Concrete counterexample witness proving reachability and invariant violation.
    pub witness: String,
    /// Full diagnostic message including the counterexample witness.
    pub message: String,
}

// -----------------------------------------------------------------------------
// Theory 1: Exact Numeric Types, i128 Intervals & Difference-Bound Constraints
// -----------------------------------------------------------------------------

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum NumType {
    I8,
    U8,
    I16,
    U16,
    I32,
    U32,
    I64,
    U64,
    F32,
    F64,
}

impl NumType {
    const fn bounds(self) -> (i128, i128) {
        match self {
            Self::I8 => (i8::MIN as i128, i8::MAX as i128),
            Self::U8 => (0, u8::MAX as i128),
            Self::I16 => (i16::MIN as i128, i16::MAX as i128),
            Self::U16 => (0, u16::MAX as i128),
            Self::I32 => (i32::MIN as i128, i32::MAX as i128),
            Self::U32 => (0, u32::MAX as i128),
            Self::I64 => (i64::MIN as i128, i64::MAX as i128),
            Self::U64 => (0, u64::MAX as i128),
            // Use sentinel wide ranges for floating point to detect float->int narrowing
            Self::F32 => (-(1i128 << 100), 1i128 << 100),
            Self::F64 => (-(1i128 << 110), 1i128 << 110),
        }
    }

    const fn width_rank(self) -> u8 {
        match self {
            Self::I8 | Self::U8 => 8,
            Self::I16 | Self::U16 => 16,
            Self::I32 | Self::U32 => 32,
            Self::I64 | Self::U64 => 64,
            Self::F32 => 96,
            Self::F64 => 128,
        }
    }

    const fn is_float(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }

    const fn is_signed(self) -> bool {
        matches!(
            self,
            Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::F32 | Self::F64
        )
    }

    const fn label(self) -> &'static str {
        match self {
            Self::I8 => "i8",
            Self::U8 => "u8",
            Self::I16 => "i16",
            Self::U16 => "u16",
            Self::I32 => "i32",
            Self::U32 => "u32",
            Self::I64 => "i64",
            Self::U64 => "u64",
            Self::F32 => "f32",
            Self::F64 => "f64",
        }
    }

    fn parse(raw: &str, lang: &str) -> Option<Self> {
        let mut s = raw.trim();
        // Strip qualifiers, pointer/ref/array markers carefully:
        // pointers (`int *`) and arrays (`int[]`) are NOT scalar numeric types!
        if s.contains('*') || s.contains('[') || s.contains(']') || s.contains('<') {
            return None;
        }
        for q in [
            "const ",
            "static ",
            "volatile ",
            "register ",
            "final ",
            "readonly ",
            "public ",
            "private ",
            "protected ",
            "mut ",
        ] {
            while let Some(rest) = s.strip_prefix(q) {
                s = rest.trim();
            }
        }
        let lower = s.to_ascii_lowercase();
        let norm = lower.as_str();
        match norm {
            "sbyte" | "int8_t" | "i8" | "signed char" => Some(Self::I8),
            "byte" => {
                if lang == "java" {
                    Some(Self::I8)
                } else {
                    Some(Self::U8)
                }
            }
            "unsigned char" | "uint8_t" | "u8" => Some(Self::U8),
            "char" => {
                if matches!(lang, "java" | "csharp") {
                    Some(Self::U16)
                } else {
                    Some(Self::I8)
                }
            }
            "short" | "short int" | "signed short" | "int16_t" | "int16" | "i16" => Some(Self::I16),
            "ushort" | "unsigned short" | "uint16_t" | "uint16" | "u16" | "wchar_t" => {
                Some(Self::U16)
            }
            "int" | "signed" | "signed int" | "int32_t" | "int32" | "integer" | "i32" => {
                Some(Self::I32)
            }
            "uint" | "unsigned" | "unsigned int" | "uint32_t" | "uint32" | "u32" => Some(Self::U32),
            "long" | "long int" | "long long" | "long long int" | "signed long" | "int64_t"
            | "int64" | "i64" | "ssize_t" | "intptr_t" => Some(Self::I64),
            "ulong" | "unsigned long" | "unsigned long long" | "uint64_t" | "uint64" | "u64"
            | "size_t" | "usize" | "uintptr_t" => Some(Self::U64),
            "float" | "single" | "f32" => Some(Self::F32),
            "double" | "f64" => Some(Self::F64),
            _ => None,
        }
    }
}

/// Exact integer interval in `i128` plus provenance flags.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct IntInterval {
    lo: i128,
    hi: i128,
    non_zero: bool,
    /// Value originates from untrusted/external I/O, random input, or explicit boundary constant (`MAX_VALUE`/`MIN_VALUE`).
    risky: bool,
    /// True specifically when initialized from an untrusted/external runtime source.
    external: bool,
    /// True when the upper/lower bound is a definite concrete loop range (e.g. `for i = 0..=10`).
    loop_bounded: bool,
    ty: Option<NumType>,
}

impl IntInterval {
    const fn exact(v: i128, ty: Option<NumType>) -> Self {
        Self {
            lo: v,
            hi: v,
            non_zero: v != 0,
            risky: false,
            external: false,
            loop_bounded: false,
            ty,
        }
    }

    const fn boundary(v: i128, ty: Option<NumType>) -> Self {
        Self {
            lo: v,
            hi: v,
            non_zero: v != 0,
            risky: true,
            external: false,
            loop_bounded: false,
            ty,
        }
    }

    const fn external_of(ty: NumType) -> Self {
        let (lo, hi) = ty.bounds();
        Self {
            lo,
            hi,
            non_zero: false,
            risky: true,
            external: true,
            loop_bounded: false,
            ty: Some(ty),
        }
    }

    const fn unknown(ty: Option<NumType>) -> Self {
        let (lo, hi) = match ty {
            Some(t) => t.bounds(),
            None => (i64::MIN as i128, i64::MAX as i128),
        };
        Self {
            lo,
            hi,
            non_zero: false,
            risky: false,
            external: false,
            loop_bounded: false,
            ty,
        }
    }

    const fn is_empty(self) -> bool {
        self.lo > self.hi
    }

    const fn as_const(self) -> Option<i128> {
        if self.lo == self.hi {
            Some(self.lo)
        } else {
            None
        }
    }

    const fn contains_zero(self) -> bool {
        !self.non_zero && self.lo <= 0 && self.hi >= 0
    }

    fn join(self, other: Self) -> Self {
        if self.is_empty() {
            return other;
        }
        if other.is_empty() {
            return self;
        }
        let lo = self.lo.min(other.lo);
        let hi = self.hi.max(other.hi);
        Self {
            lo,
            hi,
            non_zero: (self.non_zero && other.non_zero) || lo > 0 || hi < 0,
            risky: self.risky || other.risky,
            external: self.external || other.external,
            loop_bounded: self.loop_bounded || other.loop_bounded,
            ty: self.ty.or(other.ty),
        }
    }

    fn add(self, other: Self) -> Self {
        let lo = self.lo.saturating_add(other.lo);
        let hi = self.hi.saturating_add(other.hi);
        Self {
            lo,
            hi,
            non_zero: lo > 0 || hi < 0,
            risky: self.risky || other.risky,
            external: self.external || other.external,
            loop_bounded: self.loop_bounded || other.loop_bounded,
            ty: wider_type(self.ty, other.ty),
        }
    }

    fn sub(self, other: Self) -> Self {
        let lo = self.lo.saturating_sub(other.hi);
        let hi = self.hi.saturating_sub(other.lo);
        Self {
            lo,
            hi,
            non_zero: lo > 0 || hi < 0,
            risky: self.risky || other.risky,
            external: self.external || other.external,
            loop_bounded: self.loop_bounded || other.loop_bounded,
            ty: wider_type(self.ty, other.ty),
        }
    }

    fn mul(self, other: Self) -> Self {
        let p1 = self.lo.saturating_mul(other.lo);
        let p2 = self.lo.saturating_mul(other.hi);
        let p3 = self.hi.saturating_mul(other.lo);
        let p4 = self.hi.saturating_mul(other.hi);
        let lo = p1.min(p2).min(p3).min(p4);
        let hi = p1.max(p2).max(p3).max(p4);
        Self {
            lo,
            hi,
            non_zero: (self.non_zero && other.non_zero) || lo > 0 || hi < 0,
            risky: self.risky || other.risky,
            external: self.external || other.external,
            loop_bounded: self.loop_bounded || other.loop_bounded,
            ty: wider_type(self.ty, other.ty),
        }
    }

    fn square(self) -> Self {
        let p1 = self.lo.saturating_mul(self.lo);
        let p2 = self.hi.saturating_mul(self.hi);
        let hi = p1.max(p2);
        let lo = if self.lo <= 0 && self.hi >= 0 {
            0
        } else {
            p1.min(p2)
        };
        Self {
            lo,
            hi,
            non_zero: self.non_zero || lo > 0,
            risky: self.risky,
            external: self.external,
            loop_bounded: self.loop_bounded,
            ty: self.ty,
        }
    }

    fn div(self, other: Self) -> Self {
        if let Some(d) = other.as_const()
            && d != 0
        {
            let a = self.lo / d;
            let b = self.hi / d;
            let lo = a.min(b);
            let hi = a.max(b);
            return Self {
                lo,
                hi,
                non_zero: lo > 0 || hi < 0,
                risky: self.risky || other.risky,
                external: self.external || other.external,
                loop_bounded: self.loop_bounded || other.loop_bounded,
                ty: wider_type(self.ty, other.ty),
            };
        }
        let max_abs = self.lo.saturating_abs().max(self.hi.saturating_abs());
        Self {
            lo: -max_abs,
            hi: max_abs,
            non_zero: false,
            risky: self.risky || other.risky,
            external: self.external || other.external,
            loop_bounded: false,
            ty: wider_type(self.ty, other.ty),
        }
    }

    fn rem(self, other: Self) -> Self {
        if let Some(d) = other.as_const()
            && d != 0
        {
            let ad = d.saturating_abs() - 1;
            let lo = if self.lo >= 0 { 0 } else { -ad };
            let hi = if self.hi <= 0 { 0 } else { ad };
            return Self {
                lo,
                hi,
                non_zero: false,
                risky: self.risky || other.risky,
                external: self.external || other.external,
                loop_bounded: self.loop_bounded || other.loop_bounded,
                ty: wider_type(self.ty, other.ty),
            };
        }
        Self::unknown(wider_type(self.ty, other.ty))
    }

    fn neg(self) -> Self {
        let lo = self.hi.saturating_neg();
        let hi = self.lo.saturating_neg();
        Self {
            lo,
            hi,
            non_zero: self.non_zero || lo > 0 || hi < 0,
            risky: self.risky,
            external: self.external,
            loop_bounded: self.loop_bounded,
            ty: self.ty,
        }
    }
}

fn wider_type(a: Option<NumType>, b: Option<NumType>) -> Option<NumType> {
    match (a, b) {
        (Some(x), Some(y)) => {
            if x.width_rank() >= y.width_rank() {
                Some(x)
            } else {
                Some(y)
            }
        }
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

/// Standard C99 §6.3.1.1 / C++ [conv.prom] / JLS §5.6.2 / C# §12.4.7 integer promotion:
/// binary arithmetic on sub-32-bit integer operands promotes to 32-bit signed `int` (`I32`).
fn promote_arith_type(ty: Option<NumType>) -> Option<NumType> {
    match ty {
        Some(NumType::I8 | NumType::U8 | NumType::I16 | NumType::U16) => Some(NumType::I32),
        other => other,
    }
}

// -----------------------------------------------------------------------------
// Theory 2: Path-Sensitive Ownership & Null Automaton
// -----------------------------------------------------------------------------

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum AllocOrigin {
    Unknown,
    Stack,
    HeapMalloc,
    HeapNew,
    HeapNewArray,
    Null,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum PtrStatus {
    Unknown,
    Live,
    Freed,
    Null,
    MaybeNull,
    Uninit,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct PtrVal {
    origin: AllocOrigin,
    status: PtrStatus,
    cap: Option<IntInterval>,
    cap_var: Option<String>,
    /// Element width in bytes (`1` for char/byte/malloc bytes, `4` for int/wchar_t, `8` for int64/ptr).
    elem_bytes: i128,
    /// Known initialized string/element length inside this buffer (for `strcpy`/`strcat`/`memset` bounds).
    content_len: Option<IntInterval>,
    /// Symbolic pointer offset from the start of the allocation (`buf - 8` -> `[-8, -8]`).
    ptr_offset: IntInterval,
    alloc_span: (u32, u32),
    freed_span: (u32, u32),
}

impl Default for PtrVal {
    fn default() -> Self {
        Self {
            origin: AllocOrigin::Unknown,
            status: PtrStatus::Unknown,
            cap: None,
            cap_var: None,
            elem_bytes: 1,
            content_len: None,
            ptr_offset: IntInterval::exact(0, Some(NumType::I64)),
            alloc_span: (0, 0),
            freed_span: (0, 0),
        }
    }
}

impl PtrVal {
    fn join(&self, other: &Self) -> Self {
        let origin = if self.origin == other.origin {
            self.origin
        } else if self.origin == AllocOrigin::Null {
            other.origin
        } else if other.origin == AllocOrigin::Null {
            self.origin
        } else {
            AllocOrigin::Unknown
        };
        let status = match (self.status, other.status) {
            (a, b) if a == b => a,
            (PtrStatus::Freed, _) | (_, PtrStatus::Freed) => PtrStatus::Freed,
            (PtrStatus::Null, PtrStatus::Live)
            | (PtrStatus::Live, PtrStatus::Null)
            | (PtrStatus::MaybeNull, _)
            | (_, PtrStatus::MaybeNull) => PtrStatus::MaybeNull,
            (PtrStatus::Live, PtrStatus::Unknown) | (PtrStatus::Unknown, PtrStatus::Live) => {
                PtrStatus::Live
            }
            _ => PtrStatus::Unknown,
        };
        let cap = match (self.cap, other.cap) {
            (Some(a), Some(b)) => Some(a.join(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        };
        let cap_var = if self.cap_var == other.cap_var {
            self.cap_var.clone()
        } else {
            None
        };
        let content_len = match (self.content_len, other.content_len) {
            (Some(a), Some(b)) => Some(a.join(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        };
        Self {
            origin,
            status,
            cap,
            cap_var,
            elem_bytes: self.elem_bytes.max(other.elem_bytes),
            content_len,
            ptr_offset: self.ptr_offset.join(other.ptr_offset),
            alloc_span: if self.alloc_span != (0, 0) {
                self.alloc_span
            } else {
                other.alloc_span
            },
            freed_span: if self.freed_span != (0, 0) {
                self.freed_span
            } else {
                other.freed_span
            },
        }
    }
}

#[derive(Clone, Debug)]
struct VarState {
    num: IntInterval,
    ptr: PtrVal,
    bool_val: Option<bool>,
    is_array_or_buf: bool,
    is_string: bool,
}

impl Default for VarState {
    fn default() -> Self {
        Self {
            num: IntInterval::unknown(None),
            ptr: PtrVal::default(),
            bool_val: None,
            is_array_or_buf: false,
            is_string: false,
        }
    }
}

impl VarState {
    fn join(&self, other: &Self) -> Self {
        Self {
            num: self.num.join(other.num),
            ptr: self.ptr.join(&other.ptr),
            bool_val: if self.bool_val == other.bool_val {
                self.bool_val
            } else {
                None
            },
            is_array_or_buf: self.is_array_or_buf || other.is_array_or_buf,
            is_string: self.is_string || other.is_string,
        }
    }
}

/// Difference-bound constraint: `lhs - rhs <= k`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct DiffBound {
    lhs: String,
    rhs: String,
    k: i128,
}

#[derive(Clone, Debug, Default)]
struct PathState {
    vars: HashMap<String, VarState>,
    diffs: Vec<DiffBound>,
    unreachable: bool,
}

impl PathState {
    fn add_diff(&mut self, lhs: &str, rhs: &str, k: i128) {
        if lhs == rhs {
            if k < 0 {
                self.unreachable = true;
            }
            return;
        }
        // Check direct contradiction: rhs - lhs <= k2 with k + k2 < 0
        for d in &self.diffs {
            if d.lhs == rhs && d.rhs == lhs && d.k.saturating_add(k) < 0 {
                self.unreachable = true;
                return;
            }
        }
        for d in &mut self.diffs {
            if d.lhs == lhs && d.rhs == rhs {
                d.k = d.k.min(k);
                return;
            }
        }
        if self.diffs.len() < 64 {
            self.diffs.push(DiffBound {
                lhs: lhs.to_string(),
                rhs: rhs.to_string(),
                k,
            });
        }
    }

    fn kill_var_diffs(&mut self, name: &str) {
        self.diffs.retain(|d| d.lhs != name && d.rhs != name);
    }

    /// Returns `true` if the difference-bound graph proves `lhs - rhs <= limit`
    /// directly or via 1-hop transitivity (`lhs - mid <= k1` and `mid - rhs <= k2`).
    fn proves_diff_le(&self, lhs: &str, rhs: &str, limit: i128) -> bool {
        if lhs == rhs {
            return 0 <= limit;
        }
        for d in &self.diffs {
            if d.lhs == lhs && d.rhs == rhs && d.k <= limit {
                return true;
            }
        }
        for d1 in &self.diffs {
            if d1.lhs == lhs {
                for d2 in &self.diffs {
                    if d2.lhs == d1.rhs && d2.rhs == rhs && d1.k.saturating_add(d2.k) <= limit {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn join(&self, other: &Self) -> Self {
        if self.unreachable {
            return other.clone();
        }
        if other.unreachable {
            return self.clone();
        }
        let mut vars = HashMap::with_capacity(self.vars.len().max(other.vars.len()));
        for (k, v) in &self.vars {
            if let Some(ov) = other.vars.get(k) {
                vars.insert(k.clone(), v.join(ov));
            } else {
                vars.insert(k.clone(), v.clone());
            }
        }
        for (k, ov) in &other.vars {
            if !vars.contains_key(k) {
                vars.insert(k.clone(), ov.clone());
            }
        }
        // Keep only difference bounds holding on BOTH paths
        let mut diffs = Vec::new();
        for d1 in &self.diffs {
            for d2 in &other.diffs {
                if d1.lhs == d2.lhs && d1.rhs == d2.rhs {
                    diffs.push(DiffBound {
                        lhs: d1.lhs.clone(),
                        rhs: d1.rhs.clone(),
                        k: d1.k.max(d2.k),
                    });
                }
            }
        }
        Self {
            vars,
            diffs,
            unreachable: false,
        }
    }
}

// -----------------------------------------------------------------------------
// File-Level Context (Constants, Pure Helpers, Same-File Functions)
// -----------------------------------------------------------------------------

#[derive(Clone, Debug)]
enum HelperConst {
    Bool(bool),
    Int(i128),
}

struct FileContext<'a> {
    lang: &'static str,
    const_ints: HashMap<String, i128>,
    const_bools: HashMap<String, bool>,
    helper_consts: HashMap<String, HelperConst>,
    fns: HashMap<String, &'a HirFn>,
    class_fields: HashMap<String, Vec<&'a HirField>>,
}

impl<'a> FileContext<'a> {
    fn build(hir: &'a HirFile) -> Self {
        let mut ctx = Self {
            lang: hir.language,
            const_ints: HashMap::new(),
            const_bools: HashMap::new(),
            helper_consts: HashMap::new(),
            fns: HashMap::new(),
            class_fields: HashMap::new(),
        };

        for (name, lit) in &hir.consts {
            match lit {
                HirLiteral::Int(v) => {
                    ctx.const_ints.insert(name.clone(), *v as i128);
                }
                HirLiteral::Bool(b) => {
                    ctx.const_bools.insert(name.clone(), *b);
                }
                _ => {}
            }
        }

        // Scan top-level constant declarations
        for st in &hir.top_stmts {
            if let HirStmt::VarDecl {
                target: HirTarget::Ident(name),
                init: Some(expr),
                ..
            } = st
            {
                if let Some(b) = eval_static_bool(expr, &ctx.const_ints, &ctx.const_bools) {
                    ctx.const_bools.insert(name.clone(), b);
                } else if let Some(v) = eval_static_int(expr, &ctx.const_ints) {
                    ctx.const_ints.insert(name.clone(), v);
                }
            }
        }

        for f in &hir.functions {
            ctx.register_fn(f);
        }
        for cls in &hir.classes {
            ctx.register_class(cls);
        }

        ctx
    }

    fn register_class(&mut self, cls: &'a HirClass) {
        let mut fvec = Vec::with_capacity(cls.fields.len());
        for fld in &cls.fields {
            fvec.push(fld);
            if fld.is_const
                && let Some(init) = &fld.init
            {
                if let Some(b) = eval_static_bool(init, &self.const_ints, &self.const_bools) {
                    self.const_bools.insert(fld.name.clone(), b);
                } else if let Some(v) = eval_static_int(init, &self.const_ints) {
                    self.const_ints.insert(fld.name.clone(), v);
                }
            }
        }
        self.class_fields.insert(cls.name.clone(), fvec);
        for m in &cls.methods {
            self.register_fn(m);
        }
    }

    fn register_fn(&mut self, f: &'a HirFn) {
        self.fns.insert(f.name.clone(), f);
        if f.params.is_empty()
            && let Some(hc) = detect_const_return_helper(f, &self.const_ints, &self.const_bools)
        {
            self.helper_consts.insert(f.name.clone(), hc);
        }
    }
}

fn eval_static_int(expr: &HirExpr, const_ints: &HashMap<String, i128>) -> Option<i128> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Int(v),
            ..
        } => Some(*v as i128),
        HirExpr::Ident { name, .. } => const_ints
            .get(name)
            .copied()
            .or_else(|| named_num_const(name)),
        HirExpr::Field { base, field, .. } => {
            if let HirExpr::Ident { name, .. } = base.as_ref() {
                let qual = format!("{name}.{field}");
                named_num_const(&qual).or_else(|| const_ints.get(field).copied())
            } else {
                named_num_const(field)
            }
        }
        HirExpr::Unary {
            op: UnaryOp::Neg,
            operand,
            ..
        } => eval_static_int(operand, const_ints).map(|v| v.saturating_neg()),
        HirExpr::Unary {
            op: UnaryOp::Plus,
            operand,
            ..
        } => eval_static_int(operand, const_ints),
        HirExpr::Cast { expr, .. } => eval_static_int(expr, const_ints),
        HirExpr::Binary {
            op, left, right, ..
        } => {
            let l = eval_static_int(left, const_ints)?;
            let r = eval_static_int(right, const_ints)?;
            match op {
                BinOp::Add => Some(l.saturating_add(r)),
                BinOp::Sub => Some(l.saturating_sub(r)),
                BinOp::Mul => Some(l.saturating_mul(r)),
                BinOp::Div if r != 0 => Some(l / r),
                BinOp::Mod if r != 0 => Some(l % r),
                BinOp::Shl if (0..64).contains(&r) => Some(l.saturating_mul(1i128 << (r as u32))),
                BinOp::Shr if (0..64).contains(&r) => Some(l >> (r as u32)),
                _ => None,
            }
        }
        _ => None,
    }
}

fn eval_static_bool(
    expr: &HirExpr,
    const_ints: &HashMap<String, i128>,
    const_bools: &HashMap<String, bool>,
) -> Option<bool> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Bool(b),
            ..
        } => Some(*b),
        HirExpr::Ident { name, .. } => const_bools.get(name).copied(),
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => eval_static_bool(operand, const_ints, const_bools).map(|b| !b),
        HirExpr::Binary {
            op, left, right, ..
        } => {
            if let (Some(l), Some(r)) = (
                eval_static_int(left, const_ints),
                eval_static_int(right, const_ints),
            ) {
                return match op {
                    BinOp::Eq => Some(l == r),
                    BinOp::Ne => Some(l != r),
                    BinOp::Lt => Some(l < r),
                    BinOp::Le => Some(l <= r),
                    BinOp::Gt => Some(l > r),
                    BinOp::Ge => Some(l >= r),
                    _ => None,
                };
            }
            if let (Some(l), Some(r)) = (
                eval_static_bool(left, const_ints, const_bools),
                eval_static_bool(right, const_ints, const_bools),
            ) {
                return match op {
                    BinOp::And => Some(l && r),
                    BinOp::Or => Some(l || r),
                    BinOp::Eq => Some(l == r),
                    BinOp::Ne => Some(l != r),
                    _ => None,
                };
            }
            None
        }
        _ => None,
    }
}

fn detect_const_return_helper(
    f: &HirFn,
    const_ints: &HashMap<String, i128>,
    const_bools: &HashMap<String, bool>,
) -> Option<HelperConst> {
    if f.body.len() != 1 {
        return None;
    }
    if let HirStmt::Return {
        value: Some(expr), ..
    } = &f.body[0]
    {
        if let Some(b) = eval_static_bool(expr, const_ints, const_bools) {
            return Some(HelperConst::Bool(b));
        }
        if let Some(v) = eval_static_int(expr, const_ints) {
            return Some(HelperConst::Int(v));
        }
    }
    None
}

fn named_num_const(name: &str) -> Option<i128> {
    let norm = name.trim();
    match norm {
        "CHAR_MAX" | "SCHAR_MAX" | "INT8_MAX" | "Byte.MAX_VALUE" | "sbyte.MaxValue"
        | "SByte.MaxValue" | "i8::MAX" => Some(i8::MAX as i128),
        "CHAR_MIN" | "SCHAR_MIN" | "INT8_MIN" | "Byte.MIN_VALUE" | "sbyte.MinValue"
        | "SByte.MinValue" | "i8::MIN" => Some(i8::MIN as i128),
        "UCHAR_MAX" | "UINT8_MAX" | "byte.MaxValue" | "Byte.MaxValue" | "u8::MAX" => {
            Some(u8::MAX as i128)
        }
        "byte.MinValue" | "Byte.MinValue" | "u8::MIN" => Some(0),
        "SHRT_MAX" | "INT16_MAX" | "Short.MAX_VALUE" | "short.MaxValue" | "Int16.MaxValue"
        | "i16::MAX" => Some(i16::MAX as i128),
        "SHRT_MIN" | "INT16_MIN" | "Short.MIN_VALUE" | "short.MinValue" | "Int16.MinValue"
        | "i16::MIN" => Some(i16::MIN as i128),
        "USHRT_MAX"
        | "UINT16_MAX"
        | "Character.MAX_VALUE"
        | "ushort.MaxValue"
        | "UInt16.MaxValue"
        | "char.MaxValue"
        | "u16::MAX" => Some(u16::MAX as i128),
        "Character.MIN_VALUE"
        | "ushort.MinValue"
        | "UInt16.MinValue"
        | "char.MinValue"
        | "u16::MIN" => Some(0),
        "INT_MAX" | "INT32_MAX" | "Integer.MAX_VALUE" | "int.MaxValue" | "Int32.MaxValue"
        | "i32::MAX" => Some(i32::MAX as i128),
        "INT_MIN" | "INT32_MIN" | "Integer.MIN_VALUE" | "int.MinValue" | "Int32.MinValue"
        | "i32::MIN" => Some(i32::MIN as i128),
        "UINT_MAX" | "UINT32_MAX" | "uint.MaxValue" | "UInt32.MaxValue" | "u32::MAX" => {
            Some(u32::MAX as i128)
        }
        "uint.MinValue" | "UInt32.MinValue" | "u32::MIN" => Some(0),
        "LLONG_MAX" | "LONG_MAX" | "INT64_MAX" | "Long.MAX_VALUE" | "long.MaxValue"
        | "Int64.MaxValue" | "i64::MAX" => Some(i64::MAX as i128),
        "LLONG_MIN" | "LONG_MIN" | "INT64_MIN" | "Long.MIN_VALUE" | "long.MinValue"
        | "Int64.MinValue" | "i64::MIN" => Some(i64::MIN as i128),
        "ULLONG_MAX" | "ULONG_MAX" | "UINT64_MAX" | "SIZE_MAX" | "ulong.MaxValue"
        | "UInt64.MaxValue" | "u64::MAX" => Some(u64::MAX as i128),
        "ulong.MinValue" | "UInt64.MinValue" | "u64::MIN" => Some(0),
        "Float.MAX_VALUE" | "float.MaxValue" | "Single.MaxValue" | "FLT_MAX" => Some(1i128 << 100),
        "Float.MIN_VALUE" | "float.MinValue" | "Single.MinValue" => Some(-(1i128 << 100)),
        "Double.MAX_VALUE" | "double.MaxValue" | "Double.MaxValue" | "DBL_MAX" => {
            Some(1i128 << 110)
        }
        "Double.MIN_VALUE" | "double.MinValue" | "Double.MinValue" => Some(-(1i128 << 110)),
        _ => None,
    }
}

fn named_const_type(name: &str) -> Option<NumType> {
    let norm = name.trim();
    match norm {
        "CHAR_MAX" | "CHAR_MIN" | "SCHAR_MAX" | "SCHAR_MIN" | "INT8_MAX" | "INT8_MIN"
        | "Byte.MAX_VALUE" | "Byte.MIN_VALUE" | "sbyte.MaxValue" | "sbyte.MinValue"
        | "SByte.MaxValue" | "SByte.MinValue" | "i8::MAX" | "i8::MIN" => Some(NumType::I8),
        "UCHAR_MAX" | "UINT8_MAX" | "byte.MaxValue" | "byte.MinValue" | "Byte.MaxValue"
        | "Byte.MinValue" | "u8::MAX" | "u8::MIN" => Some(NumType::U8),
        "SHRT_MAX" | "SHRT_MIN" | "INT16_MAX" | "INT16_MIN" | "Short.MAX_VALUE"
        | "Short.MIN_VALUE" | "short.MaxValue" | "short.MinValue" | "Int16.MaxValue"
        | "Int16.MinValue" | "i16::MAX" | "i16::MIN" => Some(NumType::I16),
        "USHRT_MAX"
        | "UINT16_MAX"
        | "Character.MAX_VALUE"
        | "Character.MIN_VALUE"
        | "ushort.MaxValue"
        | "ushort.MinValue"
        | "UInt16.MaxValue"
        | "UInt16.MinValue"
        | "char.MaxValue"
        | "char.MinValue"
        | "u16::MAX"
        | "u16::MIN" => Some(NumType::U16),
        "INT_MAX" | "INT_MIN" | "INT32_MAX" | "INT32_MIN" | "Integer.MAX_VALUE"
        | "Integer.MIN_VALUE" | "int.MaxValue" | "int.MinValue" | "Int32.MaxValue"
        | "Int32.MinValue" | "i32::MAX" | "i32::MIN" => Some(NumType::I32),
        "UINT_MAX" | "UINT32_MAX" | "uint.MaxValue" | "uint.MinValue" | "UInt32.MaxValue"
        | "UInt32.MinValue" | "u32::MAX" | "u32::MIN" => Some(NumType::U32),
        "LLONG_MAX" | "LLONG_MIN" | "LONG_MAX" | "LONG_MIN" | "INT64_MAX" | "INT64_MIN"
        | "Long.MAX_VALUE" | "Long.MIN_VALUE" | "long.MaxValue" | "long.MinValue"
        | "Int64.MaxValue" | "Int64.MinValue" | "i64::MAX" | "i64::MIN" => Some(NumType::I64),
        "ULLONG_MAX" | "ULONG_MAX" | "UINT64_MAX" | "SIZE_MAX" | "ulong.MaxValue"
        | "ulong.MinValue" | "UInt64.MaxValue" | "UInt64.MinValue" | "u64::MAX" | "u64::MIN" => {
            Some(NumType::U64)
        }
        "Float.MAX_VALUE" | "Float.MIN_VALUE" | "float.MaxValue" | "float.MinValue"
        | "Single.MaxValue" | "Single.MinValue" | "FLT_MAX" => Some(NumType::F32),
        "Double.MAX_VALUE" | "Double.MIN_VALUE" | "double.MaxValue" | "double.MinValue"
        | "Double.MaxValue" | "Double.MinValue" | "DBL_MAX" => Some(NumType::F64),
        _ => None,
    }
}

fn is_boundary_const_name(name: &str) -> bool {
    let norm = name.trim();
    norm.ends_with("MAX")
        || norm.ends_with("MIN")
        || norm.ends_with("MAX_VALUE")
        || norm.ends_with("MIN_VALUE")
        || norm.ends_with("MaxValue")
        || norm.ends_with("MinValue")
}

// -----------------------------------------------------------------------------
// Public Entrypoint
// -----------------------------------------------------------------------------

/// Runs Maple-CEGAR's path-sensitive Interval + Difference-Bound + Ownership
/// Witness Prover across every function and method in `hir`.
pub fn prove_hir_cegar(hir: &HirFile) -> Vec<CegarFinding> {
    // Only run numeric/pointer memory theories on imperative languages where
    // typed arithmetic / pointers / arrays / null derefs are meaningful.
    if !matches!(
        hir.language,
        "c" | "cpp"
            | "java"
            | "csharp"
            | "go"
            | "rust"
            | "python"
            | "javascript"
            | "typescript"
            | "php"
            | "php_only"
    ) {
        return Vec::new();
    }

    let ctx = FileContext::build(hir);
    let mut findings = Vec::new();
    let mut seen: HashSet<(u32, u32, u32)> = HashSet::new();

    for f in &hir.functions {
        if f.is_test || f.name == "main" && ctx.fns.len() > 1 {
            continue;
        }
        analyze_fn(&ctx, f, None, &mut findings, &mut seen);
    }
    for cls in &hir.classes {
        for m in &cls.methods {
            if m.is_test || m.name == "main" {
                continue;
            }
            analyze_fn(&ctx, m, Some(cls.name.as_str()), &mut findings, &mut seen);
        }
    }

    findings
}

fn analyze_fn(
    ctx: &FileContext<'_>,
    f: &HirFn,
    class_name: Option<&str>,
    out: &mut Vec<CegarFinding>,
    seen: &mut HashSet<(u32, u32, u32)>,
) {
    let mut state = PathState::default();

    // Seed file/class constants into initial state
    for (k, v) in &ctx.const_ints {
        state.vars.insert(
            k.clone(),
            VarState {
                num: IntInterval::exact(*v, None),
                ..Default::default()
            },
        );
    }
    for (k, b) in &ctx.const_bools {
        state.vars.insert(
            k.clone(),
            VarState {
                bool_val: Some(*b),
                ..Default::default()
            },
        );
    }
    if let Some(cname) = class_name
        && let Some(fields) = ctx.class_fields.get(cname)
    {
        for fld in fields {
            let mut vs = VarState::default();
            if let Some(ty) = fld.ty.as_deref().and_then(|t| NumType::parse(t, ctx.lang)) {
                vs.num = IntInterval::unknown(Some(ty));
            }
            if let Some(init) = &fld.init {
                if let Some(b) = eval_static_bool(init, &ctx.const_ints, &ctx.const_bools) {
                    vs.bool_val = Some(b);
                } else if let Some(v) = eval_static_int(init, &ctx.const_ints) {
                    vs.num = IntInterval::exact(v, vs.num.ty);
                }
            }
            state.vars.insert(fld.name.clone(), vs);
        }
    }

    // Seed typed parameters (known type, non-risky unless external source assigns them)
    for param in &f.params {
        let mut vs = VarState::default();
        if let Some(ty_str) = param.ty.as_deref() {
            if let Some(nt) = NumType::parse(ty_str, ctx.lang) {
                vs.num = IntInterval::unknown(Some(nt));
            }
            if ty_str.contains('[') {
                vs.is_array_or_buf = true;
            }
        }
        state.vars.insert(param.name.clone(), vs);
    }

    let mut runner = CegarRunner {
        ctx,
        fn_name: &f.name,
        out,
        seen,
        budget: MAX_STMT_BUDGET,
        call_depth: 0,
        break_stack: Vec::new(),
    };
    runner.exec_block(&f.body, &mut state);
}

// -----------------------------------------------------------------------------
// Path-Sensitive Abstract Interpreter + Witness Synthesizer
// -----------------------------------------------------------------------------

struct CegarRunner<'a, 'b> {
    ctx: &'a FileContext<'a>,
    fn_name: &'a str,
    out: &'b mut Vec<CegarFinding>,
    seen: &'b mut HashSet<(u32, u32, u32)>,
    budget: usize,
    call_depth: usize,
    break_stack: Vec<Vec<PathState>>,
}

impl<'a, 'b> CegarRunner<'a, 'b> {
    fn emit(&mut self, rule_id: u32, span: Span, witness: String, summary: &str) {
        let key = (rule_id, span.start, span.end);
        if !self.seen.insert(key) {
            return;
        }
        let message = format!("{summary} [Maple-CEGAR witness: {witness}]");
        self.out.push(CegarFinding {
            rule_id,
            span: (span.start, span.end),
            witness,
            message,
        });
    }

    fn exec_block(&mut self, stmts: &[HirStmt], state: &mut PathState) {
        for st in stmts {
            if state.unreachable || self.budget == 0 {
                break;
            }
            self.budget -= 1;
            self.exec_stmt(st, state);
        }
    }

    fn exec_stmt(&mut self, st: &HirStmt, state: &mut PathState) {
        match st {
            HirStmt::VarDecl {
                target, ty, init, ..
            } => {
                let decl_num_ty = ty.as_deref().and_then(|t| NumType::parse(t, self.ctx.lang));
                let stack_buf_cap = ty.as_deref().and_then(parse_static_array_cap);
                let is_ptr_decl = ty.as_deref().is_some_and(|t| t.contains('*'));
                let is_arr_decl =
                    stack_buf_cap.is_some() || ty.as_deref().is_some_and(|t| t.contains('['));

                let mut vs = if let Some(expr) = init {
                    self.eval_expr(expr, state)
                } else {
                    let mut v = VarState::default();
                    if let Some(nt) = decl_num_ty {
                        v.num = IntInterval::unknown(Some(nt));
                    }
                    if is_ptr_decl {
                        v.ptr.status = PtrStatus::Uninit;
                    }
                    v
                };

                if let Some(nt) = decl_num_ty {
                    if let Some(init_expr) = init
                        && matches!(
                            init_expr,
                            HirExpr::Ident { .. }
                                | HirExpr::Field { .. }
                                | HirExpr::Binary { .. }
                                | HirExpr::Unary { .. }
                        )
                    {
                        self.check_narrowing(vs.num, nt, st.span());
                    }
                    vs.num.ty = Some(nt);
                    clamp_interval_to_type(&mut vs.num, nt);
                } else if ty.as_deref().is_some_and(|t| {
                    matches!(t.trim(), "String" | "string" | "str" | "std::string")
                }) {
                    vs.is_string = true;
                }
                if let Some(cap) = stack_buf_cap {
                    vs.ptr.origin = AllocOrigin::Stack;
                    vs.ptr.status = PtrStatus::Live;
                    vs.ptr.cap = Some(IntInterval::exact(cap, Some(NumType::U64)));
                    vs.ptr.elem_bytes = ty
                        .as_deref()
                        .map_or(1, |t| infer_elem_bytes(t, self.ctx.lang));
                    vs.is_array_or_buf = true;
                } else if is_arr_decl {
                    vs.ptr.elem_bytes = ty
                        .as_deref()
                        .map_or(1, |t| infer_elem_bytes(t, self.ctx.lang));
                    vs.is_array_or_buf = true;
                }

                self.bind_target(target, vs, AssignOp::Assign, st.span(), state);
            }

            HirStmt::Assign {
                target,
                op,
                value,
                span,
            } => {
                let rhs = self.eval_expr(value, state);
                if *op == AssignOp::Assign
                    && matches!(
                        value,
                        HirExpr::Ident { .. }
                            | HirExpr::Field { .. }
                            | HirExpr::Binary { .. }
                            | HirExpr::Unary { .. }
                    )
                    && let HirTarget::Ident(name) = target
                    && let Some(prev_ty) = state.vars.get(name).and_then(|p| p.num.ty)
                {
                    self.check_narrowing(rhs.num, prev_ty, *span);
                }
                self.bind_target(target, rhs, *op, *span, state);
            }

            HirStmt::Expr { expr, .. } => {
                let _ = self.eval_expr(expr, state);
            }

            HirStmt::Block { stmts, .. } => {
                self.exec_block(stmts, state);
            }

            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let cond_val = self.eval_bool(cond, state);
                if cond_val == Some(true) {
                    self.exec_block(then_body, state);
                    return;
                }
                if cond_val == Some(false) {
                    self.exec_block(else_body, state);
                    return;
                }

                let mut then_st = state.clone();
                self.refine_cond(cond, true, &mut then_st);
                let mut else_st = state.clone();
                self.refine_cond(cond, false, &mut else_st);

                if !then_st.unreachable {
                    self.exec_block(then_body, &mut then_st);
                }
                if !else_st.unreachable {
                    self.exec_block(else_body, &mut else_st);
                }
                *state = then_st.join(&else_st);
            }

            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                let scr_val = self.eval_expr(scrutinee, state);
                if let Some(k) = scr_val.num.as_const() {
                    let mut matched = false;
                    self.break_stack.push(Vec::new());
                    for arm in arms {
                        let hit = arm
                            .patterns
                            .iter()
                            .any(|p| self.eval_expr(p, state).num.as_const() == Some(k));
                        if hit {
                            matched = true;
                            self.exec_block(&arm.body, state);
                            if !arm.falls_through {
                                break;
                            }
                        }
                    }
                    if !matched && !default.is_empty() {
                        self.exec_block(default, state);
                    }
                    let breaks = self.break_stack.pop().unwrap_or_default();
                    for b in breaks {
                        *state = state.join(&b);
                    }
                    return;
                }

                let mut joined: Option<PathState> = None;
                let scr_ident = expr_ident_name(scrutinee);
                for arm in arms {
                    let mut arm_st = state.clone();
                    if let Some(ref name) = scr_ident
                        && arm.patterns.len() == 1
                        && let Some(pv) = self.eval_expr(&arm.patterns[0], state).num.as_const()
                    {
                        let entry = arm_st.vars.entry(name.clone()).or_default();
                        entry.num = IntInterval::exact(pv, entry.num.ty);
                    }
                    self.break_stack.push(Vec::new());
                    self.exec_block(&arm.body, &mut arm_st);
                    let breaks = self.break_stack.pop().unwrap_or_default();
                    for b in breaks {
                        arm_st = arm_st.join(&b);
                    }
                    joined = Some(match joined {
                        Some(acc) => acc.join(&arm_st),
                        None => arm_st,
                    });
                }
                if !default.is_empty() {
                    let mut def_st = state.clone();
                    self.break_stack.push(Vec::new());
                    self.exec_block(default, &mut def_st);
                    let breaks = self.break_stack.pop().unwrap_or_default();
                    for b in breaks {
                        def_st = def_st.join(&b);
                    }
                    joined = Some(match joined {
                        Some(acc) => acc.join(&def_st),
                        None => def_st,
                    });
                }
                if let Some(j) = joined {
                    *state = j;
                }
            }

            HirStmt::Loop {
                init,
                cond,
                update,
                iter_var,
                iter_expr,
                body,
                is_do_while,
                span,
            } => {
                // Exact C/C++/Java/C# `do { body } while (cond);` semantics:
                // body ALWAYS executes at least once before evaluating `cond`!
                if *is_do_while {
                    let mut body_st = state.clone();
                    self.break_stack.push(Vec::new());
                    self.exec_block(body, &mut body_st);
                    let breaks = self.break_stack.pop().unwrap_or_default();
                    let mut exit_st = body_st;
                    if let Some(c) = cond {
                        let cval = self.eval_bool(c, &mut exit_st);
                        if cval != Some(false) {
                            self.refine_cond(c, false, &mut exit_st);
                        }
                    }
                    for b in breaks {
                        exit_st = exit_st.join(&b);
                    }
                    *state = exit_st;
                    return;
                }

                if let Some(init_st) = init {
                    self.exec_stmt(init_st, state);
                }
                if let (Some(ivar), Some(iexpr)) = (iter_var, iter_expr) {
                    let _ = self.eval_expr(iexpr, state);
                    self.bind_target(ivar, VarState::default(), AssignOp::Assign, *span, state);
                }

                // Primitive E: Unbounded Loop Resource-Consumption Witness Prover (CWE-400 / CWE-606)
                if let Some(c) = cond {
                    self.check_unbounded_loop_bound(c, update.as_deref(), state, *span);
                }

                // Exact loop induction refinement for `for (i = start; i < bound; i++)`
                let mut body_st = state.clone();
                let cond_const_true = if let Some(c) = cond {
                    let cval = self.eval_bool(c, &mut body_st);
                    if cval == Some(false) {
                        return;
                    }
                    self.widen_for_loop_counter(c, update.as_deref(), &mut body_st);
                    self.refine_cond(c, true, &mut body_st);
                    cval == Some(true)
                } else {
                    true
                };
                self.break_stack.push(Vec::new());
                if !body_st.unreachable {
                    self.exec_block(body, &mut body_st);
                }
                let breaks = self.break_stack.pop().unwrap_or_default();

                // Post-loop state: `while(1)`/`loop` exits strictly via captured `break` states;
                // conditional loops exit via either condition-false or any captured `break`.
                let mut exit_st = if cond_const_true {
                    PathState {
                        unreachable: true,
                        ..Default::default()
                    }
                } else {
                    let mut e = state.join(&body_st);
                    if let Some(c) = cond {
                        self.refine_cond(c, false, &mut e);
                    }
                    e
                };
                for b in breaks {
                    exit_st = exit_st.join(&b);
                }
                *state = exit_st;
            }

            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                let mut try_st = state.clone();
                self.exec_block(body, &mut try_st);
                let mut merged = try_st;
                for c in catches {
                    let mut cst = state.clone();
                    self.exec_block(&c.body, &mut cst);
                    merged = merged.join(&cst);
                }
                if !finally.is_empty() {
                    self.exec_block(finally, &mut merged);
                }
                *state = merged;
            }

            HirStmt::Return { value, .. } | HirStmt::Throw { value, .. } => {
                if let Some(v) = value {
                    let _ = self.eval_expr(v, state);
                }
                state.unreachable = true;
            }

            HirStmt::Break { .. } => {
                if let Some(frame) = self.break_stack.last_mut() {
                    frame.push(state.clone());
                }
                state.unreachable = true;
            }

            HirStmt::Continue { .. } => {
                state.unreachable = true;
            }

            HirStmt::LocalFn(_) => {}
        }
    }

    fn widen_for_loop_counter(
        &self,
        cond: &HirExpr,
        update: Option<&HirStmt>,
        state: &mut PathState,
    ) {
        let Some(upd) = update else {
            return;
        };
        let (var_name, step_dir) = match upd {
            HirStmt::Assign {
                target: HirTarget::Ident(n),
                op: AssignOp::AddAssign,
                ..
            } => (n.as_str(), 1i128),
            HirStmt::Assign {
                target: HirTarget::Ident(n),
                op: AssignOp::SubAssign,
                ..
            } => (n.as_str(), -1i128),
            HirStmt::Expr {
                expr:
                    HirExpr::AssignExpr {
                        target: HirTarget::Ident(n),
                        op: AssignOp::AddAssign,
                        ..
                    },
                ..
            } => (n.as_str(), 1i128),
            HirStmt::Expr {
                expr:
                    HirExpr::AssignExpr {
                        target: HirTarget::Ident(n),
                        op: AssignOp::SubAssign,
                        ..
                    },
                ..
            } => (n.as_str(), -1i128),
            _ => return,
        };
        // Only widen if the counter appears in `cond`
        if !expr_mentions(cond, var_name) {
            return;
        }
        if let Some(vs) = state.vars.get_mut(var_name) {
            let (tmin, tmax) = vs
                .num
                .ty
                .map_or((i32::MIN as i128, i32::MAX as i128), NumType::bounds);
            if step_dir > 0 {
                vs.num.hi = tmax;
            } else {
                vs.num.lo = tmin;
            }
            vs.num.loop_bounded = true;
            vs.num.non_zero = vs.num.lo > 0 || vs.num.hi < 0;
        }
        state.kill_var_diffs(var_name);
    }

    fn bind_target(
        &mut self,
        target: &HirTarget,
        mut rhs: VarState,
        op: AssignOp,
        span: Span,
        state: &mut PathState,
    ) {
        match target {
            HirTarget::Ident(name) => {
                let prev = state.vars.get(name).cloned();
                if op != AssignOp::Assign
                    && let Some(p) = &prev
                {
                    let combined = match op {
                        AssignOp::AddAssign => {
                            let res = p.num.add(rhs.num);
                            self.check_int_overflow_underflow(
                                BinOp::Add,
                                p.num,
                                rhs.num,
                                res,
                                p.num.ty.or(rhs.num.ty),
                                span,
                            );
                            res
                        }
                        AssignOp::SubAssign => {
                            let res = p.num.sub(rhs.num);
                            self.check_int_overflow_underflow(
                                BinOp::Sub,
                                p.num,
                                rhs.num,
                                res,
                                p.num.ty.or(rhs.num.ty),
                                span,
                            );
                            res
                        }
                        AssignOp::MulAssign => {
                            let res = p.num.mul(rhs.num);
                            self.check_int_overflow_underflow(
                                BinOp::Mul,
                                p.num,
                                rhs.num,
                                res,
                                p.num.ty.or(rhs.num.ty),
                                span,
                            );
                            res
                        }
                        AssignOp::DivAssign => {
                            self.check_div_zero(rhs.num, span);
                            p.num.div(rhs.num)
                        }
                        AssignOp::ModAssign => {
                            self.check_div_zero(rhs.num, span);
                            p.num.rem(rhs.num)
                        }
                        _ => rhs.num,
                    };
                    rhs.num = combined;
                } else if let Some(p) = &prev
                    && let Some(prev_ty) = p.num.ty
                {
                    // Preserve declared scalar type across assignments and clamp to target domain
                    rhs.num.ty = Some(prev_ty);
                    clamp_interval_to_type(&mut rhs.num, prev_ty);
                }
                state.kill_var_diffs(name);
                state.vars.insert(name.clone(), rhs);
            }
            HirTarget::Index { base, index } => {
                self.check_index_bounds(base, index, true, span, state);
            }
            HirTarget::Field { base, .. } => {
                self.check_ptr_deref(base, span, state);
            }
            HirTarget::Destructure(items) => {
                for item in items {
                    self.bind_target(item, VarState::default(), AssignOp::Assign, span, state);
                }
            }
            HirTarget::Wildcard => {}
        }
    }

    fn eval_expr(&mut self, expr: &HirExpr, state: &mut PathState) -> VarState {
        match expr {
            HirExpr::Lit { value, .. } => {
                let mut vs = VarState::default();
                match value {
                    HirLiteral::Int(v) => {
                        vs.num = IntInterval::exact(*v as i128, None);
                    }
                    HirLiteral::Float(f) => {
                        let iv = if f.is_finite() {
                            (*f).clamp(i64::MIN as f64, i64::MAX as f64) as i128
                        } else {
                            1i128 << 100
                        };
                        vs.num = IntInterval::exact(iv, Some(NumType::F64));
                    }
                    HirLiteral::Bool(b) => {
                        vs.bool_val = Some(*b);
                        vs.num = IntInterval::exact(i128::from(*b), None);
                    }
                    HirLiteral::Null => {
                        vs.ptr.origin = AllocOrigin::Null;
                        vs.ptr.status = PtrStatus::Null;
                    }
                    HirLiteral::Str(s) => {
                        let slen = IntInterval::exact(s.len() as i128 + 1, Some(NumType::U64));
                        vs.ptr.origin = AllocOrigin::Stack;
                        vs.ptr.status = PtrStatus::Live;
                        vs.ptr.cap = Some(slen);
                        vs.ptr.content_len = Some(slen);
                        vs.is_string = true;
                    }
                    HirLiteral::Regex { .. } => {}
                }
                vs
            }

            HirExpr::Ident { name, .. } => {
                if let Some(vs) = state.vars.get(name) {
                    return vs.clone();
                }
                if name == "NULL" || name == "nullptr" || name == "null" || name == "None" {
                    let mut vs = VarState::default();
                    vs.ptr.origin = AllocOrigin::Null;
                    vs.ptr.status = PtrStatus::Null;
                    return vs;
                }
                if let Some(v) = named_num_const(name) {
                    let ty = named_const_type(name);
                    let num = if is_boundary_const_name(name) {
                        IntInterval::boundary(v, ty)
                    } else {
                        IntInterval::exact(v, ty)
                    };
                    return VarState {
                        num,
                        ..Default::default()
                    };
                }
                VarState::default()
            }

            HirExpr::Field {
                base,
                field,
                optional,
                span,
            } => {
                // Static numeric constants like `Integer.MAX_VALUE`, `Short.MIN_VALUE`, `int.MaxValue`
                if let HirExpr::Ident { name, .. } = base.as_ref() {
                    let qual = format!("{name}.{field}");
                    if let Some(v) = named_num_const(&qual) {
                        let ty = named_const_type(&qual);
                        let num = if is_boundary_const_name(&qual) {
                            IntInterval::boundary(v, ty)
                        } else {
                            IntInterval::exact(v, ty)
                        };
                        return VarState {
                            num,
                            ..Default::default()
                        };
                    }
                    // Array / buffer length property (`arr.length`, `arr.Length`, `buf.len`)
                    if matches!(field.as_str(), "length" | "Length" | "len" | "size")
                        && let Some(bvs) = state.vars.get(name)
                        && let Some(cap) = bvs.ptr.cap
                    {
                        return VarState {
                            num: cap,
                            ..Default::default()
                        };
                    }
                    // `this.field` / `self.field`
                    if matches!(name.as_str(), "this" | "self")
                        && let Some(fvs) = state.vars.get(field)
                    {
                        return fvs.clone();
                    }
                }
                if !*optional {
                    self.check_ptr_deref(base, *span, state);
                }
                VarState::default()
            }

            HirExpr::Deref { expr: inner, span } => {
                self.check_ptr_deref(inner, *span, state);
                VarState::default()
            }

            HirExpr::AddressOf { expr: inner, .. } => {
                let mut vs = VarState::default();
                vs.ptr.origin = AllocOrigin::Stack;
                vs.ptr.status = PtrStatus::Live;
                if let HirExpr::Ident { name, .. } = inner.as_ref()
                    && let Some(inner_vs) = state.vars.get(name)
                {
                    vs.ptr.cap = inner_vs.ptr.cap;
                }
                vs
            }

            HirExpr::Index {
                base,
                index,
                optional,
                span,
            } => {
                if !*optional {
                    self.check_index_bounds(base, index, false, *span, state);
                }
                VarState::default()
            }

            HirExpr::Unary { op, operand, span } => {
                let v = self.eval_expr(operand, state);
                let mut out = VarState::default();
                match op {
                    UnaryOp::Neg => {
                        out.num = v.num.neg();
                        // Negating MIN_VALUE overflows signed integer!
                        if let Some(nt) = v.num.ty
                            && nt.is_signed()
                            && !nt.is_float()
                            && v.num.risky
                        {
                            let (tmin, tmax) = nt.bounds();
                            if v.num.lo <= tmin && out.num.hi > tmax {
                                self.emit(
                                    31,
                                    *span,
                                    format!(
                                        "operand = {tmin} => -operand = {} > {}::MAX ({tmax})",
                                        out.num.hi,
                                        nt.label()
                                    ),
                                    "Signed integer overflow on unary negation.",
                                );
                            }
                        }
                    }
                    UnaryOp::Plus => out.num = v.num,
                    UnaryOp::Not => {
                        out.bool_val = v.bool_val.map(|b| !b);
                    }
                    UnaryOp::BitNot => {
                        out.num = IntInterval::unknown(v.num.ty);
                        out.num.risky = v.num.risky;
                        out.num.external = v.num.external;
                    }
                }
                out
            }

            HirExpr::Binary {
                op,
                left,
                right,
                span,
            } => {
                let lv = self.eval_expr(left, state);
                let rv = self.eval_expr(right, state);
                let mut out = VarState::default();
                let res_ty = promote_arith_type(wider_type(lv.num.ty, rv.num.ty));
                match op {
                    BinOp::Add => {
                        if lv.is_string || rv.is_string {
                            out.is_string = true;
                        } else if matches!(self.ctx.lang, "c" | "cpp")
                            && (lv.is_array_or_buf
                                || lv.ptr.origin != AllocOrigin::Unknown
                                || lv.ptr.cap.is_some())
                        {
                            // Primitive D: Symbolic pointer arithmetic (`ptr + k`)
                            out.ptr = lv.ptr;
                            out.ptr.ptr_offset = out.ptr.ptr_offset.add(rv.num);
                            out.is_array_or_buf = lv.is_array_or_buf;
                        } else {
                            out.num = lv.num.add(rv.num);
                            out.num.ty = res_ty;
                            self.check_int_overflow_underflow(
                                BinOp::Add,
                                lv.num,
                                rv.num,
                                out.num,
                                res_ty,
                                *span,
                            );
                        }
                    }
                    BinOp::Sub => {
                        if matches!(self.ctx.lang, "c" | "cpp")
                            && (lv.is_array_or_buf
                                || lv.ptr.origin != AllocOrigin::Unknown
                                || lv.ptr.cap.is_some())
                            && !(rv.is_array_or_buf || rv.ptr.origin != AllocOrigin::Unknown)
                        {
                            // Primitive D: Symbolic pointer subtraction (`ptr - k` -> negative offset!)
                            out.ptr = lv.ptr;
                            out.ptr.ptr_offset = out.ptr.ptr_offset.sub(rv.num);
                            out.is_array_or_buf = lv.is_array_or_buf;
                        } else {
                            out.num = lv.num.sub(rv.num);
                            out.num.ty = res_ty;
                            self.check_int_overflow_underflow(
                                BinOp::Sub,
                                lv.num,
                                rv.num,
                                out.num,
                                res_ty,
                                *span,
                            );
                        }
                    }
                    BinOp::Mul => {
                        // Exact squaring `x * x` produces non-negative tighter bounds
                        let same_var = expr_ident_name(left).is_some_and(|ln| {
                            expr_ident_name(right).as_deref() == Some(ln.as_str())
                        });
                        out.num = if same_var {
                            lv.num.square()
                        } else {
                            lv.num.mul(rv.num)
                        };
                        out.num.ty = res_ty;
                        self.check_int_overflow_underflow(
                            BinOp::Mul,
                            lv.num,
                            rv.num,
                            out.num,
                            res_ty,
                            *span,
                        );
                    }
                    BinOp::Div => {
                        self.check_div_zero(rv.num, *span);
                        out.num = lv.num.div(rv.num);
                    }
                    BinOp::Mod => {
                        self.check_div_zero(rv.num, *span);
                        out.num = lv.num.rem(rv.num);
                    }
                    BinOp::Eq
                    | BinOp::Ne
                    | BinOp::Lt
                    | BinOp::Le
                    | BinOp::Gt
                    | BinOp::Ge
                    | BinOp::And
                    | BinOp::Or => {
                        out.bool_val = self.eval_bool(expr, state);
                    }
                    _ => {
                        out.num = IntInterval::unknown(res_ty);
                        out.num.risky = lv.num.risky || rv.num.risky;
                        out.num.external = lv.num.external || rv.num.external;
                    }
                }
                out
            }

            HirExpr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => {
                if let Some(b) = self.eval_bool(cond, state) {
                    return if b {
                        self.eval_expr(then_expr, state)
                    } else {
                        self.eval_expr(else_expr, state)
                    };
                }
                let mut t_st = state.clone();
                self.refine_cond(cond, true, &mut t_st);
                let tv = self.eval_expr(then_expr, &mut t_st);
                let mut e_st = state.clone();
                self.refine_cond(cond, false, &mut e_st);
                let ev = self.eval_expr(else_expr, &mut e_st);
                tv.join(&ev)
            }

            HirExpr::Cast {
                expr: inner,
                ty,
                span,
            } => {
                let mut v = self.eval_expr(inner, state);
                if let Some(dst_ty) = NumType::parse(ty, self.ctx.lang) {
                    if matches!(
                        inner.as_ref(),
                        HirExpr::Ident { .. }
                            | HirExpr::Field { .. }
                            | HirExpr::Binary { .. }
                            | HirExpr::Unary { .. }
                    ) {
                        self.check_narrowing(v.num, dst_ty, *span);
                    }
                    v.num.ty = Some(dst_ty);
                    clamp_interval_to_type(&mut v.num, dst_ty);
                }
                v
            }

            HirExpr::Call {
                callee,
                args,
                is_new,
                span,
                ..
            } => self.eval_call(callee, args, *is_new, *span, state),

            HirExpr::AssignExpr {
                target,
                op,
                value,
                span,
            } => {
                let rhs = self.eval_expr(value, state);
                self.bind_target(target, rhs.clone(), *op, *span, state);
                rhs
            }

            HirExpr::List { elements, .. } => {
                for el in elements {
                    let _ = self.eval_expr(el, state);
                }
                let mut vs = VarState::default();
                vs.ptr.origin = AllocOrigin::Stack;
                vs.ptr.status = PtrStatus::Live;
                // In C/C++, `{0}` is an aggregate zero-initializer whose capacity comes from
                // the array declarator (`int buf[100] = {0}`), not a 1-element array.
                let is_c_zero_init = matches!(self.ctx.lang, "c" | "cpp")
                    && elements.len() == 1
                    && matches!(
                        elements[0],
                        HirExpr::Lit {
                            value: HirLiteral::Int(0),
                            ..
                        }
                    );
                if !is_c_zero_init {
                    vs.ptr.cap = Some(IntInterval::exact(
                        elements.len() as i128,
                        Some(NumType::U64),
                    ));
                }
                vs.is_array_or_buf = true;
                vs
            }

            HirExpr::Template { parts, .. } => {
                for p in parts {
                    if let ironoak_hir::HirTemplatePart::Expr(e) = p {
                        let _ = self.eval_expr(e, state);
                    }
                }
                VarState {
                    is_string: true,
                    ..Default::default()
                }
            }

            HirExpr::Map { entries, .. } => {
                for (k, v) in entries {
                    if let Some(ke) = k {
                        let _ = self.eval_expr(ke, state);
                    }
                    let _ = self.eval_expr(v, state);
                }
                VarState::default()
            }

            HirExpr::Closure { .. } | HirExpr::Raw { .. } => VarState::default(),
        }
    }

    fn eval_call(
        &mut self,
        callee: &HirExpr,
        args: &[ironoak_hir::HirArg],
        is_new: bool,
        span: Span,
        state: &mut PathState,
    ) -> VarState {
        let (qual_name, method_name) = callee_names(callee);

        // 1. Check same-file pure constant-return helper (`staticReturnsTrue()`, etc.)
        if args.is_empty()
            && let Some(hc) = self.ctx.helper_consts.get(method_name.as_str())
        {
            let mut vs = VarState::default();
            match hc {
                HelperConst::Bool(b) => vs.bool_val = Some(*b),
                HelperConst::Int(v) => vs.num = IntInterval::exact(*v, None),
            }
            return vs;
        }

        // 2. Check receiver deref on non-static method call (`obj.foo()`)
        if let HirExpr::Field { base, .. } = callee
            && let HirExpr::Ident { name, .. } = base.as_ref()
            && state.vars.contains_key(name)
        {
            self.check_ptr_deref(base, span, state);
        }

        // Evaluate arguments
        let mut arg_vals: Vec<VarState> = Vec::with_capacity(args.len());
        for a in args {
            arg_vals.push(self.eval_expr(&a.value, state));
        }

        // 3. C/C++ out-parameter mutations:
        //    - `fscanf`/`scanf`/`sscanf` populate `&var` with external numeric input.
        //    - Any other external call passed `&var` may mutate `var` (clearing stale NULL/Uninit state).
        if matches!(method_name.as_str(), "fscanf" | "scanf" | "sscanf") {
            for a in args {
                if let HirExpr::AddressOf { expr: inner, .. } = &a.value
                    && let HirExpr::Ident { name, .. } = inner.as_ref()
                    && let Some(vs) = state.vars.get_mut(name)
                {
                    let nt = vs.num.ty.unwrap_or(NumType::I32);
                    vs.num = IntInterval::external_of(nt);
                    vs.ptr.status = PtrStatus::Unknown;
                }
            }
            return VarState::default();
        }
        for a in args {
            if let HirExpr::AddressOf { expr: inner, .. } = &a.value
                && let HirExpr::Ident { name, .. } = inner.as_ref()
            {
                if let Some(vs) = state.vars.get_mut(name)
                    && matches!(vs.ptr.status, PtrStatus::Null | PtrStatus::Uninit)
                {
                    vs.ptr.status = PtrStatus::Unknown;
                    vs.ptr.origin = AllocOrigin::Unknown;
                }
                state.kill_var_diffs(name);
            }
        }

        // 4. `sizeof(...)` and Math helpers (`Math.sqrt`, `Math.abs`) for exact bound refinement!
        if method_name == "sizeof" {
            let sz = args
                .first()
                .map(|a| eval_sizeof_arg(&a.value, state, self.ctx.lang))
                .unwrap_or(8);
            return VarState {
                num: IntInterval::exact(sz, Some(NumType::U64)),
                ..Default::default()
            };
        }
        if matches!(method_name.as_str(), "sqrt" | "Sqrt") && !arg_vals.is_empty() {
            let a0 = arg_vals[0].num;
            let mut vs = VarState::default();
            let hi_sq = isqrt_i128(a0.hi.max(0));
            let lo_sq = isqrt_i128(a0.lo.max(0));
            vs.num = IntInterval {
                lo: lo_sq,
                hi: hi_sq,
                non_zero: lo_sq > 0,
                risky: false,
                external: false,
                loop_bounded: false,
                ty: Some(NumType::F64),
            };
            return vs;
        }
        if matches!(
            method_name.as_str(),
            "abs" | "Abs" | "labs" | "llabs" | "fabs"
        ) && !arg_vals.is_empty()
        {
            let a0 = arg_vals[0].num;
            let mut vs = VarState::default();
            let hi = a0.lo.saturating_abs().max(a0.hi.saturating_abs());
            let lo = if a0.lo <= 0 && a0.hi >= 0 {
                0
            } else {
                a0.lo.saturating_abs().min(a0.hi.saturating_abs())
            };
            vs.num = IntInterval {
                lo,
                hi,
                non_zero: lo > 0,
                risky: a0.risky,
                external: a0.external,
                loop_bounded: a0.loop_bounded,
                ty: a0.ty,
            };
            return vs;
        }

        // 5. Bounded PRNG (`nextInt(bound)`, `Next(bound)`, `Next(min, max)`) & External numeric sources
        if matches!(method_name.as_str(), "nextInt" | "Next") {
            if arg_vals.len() == 1 && arg_vals[0].num.hi > 0 {
                let hi = (arg_vals[0].num.hi - 1).max(0);
                return VarState {
                    num: IntInterval {
                        lo: 0,
                        hi,
                        non_zero: false,
                        risky: true,
                        external: true,
                        loop_bounded: false,
                        ty: Some(NumType::I32),
                    },
                    ..Default::default()
                };
            }
            if arg_vals.len() == 2 && arg_vals[1].num.hi > arg_vals[0].num.lo {
                let lo = arg_vals[0].num.lo;
                let hi = (arg_vals[1].num.hi - 1).max(lo);
                return VarState {
                    num: IntInterval {
                        lo,
                        hi,
                        non_zero: lo > 0 || hi < 0,
                        risky: true,
                        external: true,
                        loop_bounded: false,
                        ty: Some(NumType::I32),
                    },
                    ..Default::default()
                };
            }
        }
        if let Some(ext_ty) = external_numeric_source(&qual_name, &method_name, self.ctx.lang) {
            return VarState {
                num: IntInterval::external_of(ext_ty),
                ..Default::default()
            };
        }

        // 6. Allocations (`malloc`, `calloc`, `realloc`, `alloca`, `ALLOCA`, `new T[N]`, `new ArrayList(N)`)
        if is_new {
            let mut vs = VarState::default();
            let is_array_new =
                qual_name.ends_with("[]") || qual_name.contains('[') || method_name == "new_array";
            vs.ptr.origin = if is_array_new {
                AllocOrigin::HeapNewArray
            } else {
                AllocOrigin::HeapNew
            };
            vs.ptr.status = PtrStatus::Live;
            vs.ptr.alloc_span = (span.start, span.end);

            // Sized collection or array allocation (`new int[n]`, `new ArrayList(n)`, `new HashMap(n)`)
            let is_sized_container = is_array_new
                || matches!(
                    method_name.as_str(),
                    "ArrayList"
                        | "HashMap"
                        | "HashSet"
                        | "Hashtable"
                        | "Vector"
                        | "List"
                        | "Dictionary"
                        | "StringBuilder"
                        | "byte"
                        | "int"
                        | "char"
                        | "long"
                );
            if is_sized_container && let Some(sz) = arg_vals.first() {
                vs.ptr.cap = Some(sz.num);
                vs.ptr.cap_var = args.first().and_then(|a| expr_ident_name(&a.value));
                vs.is_array_or_buf = true;
                self.check_unbounded_alloc(sz.num, span);
            }
            return vs;
        }

        match method_name.as_str() {
            "malloc" | "calloc" | "realloc" | "strdup" | "wcsdup" => {
                let mut vs = VarState::default();
                vs.ptr.origin = AllocOrigin::HeapMalloc;
                vs.ptr.status = PtrStatus::MaybeNull;
                vs.ptr.alloc_span = (span.start, span.end);
                if let Some(sz) = arg_vals.first() {
                    let cap_iv = if method_name == "calloc" && arg_vals.len() >= 2 {
                        sz.num.mul(arg_vals[1].num)
                    } else {
                        sz.num
                    };
                    vs.ptr.cap = Some(cap_iv);
                    vs.ptr.cap_var = args.first().and_then(|a| expr_ident_name(&a.value));
                    vs.is_array_or_buf = true;
                    self.check_unbounded_alloc(cap_iv, span);
                }
                return vs;
            }
            "alloca" | "ALLOCA" | "_alloca" => {
                let mut vs = VarState::default();
                vs.ptr.origin = AllocOrigin::Stack;
                vs.ptr.status = PtrStatus::Live;
                if let Some(sz) = arg_vals.first() {
                    vs.ptr.cap = Some(sz.num);
                    vs.ptr.cap_var = args.first().and_then(|a| expr_ident_name(&a.value));
                    vs.is_array_or_buf = true;
                }
                return vs;
            }
            // 7. Deallocators (`free`, `delete`, `delete[]`) -> Theory 2 Ownership checks!
            "free" | "delete" | "delete_array" | "delete[]" => {
                if let Some(arg0) = args.first() {
                    self.check_dealloc(&method_name, &arg0.value, span, state);
                }
                return VarState::default();
            }
            // 8. Symbolic Buffer-Region Copy/Fill (`memcpy`, `memmove`, `memset`, `strncpy`, `wcsncpy`, `strcpy`, `wcscpy`, `strcat`, `wcscat`)
            "memcpy" | "memmove" | "memset" | "strncpy" | "wcsncpy" | "wmemcpy" | "wmemmove" => {
                if args.len() >= 3 {
                    let dst_vs = &arg_vals[0];
                    let len_vs = &arg_vals[2];
                    // Underwrite check (`dst` offset < 0, CWE-124)
                    if dst_vs.ptr.ptr_offset.hi < 0 {
                        self.emit(
                            26,
                            span,
                            format!(
                                "{method_name} writes at negative buffer offset {}",
                                dst_vs.ptr.ptr_offset.hi
                            ),
                            "Buffer underwrite: destination pointer precedes start of buffer.",
                        );
                    }
                    // Under-read check (`src` offset < 0, CWE-127)
                    if method_name != "memset" && arg_vals[1].ptr.ptr_offset.hi < 0 {
                        self.emit(
                            27,
                            span,
                            format!(
                                "{method_name} reads at negative buffer offset {}",
                                arg_vals[1].ptr.ptr_offset.hi
                            ),
                            "Buffer under-read: source pointer precedes start of buffer.",
                        );
                    }
                    if let Some(cap) = dst_vs.ptr.cap {
                        let len_name = expr_ident_name(&args[2].value);
                        let guarded = match (&len_name, &dst_vs.ptr.cap_var) {
                            (Some(ln), Some(cv)) => state.proves_diff_le(ln, cv, 0),
                            _ => false,
                        };
                        let is_byte_len =
                            matches!(method_name.as_str(), "memcpy" | "memmove" | "memset");
                        let eff_cap = if is_byte_len {
                            cap.lo.saturating_mul(dst_vs.ptr.elem_bytes.max(1))
                        } else {
                            cap.lo
                        };
                        if !guarded
                            && eff_cap > 0
                            && len_vs.num.hi > eff_cap
                            && (len_vs.num.risky || len_vs.num.as_const().is_some())
                        {
                            self.emit(
                                26,
                                span,
                                format!(
                                    "{method_name} length {} exceeds destination capacity {}",
                                    len_vs.num.hi.min(eff_cap + 1),
                                    eff_cap
                                ),
                                "Buffer overflow: copy/fill length exceeds destination buffer capacity.",
                            );
                        }
                    }
                    // Track initialized string length from `memset(buf, 'A', n)` (non-zero fill)
                    if method_name == "memset"
                        && arg_vals[1].num.as_const() != Some(0)
                        && let Some(n) = len_vs.num.as_const()
                        && n >= 1
                        && let Some(dname) = expr_ident_name(&args[0].value)
                        && let Some(entry) = state.vars.get_mut(&dname)
                    {
                        entry.ptr.content_len = Some(IntInterval::exact(n + 1, Some(NumType::U64)));
                    }
                }
                return VarState::default();
            }
            "strcpy" | "wcscpy" | "strcat" | "wcscat" => {
                if args.len() >= 2 {
                    let dst_vs = &arg_vals[0];
                    let src_vs = &arg_vals[1];
                    if dst_vs.ptr.ptr_offset.hi < 0 {
                        self.emit(
                            26,
                            span,
                            format!(
                                "{method_name} writes at negative buffer offset {}",
                                dst_vs.ptr.ptr_offset.hi
                            ),
                            "Buffer underwrite: destination pointer precedes start of buffer.",
                        );
                    }
                    if src_vs.ptr.ptr_offset.hi < 0 {
                        self.emit(
                            27,
                            span,
                            format!(
                                "{method_name} reads at negative buffer offset {}",
                                src_vs.ptr.ptr_offset.hi
                            ),
                            "Buffer under-read: source pointer precedes start of buffer.",
                        );
                    }
                    if let (Some(dst_cap), Some(src_len)) = (dst_vs.ptr.cap, src_vs.ptr.content_len)
                    {
                        let needed = if matches!(method_name.as_str(), "strcat" | "wcscat") {
                            let cur_dst = dst_vs.ptr.content_len.map_or(1, |iv| iv.lo.max(1));
                            cur_dst.saturating_add(src_len.lo.saturating_sub(1))
                        } else {
                            src_len.lo
                        };
                        if dst_cap.lo > 0 && needed > dst_cap.lo {
                            self.emit(
                                26,
                                span,
                                format!(
                                    "{method_name} writes {needed} elements into destination buffer of capacity {}",
                                    dst_cap.lo
                                ),
                                "Buffer overflow: unbounded string copy/concat exceeds destination capacity.",
                            );
                        }
                    }
                    if let (Some(dname), Some(src_len)) =
                        (expr_ident_name(&args[0].value), src_vs.ptr.content_len)
                        && let Some(entry) = state.vars.get_mut(&dname)
                    {
                        entry.ptr.content_len = Some(src_len);
                    }
                }
                return VarState::default();
            }
            _ => {}
        }

        // 9. Bounded 1-hop intra-file helper call (e.g. `badSink(data)` / `goodB2GSink(data)`)
        if self.call_depth < MAX_CALL_DEPTH
            && let Some(callee_fn) = self.ctx.fns.get(method_name.as_str()).copied()
            && callee_fn.name != self.fn_name
            && callee_fn.params.len() == arg_vals.len()
            && !callee_fn.params.is_empty()
        {
            let mut sub_state = PathState::default();
            for (k, v) in &self.ctx.const_ints {
                sub_state.vars.insert(
                    k.clone(),
                    VarState {
                        num: IntInterval::exact(*v, None),
                        ..Default::default()
                    },
                );
            }
            for (k, b) in &self.ctx.const_bools {
                sub_state.vars.insert(
                    k.clone(),
                    VarState {
                        bool_val: Some(*b),
                        ..Default::default()
                    },
                );
            }
            for (param, mut aval) in callee_fn.params.iter().zip(arg_vals) {
                if let Some(nt) = param
                    .ty
                    .as_deref()
                    .and_then(|t| NumType::parse(t, self.ctx.lang))
                {
                    aval.num.ty = Some(nt);
                }
                sub_state.vars.insert(param.name.clone(), aval);
            }
            let prev_fn = self.fn_name;
            self.call_depth += 1;
            self.fn_name = &callee_fn.name;
            self.exec_block(&callee_fn.body, &mut sub_state);
            self.fn_name = prev_fn;
            self.call_depth -= 1;
        }

        VarState::default()
    }

    // -------------------------------------------------------------------------
    // Exact Path Condition Evaluation & Refinement
    // -------------------------------------------------------------------------

    fn eval_bool(&mut self, expr: &HirExpr, state: &mut PathState) -> Option<bool> {
        match expr {
            HirExpr::Lit {
                value: HirLiteral::Bool(b),
                ..
            } => Some(*b),
            HirExpr::Lit {
                value: HirLiteral::Int(v),
                ..
            } => Some(*v != 0),
            HirExpr::Ident { name, .. } => state
                .vars
                .get(name)
                .and_then(|v| v.bool_val.or_else(|| v.num.as_const().map(|k| k != 0))),
            HirExpr::Call { callee, args, .. } if args.is_empty() => {
                let (_, m) = callee_names(callee);
                match self.ctx.helper_consts.get(m.as_str()) {
                    Some(HelperConst::Bool(b)) => Some(*b),
                    Some(HelperConst::Int(v)) => Some(*v != 0),
                    None => None,
                }
            }
            HirExpr::Unary {
                op: UnaryOp::Not,
                operand,
                ..
            } => self.eval_bool(operand, state).map(|b| !b),
            HirExpr::Binary {
                op, left, right, ..
            } => match op {
                BinOp::And => {
                    let l = self.eval_bool(left, state);
                    if l == Some(false) {
                        return Some(false);
                    }
                    let r = self.eval_bool(right, state);
                    if l == Some(true) {
                        r
                    } else if r == Some(false) {
                        Some(false)
                    } else {
                        None
                    }
                }
                BinOp::Or => {
                    let l = self.eval_bool(left, state);
                    if l == Some(true) {
                        return Some(true);
                    }
                    let r = self.eval_bool(right, state);
                    if l == Some(false) {
                        r
                    } else if r == Some(true) {
                        Some(true)
                    } else {
                        None
                    }
                }
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    let lv = self.eval_expr(left, state);
                    let rv = self.eval_expr(right, state);
                    if let (Some(lc), Some(rc)) = (lv.num.as_const(), rv.num.as_const()) {
                        return Some(match op {
                            BinOp::Eq => lc == rc,
                            BinOp::Ne => lc != rc,
                            BinOp::Lt => lc < rc,
                            BinOp::Le => lc <= rc,
                            BinOp::Gt => lc > rc,
                            BinOp::Ge => lc >= rc,
                            _ => unreachable!(),
                        });
                    }
                    None
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn refine_cond(&mut self, cond: &HirExpr, truth: bool, state: &mut PathState) {
        match cond {
            HirExpr::Unary {
                op: UnaryOp::Not,
                operand,
                ..
            } => self.refine_cond(operand, !truth, state),

            HirExpr::Binary {
                op: BinOp::And,
                left,
                right,
                ..
            } => {
                if truth {
                    self.refine_cond(left, true, state);
                    self.refine_cond(right, true, state);
                }
            }

            HirExpr::Binary {
                op: BinOp::Or,
                left,
                right,
                ..
            } => {
                if !truth {
                    self.refine_cond(left, false, state);
                    self.refine_cond(right, false, state);
                }
            }

            HirExpr::Ident { name, .. } => {
                if let Some(vs) = state.vars.get_mut(name) {
                    if truth {
                        if matches!(vs.ptr.status, PtrStatus::MaybeNull | PtrStatus::Unknown) {
                            vs.ptr.status = PtrStatus::Live;
                        }
                        vs.num.non_zero = true;
                    } else if matches!(vs.ptr.status, PtrStatus::MaybeNull | PtrStatus::Unknown) {
                        vs.ptr.status = PtrStatus::Null;
                    }
                }
            }

            HirExpr::Binary {
                op, left, right, ..
            } if matches!(
                op,
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
            ) =>
            {
                let eff_op = if truth { *op } else { negate_cmp(*op) };
                self.refine_comparison(eff_op, left, right, state);
            }

            _ => {}
        }
    }

    fn refine_comparison(
        &mut self,
        op: BinOp,
        left: &HirExpr,
        right: &HirExpr,
        state: &mut PathState,
    ) {
        // 1. Null-pointer check refinement (`p != NULL`, `p == null`)
        let l_is_null = is_null_expr(left);
        let r_is_null = is_null_expr(right);
        if (l_is_null || r_is_null) && matches!(op, BinOp::Eq | BinOp::Ne) {
            let ptr_expr = if l_is_null { right } else { left };
            if let Some(pname) = expr_ident_name(ptr_expr) {
                let entry = state.vars.entry(pname).or_default();
                if op == BinOp::Ne {
                    if entry.ptr.status == PtrStatus::Null {
                        state.unreachable = true;
                    } else {
                        entry.ptr.status = PtrStatus::Live;
                    }
                } else if entry.ptr.status == PtrStatus::Live
                    && entry.ptr.origin != AllocOrigin::Unknown
                {
                    state.unreachable = true;
                } else {
                    entry.ptr.status = PtrStatus::Null;
                }
            }
            return;
        }

        // 2. `Math.abs(x) <= bound` or `Math.abs(x) > eps` refinement (critical for CWE-190 square & CWE-369 float div!)
        if let Some(abs_var) = extract_abs_var(left) {
            let rv = self.eval_expr(right, state).num;
            if let Some(entry) = state.vars.get_mut(&abs_var) {
                match op {
                    BinOp::Lt if rv.hi >= 0 => {
                        let b = (rv.hi - 1).max(0);
                        entry.num.lo = entry.num.lo.max(-b);
                        entry.num.hi = entry.num.hi.min(b);
                    }
                    BinOp::Le if rv.hi >= 0 => {
                        let b = rv.hi.max(0);
                        entry.num.lo = entry.num.lo.max(-b);
                        entry.num.hi = entry.num.hi.min(b);
                    }
                    BinOp::Gt | BinOp::Ge if rv.lo >= 0 => {
                        entry.num.non_zero = true;
                    }
                    _ => {}
                }
                if entry.num.is_empty() {
                    state.unreachable = true;
                }
            }
            return;
        }

        // 3. Evaluate both sides for interval & difference-bound refinement
        let lv = self.eval_expr(left, state).num;
        let rv = self.eval_expr(right, state).num;
        let lname = expr_ident_name(left);
        let rname = expr_ident_name(right);

        // Relational difference bounds (`x < y`, `x <= y`, `x < arr.length`)
        let r_len_base = extract_len_base(right);
        if let (Some(ln), Some(rn)) = (&lname, rname.as_ref().or(r_len_base.as_ref())) {
            match op {
                BinOp::Lt => state.add_diff(ln, rn, -1),
                BinOp::Le => state.add_diff(ln, rn, 0),
                BinOp::Gt => state.add_diff(rn, ln, -1),
                BinOp::Ge => state.add_diff(rn, ln, 0),
                BinOp::Eq => {
                    state.add_diff(ln, rn, 0);
                    state.add_diff(rn, ln, 0);
                }
                _ => {}
            }
        }

        // Scalar interval refinement on `left`
        if let Some(ln) = lname {
            let entry = state.vars.entry(ln).or_default();
            apply_interval_refine(&mut entry.num, op, rv);
            if entry.num.is_empty() {
                state.unreachable = true;
            }
        }
        // Scalar interval refinement on `right` (flipped operator)
        if let Some(rn) = rname {
            let entry = state.vars.entry(rn).or_default();
            apply_interval_refine(&mut entry.num, flip_cmp(op), lv);
            if entry.num.is_empty() {
                state.unreachable = true;
            }
        }
    }

    // -------------------------------------------------------------------------
    // Witness-Carrying Violation Provers (No Witness = No Alert!)
    // -------------------------------------------------------------------------

    fn check_int_overflow_underflow(
        &mut self,
        op: BinOp,
        l: IntInterval,
        r: IntInterval,
        res: IntInterval,
        target_ty: Option<NumType>,
        span: Span,
    ) {
        if !(l.risky || r.risky) {
            return;
        }
        let Some(nt) = target_ty else {
            return;
        };
        if nt.is_float() {
            return;
        }
        let (tmin, tmax) = nt.bounds();

        // Check overflow (`res.hi > tmax`)
        if res.hi > tmax {
            // Avoid spurious overflow on benign `x + 0` or `x * 1`
            let nontrivial = match op {
                BinOp::Add | BinOp::Sub => r.as_const() != Some(0) && l.as_const() != Some(0),
                BinOp::Mul => {
                    r.as_const() != Some(0)
                        && r.as_const() != Some(1)
                        && l.as_const() != Some(0)
                        && l.as_const() != Some(1)
                }
                _ => false,
            };
            if nontrivial {
                let op_sym = match op {
                    BinOp::Add => "+",
                    BinOp::Sub => "-",
                    BinOp::Mul => "*",
                    _ => "op",
                };
                self.emit(
                    31,
                    span,
                    format!(
                        "interval [{}, {}] {op_sym} [{}, {}] reaches {} > {}::MAX ({tmax})",
                        l.lo,
                        l.hi,
                        r.lo,
                        r.hi,
                        res.hi,
                        nt.label()
                    ),
                    "Integer overflow: arithmetic result can exceed target integer maximum.",
                );
                return;
            }
        }

        // Check underflow (`res.lo < tmin`)
        if res.lo < tmin {
            let nontrivial = match op {
                BinOp::Add | BinOp::Sub => r.as_const() != Some(0) && l.as_const() != Some(0),
                BinOp::Mul => {
                    r.as_const() != Some(0)
                        && r.as_const() != Some(1)
                        && l.as_const() != Some(0)
                        && l.as_const() != Some(1)
                }
                _ => false,
            };
            if nontrivial {
                let op_sym = match op {
                    BinOp::Add => "+",
                    BinOp::Sub => "-",
                    BinOp::Mul => "*",
                    _ => "op",
                };
                self.emit(
                    31,
                    span,
                    format!(
                        "interval [{}, {}] {op_sym} [{}, {}] reaches {} < {}::MIN ({tmin})",
                        l.lo,
                        l.hi,
                        r.lo,
                        r.hi,
                        res.lo,
                        nt.label()
                    ),
                    "Integer underflow: arithmetic result can fall below target integer minimum.",
                );
            }
        }
    }

    fn check_narrowing(&mut self, src: IntInterval, dst: NumType, span: Span) {
        if dst.is_float() {
            return;
        }
        let Some(src_ty) = src.ty else {
            return;
        };
        if src_ty.width_rank() <= dst.width_rank() {
            return;
        }
        if !src.risky {
            return;
        }
        let (dmin, dmax) = dst.bounds();
        if src.lo < dmin || src.hi > dmax {
            let witness_val = if src.hi > dmax { src.hi } else { src.lo };
            self.emit(
                31,
                span,
                format!(
                    "{} value {witness_val} narrowed to {} [{dmin}, {dmax}] without range check",
                    src_ty.label(),
                    dst.label()
                ),
                "Numeric truncation error: wider numeric value cast to narrower integer type without bounds validation.",
            );
        }
    }

    fn check_div_zero(&mut self, divisor: IntInterval, span: Span) {
        if divisor.as_const() == Some(0) {
            self.emit(
                28,
                span,
                "divisor == 0 (constant zero)".to_string(),
                "Division or modulo by constant zero.",
            );
        } else if divisor.risky && divisor.contains_zero() {
            self.emit(
                28,
                span,
                format!(
                    "divisor = 0 in reachable interval [{}, {}] without != 0 guard",
                    divisor.lo, divisor.hi
                ),
                "Division or modulo by potentially zero external value without zero-check guard.",
            );
        }
    }

    fn check_unbounded_alloc(&mut self, size: IntInterval, span: Span) {
        if size.external && size.hi > MAX_UNBOUNDED_ALLOC {
            self.emit(
                26,
                span,
                format!(
                    "allocation size = {} > {} (unbounded external input)",
                    size.hi, MAX_UNBOUNDED_ALLOC
                ),
                "Uncontrolled memory/collection allocation from unbounded external size.",
            );
        }
    }

    fn check_index_bounds(
        &mut self,
        base: &HirExpr,
        index: &HirExpr,
        is_write: bool,
        span: Span,
        state: &mut PathState,
    ) {
        let bvs = self.eval_expr(base, state);
        let ivs = self.eval_expr(index, state);
        let rule_id = if is_write { 26 } else { 27 };

        // Check null / freed / negative-offset array deref first
        self.check_ptr_val(&bvs.ptr, span);
        if bvs.ptr.ptr_offset.hi < 0 {
            self.emit(
                rule_id,
                span,
                format!(
                    "pointer offset = {} < 0 (access before start of buffer)",
                    bvs.ptr.ptr_offset.hi
                ),
                "Buffer underflow: array access through pointer preceding buffer start.",
            );
            return;
        }

        let Some(cap) = bvs.ptr.cap else {
            return;
        };
        let idx = ivs.num;
        let idx_name = expr_ident_name(index);
        let base_len_key = expr_ident_name(base).map(|b| format!("{b}.__len"));

        // Negative index check
        if idx.lo < 0 && (idx.risky || idx.as_const().is_some()) {
            let w = idx.lo.max(-1);
            self.emit(
                rule_id,
                span,
                format!(
                    "index = {w} < 0 (under-index on buffer of capacity {})",
                    cap.lo
                ),
                "Out-of-bounds array/buffer access: negative index reachable without >= 0 guard.",
            );
            return;
        }

        // Upper-bound index check (`idx >= cap`)
        let guarded_by_diff = match (&idx_name, &bvs.ptr.cap_var, &base_len_key) {
            (Some(inm), Some(cv), _) if state.proves_diff_le(inm, cv, -1) => true,
            (Some(inm), _, Some(lk)) if state.proves_diff_le(inm, lk, -1) => true,
            _ => false,
        };
        if !guarded_by_diff
            && cap.lo > 0
            && idx.hi >= cap.lo
            && (idx.risky || idx.loop_bounded || idx.as_const().is_some())
        {
            let w = idx.hi.min(cap.lo);
            self.emit(
                rule_id,
                span,
                format!("index = {w} >= buffer capacity {}", cap.lo),
                "Out-of-bounds array/buffer access: index can reach or exceed buffer capacity.",
            );
        }
    }

    fn check_ptr_deref(&mut self, ptr_expr: &HirExpr, span: Span, state: &mut PathState) {
        let vs = self.eval_expr(ptr_expr, state);
        self.check_ptr_val(&vs.ptr, span);
    }

    fn check_ptr_val(&mut self, ptr: &PtrVal, span: Span) {
        match ptr.status {
            PtrStatus::Null => {
                self.emit(
                    22,
                    span,
                    "pointer == NULL on reachable execution path".to_string(),
                    "Null pointer dereference: pointer is provably NULL at dereference site.",
                );
            }
            PtrStatus::Freed => {
                self.emit(
                    23,
                    span,
                    format!(
                        "pointer freed at byte {} then dereferenced at byte {}",
                        ptr.freed_span.0, span.start
                    ),
                    "Use-after-free: pointer dereferenced after deallocation.",
                );
            }
            _ => {}
        }
    }

    fn check_dealloc(&mut self, dealloc: &str, arg: &HirExpr, span: Span, state: &mut PathState) {
        let vs = self.eval_expr(arg, state);
        match vs.ptr.status {
            PtrStatus::Freed => {
                self.emit(
                    24,
                    span,
                    format!(
                        "pointer freed at byte {} and deallocated again via `{dealloc}` at byte {}",
                        vs.ptr.freed_span.0, span.start
                    ),
                    "Double free: heap pointer deallocated more than once.",
                );
            }
            _ => match (vs.ptr.origin, dealloc) {
                (AllocOrigin::Stack, _) => {
                    self.emit(
                        30,
                        span,
                        format!("stack/static buffer passed to `{dealloc}`"),
                        "Free of memory not on the heap: stack/static allocation passed to deallocator.",
                    );
                }
                (AllocOrigin::HeapNew | AllocOrigin::HeapNewArray, "free")
                | (AllocOrigin::HeapMalloc, "delete" | "delete[]" | "delete_array") => {
                    self.emit(
                        30,
                        span,
                        format!(
                            "origin {:?} released with mismatched `{dealloc}`",
                            vs.ptr.origin
                        ),
                        "Mismatched memory management routine between allocator and deallocator.",
                    );
                }
                (AllocOrigin::HeapMalloc, "free")
                    if vs.ptr.ptr_offset.lo > 0 || vs.ptr.ptr_offset.hi < 0 =>
                {
                    let off = if vs.ptr.ptr_offset.lo > 0 {
                        vs.ptr.ptr_offset.lo
                    } else {
                        vs.ptr.ptr_offset.hi
                    };
                    self.emit(
                        30,
                        span,
                        format!("free() called on pointer offset {off} != 0 from allocation base"),
                        "Free of pointer not at start of buffer.",
                    );
                }
                _ => {}
            },
        }
        if let Some(name) = expr_ident_name(arg) {
            let entry = state.vars.entry(name).or_default();
            entry.ptr.status = PtrStatus::Freed;
            entry.ptr.freed_span = (span.start, span.end);
        }
    }

    /// Primitive E: Unbounded Loop Iteration Resource-Consumption Witness Prover (CWE-400 / CWE-606).
    /// Proves when an external untrusted integer directly bounds a loop (`for (i = 0; i < count; i++)`
    /// or `while (count > 0)`) without an upper-bound check (`<= MAX_SAFE_LOOP_BOUND`).
    fn check_unbounded_loop_bound(
        &mut self,
        cond: &HirExpr,
        update: Option<&HirStmt>,
        state: &mut PathState,
        span: Span,
    ) {
        const MAX_SAFE_LOOP_BOUND: i128 = 10_000;
        let HirExpr::Binary {
            op, left, right, ..
        } = cond
        else {
            return;
        };
        let upd_var = update.and_then(|u| match u {
            HirStmt::Assign {
                target: HirTarget::Ident(n),
                ..
            } => Some(n.as_str()),
            HirStmt::Expr {
                expr:
                    HirExpr::AssignExpr {
                        target: HirTarget::Ident(n),
                        ..
                    },
                ..
            } => Some(n.as_str()),
            _ => None,
        });
        let bound_expr = match op {
            BinOp::Lt | BinOp::Le => {
                // `i < count` or `i <= count`
                let l_is_counter = expr_ident_name(left)
                    .as_deref()
                    .is_some_and(|n| upd_var.is_none_or(|u| u == n));
                if l_is_counter {
                    Some(right.as_ref())
                } else {
                    None
                }
            }
            BinOp::Gt | BinOp::Ge => {
                // `count > i` or `count > 0`
                let r_is_counter = expr_ident_name(right)
                    .as_deref()
                    .is_some_and(|n| upd_var.is_some_and(|u| u == n));
                let r_is_zero = self.eval_expr(right, state).num.as_const() == Some(0);
                if r_is_counter || r_is_zero {
                    Some(left.as_ref())
                } else {
                    None
                }
            }
            _ => None,
        };
        let Some(bexpr) = bound_expr else {
            return;
        };
        let bv = self.eval_expr(bexpr, state).num;
        if bv.external && bv.hi > MAX_SAFE_LOOP_BOUND {
            self.emit(
                39,
                span,
                format!(
                    "loop upper bound = {} > {MAX_SAFE_LOOP_BOUND} from unbounded external input",
                    bv.hi
                ),
                "Uncontrolled resource consumption: loop iteration bound controlled by unbounded external input.",
            );
        }
    }
}

// -----------------------------------------------------------------------------
// Small Pure Helpers
// -----------------------------------------------------------------------------

fn infer_elem_bytes(ty_str: &str, lang: &str) -> i128 {
    let base = ty_str.split('[').next().unwrap_or(ty_str).trim();
    if base.contains('*') {
        return 8;
    }
    match base {
        "char" | "signed char" | "unsigned char" | "int8_t" | "uint8_t" | "byte" | "sbyte"
        | "bool" => 1,
        "short" | "unsigned short" | "int16_t" | "uint16_t" | "ushort" => 2,
        "wchar_t" | "int" | "unsigned int" | "unsigned" | "int32_t" | "uint32_t" | "float" => 4,
        "long" | "unsigned long" | "long long" | "unsigned long long" | "int64_t" | "uint64_t"
        | "size_t" | "ssize_t" | "double" | "intptr_t" | "uintptr_t" => 8,
        _ => NumType::parse(base, lang).map_or(1, |nt| match nt {
            NumType::I8 | NumType::U8 => 1,
            NumType::I16 | NumType::U16 => 2,
            NumType::I32 | NumType::U32 | NumType::F32 => 4,
            NumType::I64 | NumType::U64 | NumType::F64 => 8,
        }),
    }
}

fn negate_cmp(op: BinOp) -> BinOp {
    match op {
        BinOp::Eq => BinOp::Ne,
        BinOp::Ne => BinOp::Eq,
        BinOp::Lt => BinOp::Ge,
        BinOp::Le => BinOp::Gt,
        BinOp::Gt => BinOp::Le,
        BinOp::Ge => BinOp::Lt,
        other => other,
    }
}

fn flip_cmp(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        other => other,
    }
}

fn apply_interval_refine(iv: &mut IntInterval, op: BinOp, rhs: IntInterval) {
    match op {
        BinOp::Lt => {
            iv.hi = iv.hi.min(rhs.hi.saturating_sub(1));
        }
        BinOp::Le => {
            iv.hi = iv.hi.min(rhs.hi);
        }
        BinOp::Gt => {
            iv.lo = iv.lo.max(rhs.lo.saturating_add(1));
        }
        BinOp::Ge => {
            iv.lo = iv.lo.max(rhs.lo);
        }
        BinOp::Eq => {
            iv.lo = iv.lo.max(rhs.lo);
            iv.hi = iv.hi.min(rhs.hi);
        }
        BinOp::Ne if rhs.as_const() == Some(0) => {
            iv.non_zero = true;
        }
        _ => {}
    }
    if iv.lo > 0 || iv.hi < 0 {
        iv.non_zero = true;
    }
}

fn is_null_expr(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Null,
            ..
        } => true,
        HirExpr::Ident { name, .. } => {
            matches!(name.as_str(), "NULL" | "nullptr" | "null" | "None" | "nil")
        }
        HirExpr::Cast { expr, .. } => is_null_expr(expr),
        _ => false,
    }
}

fn expr_ident_name(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.clone()),
        HirExpr::Cast { expr, .. } => expr_ident_name(expr),
        _ => None,
    }
}

fn extract_len_base(expr: &HirExpr) -> Option<String> {
    if let HirExpr::Field { base, field, .. } = expr
        && matches!(field.as_str(), "length" | "Length" | "len" | "size")
        && let Some(b) = expr_ident_name(base)
    {
        return Some(format!("{b}.__len"));
    }
    None
}

fn extract_abs_var(expr: &HirExpr) -> Option<String> {
    if let HirExpr::Call { callee, args, .. } = expr
        && args.len() == 1
    {
        let (_, m) = callee_names(callee);
        if matches!(m.as_str(), "abs" | "Abs" | "labs" | "llabs" | "fabs") {
            return expr_ident_name(&args[0].value);
        }
    }
    None
}

fn expr_mentions(expr: &HirExpr, target: &str) -> bool {
    match expr {
        HirExpr::Ident { name, .. } => name == target,
        HirExpr::Binary { left, right, .. } => {
            expr_mentions(left, target) || expr_mentions(right, target)
        }
        HirExpr::Unary { operand, .. } | HirExpr::Cast { expr: operand, .. } => {
            expr_mentions(operand, target)
        }
        _ => false,
    }
}

fn callee_names(callee: &HirExpr) -> (String, String) {
    match callee {
        HirExpr::Ident { name, .. } => {
            let leaf = name
                .rsplit(['.', ':'])
                .next()
                .unwrap_or(name.as_str())
                .to_string();
            (name.clone(), leaf)
        }
        HirExpr::Field { base, field, .. } => {
            let (b, _) = callee_names(base);
            (format!("{b}.{field}"), field.clone())
        }
        _ => (String::new(), String::new()),
    }
}

fn parse_static_array_cap(ty: &str) -> Option<i128> {
    let lb = ty.find('[')?;
    let rb = ty[lb + 1..].find(']')?;
    let inner = ty[lb + 1..lb + 1 + rb].trim();
    inner.parse::<i128>().ok().filter(|&n| n > 0)
}

fn external_numeric_source(qual: &str, method: &str, lang: &str) -> Option<NumType> {
    match method {
        // C / C++
        "atoi" | "rand" | "RAND32" | "getchar" | "fgetc" | "getc" => Some(NumType::I32),
        "atol" | "atoll" | "strtol" | "strtoll" | "RAND64" => Some(NumType::I64),
        "strtoul" | "strtoull" => Some(NumType::U64),
        "atof" | "strtod" => Some(NumType::F64),
        "strtof" => Some(NumType::F32),
        // Java
        "parseByte" | "nextByte" => Some(NumType::I8),
        "parseShort" | "nextShort" => Some(NumType::I16),
        "parseInt" | "nextInt" => Some(NumType::I32),
        "parseLong" | "nextLong" => Some(NumType::I64),
        "parseFloat" | "nextFloat" => Some(NumType::F32),
        "parseDouble" | "nextDouble" => Some(NumType::F64),
        // C#
        "ToSByte" => Some(NumType::I8),
        "ToByte" => Some(NumType::U8),
        "ToInt16" => Some(NumType::I16),
        "ToUInt16" => Some(NumType::U16),
        "ToInt32" | "Next" => Some(NumType::I32),
        "ToUInt32" => Some(NumType::U32),
        "ToInt64" => Some(NumType::I64),
        "ToUInt64" => Some(NumType::U64),
        "ToSingle" => Some(NumType::F32),
        "ToDouble" => Some(NumType::F64),
        "Parse" | "TryParse" => {
            let base = qual.split('.').next().unwrap_or("");
            NumType::parse(base, lang).or(Some(NumType::I32))
        }
        _ => None,
    }
}

fn clamp_interval_to_type(iv: &mut IntInterval, nt: NumType) {
    let (tmin, tmax) = nt.bounds();
    iv.lo = iv.lo.max(tmin).min(tmax);
    iv.hi = iv.hi.min(tmax).max(tmin);
    if iv.lo > iv.hi {
        iv.lo = tmin;
        iv.hi = tmax;
    }
    if iv.lo > 0 || iv.hi < 0 {
        iv.non_zero = true;
    }
}

fn eval_sizeof_arg(expr: &HirExpr, state: &PathState, lang: &str) -> i128 {
    match expr {
        HirExpr::Ident { name, .. } | HirExpr::Raw { text: name, .. } => {
            if let Some(vs) = state.vars.get(name)
                && let Some(cap) = vs.ptr.cap
                && cap.lo > 0
            {
                return cap.lo;
            }
            if let Some(nt) = NumType::parse(name, lang) {
                return match nt {
                    NumType::I8 | NumType::U8 => 1,
                    NumType::I16 | NumType::U16 => 2,
                    NumType::I32 | NumType::U32 | NumType::F32 => 4,
                    NumType::I64 | NumType::U64 | NumType::F64 => 8,
                };
            }
            if name.contains('*') {
                return 8;
            }
            if name.contains("wchar") {
                return 4;
            }
            if name.contains("char") {
                return 1;
            }
            8
        }
        HirExpr::Deref { .. } => 8,
        _ => 8,
    }
}

fn isqrt_i128(n: i128) -> i128 {
    if n <= 0 {
        return 0;
    }
    if n <= (u64::MAX as i128) {
        return (n as f64).sqrt() as i128;
    }
    let mut x = 1i128 << 62;
    for _ in 0..64 {
        let nx = (x + n / x) / 2;
        if nx >= x {
            return x;
        }
        x = nx;
    }
    x
}

// -----------------------------------------------------------------------------
// Unit Tests (Positive Witness Proofs + Adversarial Guarded Safe Controls)
// -----------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use ironoak::{Language, Parser};
    use ironoak_hir::lower_to_hir;

    use super::*;

    fn prove(lang: &'static str, src: &str) -> Vec<CegarFinding> {
        let l = Language::by_name(lang).expect("language");
        let mut p = Parser::new(l);
        let tree = p.parse(src).expect("parse ok");
        let hir = lower_to_hir(lang, &tree, src);
        prove_hir_cegar(&hir)
    }

    #[test]
    fn test_java_integer_overflow_witness_vs_guarded_safe() {
        let bad = r#"
class Test {
    void bad() {
        byte data = Byte.MAX_VALUE;
        if (data > 0) {
            byte result = (byte)(data * 2);
        }
    }
}
"#;
        let f_bad = prove("java", bad);
        assert!(
            f_bad.iter().any(|f| f.rule_id == 31),
            "expected CWE-190 overflow witness, got: {f_bad:?}"
        );

        let good = r#"
class Test {
    void goodG2B() {
        byte data = 2;
        if (data > 0) {
            byte result = (byte)(data * 2);
        }
    }
    void goodB2G() {
        byte data = Byte.MAX_VALUE;
        if (data > 0) {
            if (data < (Byte.MAX_VALUE / 2)) {
                byte result = (byte)(data * 2);
            }
        }
    }
}
"#;
        let f_good = prove("java", good);
        assert!(
            !f_good.iter().any(|f| f.rule_id == 31),
            "guarded safe arithmetic must NOT fire: {f_good:?}"
        );
    }

    #[test]
    fn test_c_div_by_zero_and_guarded_safe() {
        let bad = r#"
void bad() {
    int data = 0;
    fscanf(stdin, "%d", &data);
    int r = 100 / data;
}
"#;
        let f_bad = prove("c", bad);
        assert!(
            f_bad.iter().any(|f| f.rule_id == 28),
            "expected CWE-369 div-by-zero witness, got: {f_bad:?}"
        );

        let good = r#"
void good() {
    int data = 0;
    fscanf(stdin, "%d", &data);
    if (data != 0) {
        int r = 100 / data;
    }
}
"#;
        let f_good = prove("c", good);
        assert!(
            !f_good.iter().any(|f| f.rule_id == 28),
            "guarded div must NOT fire: {f_good:?}"
        );
    }

    #[test]
    fn test_c_off_by_one_loop_vs_safe_loop() {
        let bad = r#"
void bad() {
    int buf[10];
    int i;
    for (i = 0; i <= 10; i += 1) {
        buf[i] = 1;
    }
}
"#;
        let f_bad = prove("c", bad);
        assert!(
            f_bad.iter().any(|f| f.rule_id == 26),
            "expected off-by-one witness i = 10 >= 10, got: {f_bad:?}"
        );

        let good = r#"
void good() {
    int buf[10];
    int i;
    for (i = 0; i < 10; i += 1) {
        buf[i] = 1;
    }
}
"#;
        let f_good = prove("c", good);
        assert!(
            !f_good.iter().any(|f| f.rule_id == 26),
            "safe loop i < 10 must NOT fire: {f_good:?}"
        );
    }

    #[test]
    fn test_csharp_numeric_truncation_vs_guarded() {
        let bad = r#"
class T {
    void Bad() {
        double data = double.Parse(raw);
        int x = (int)data;
    }
}
"#;
        let f_bad = prove("csharp", bad);
        assert!(
            f_bad.iter().any(|f| f.rule_id == 31),
            "expected CWE-197 truncation witness, got: {f_bad:?}"
        );

        let good = r#"
class T {
    void Good() {
        double data = double.Parse(raw);
        if (data >= int.MinValue && data <= int.MaxValue) {
            int x = (int)data;
        }
    }
}
"#;
        let f_good = prove("csharp", good);
        assert!(
            !f_good.iter().any(|f| f.rule_id == 31),
            "range-guarded cast must NOT fire: {f_good:?}"
        );
    }

    #[test]
    fn test_null_deref_and_stack_free_and_dead_branch() {
        let bad_null = r#"
void bad() {
    int *p = NULL;
    int x = *p;
}
"#;
        assert!(prove("c", bad_null).iter().any(|f| f.rule_id == 22));

        let safe_null = r#"
void good() {
    int *p = NULL;
    if (p != NULL) {
        int x = *p;
    }
}
"#;
        assert!(!prove("c", safe_null).iter().any(|f| f.rule_id == 22));

        let bad_stack_free = r#"
void bad() {
    int *p = (int *)ALLOCA(100);
    free(p);
}
"#;
        assert!(prove("c", bad_stack_free).iter().any(|f| f.rule_id == 30));

        let dead_branch = r#"
void safe() {
    int x = 0;
    if (5 != 5) {
        int r = 10 / x;
    }
}
"#;
        assert!(!prove("c", dead_branch).iter().any(|f| f.rule_id == 28));
    }
}
