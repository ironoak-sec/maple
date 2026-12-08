//! Dual concolic value representation, machine numeric types, and region memory model
//! for Maple-MVM (Polyglot Concolic HIR Micro-Execution VM).

use std::collections::HashMap;

/// Exact machine scalar numeric type across C/C++, Rust, Go, Java, C#, Python, JS/TS, PHP.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum NumType {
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
    /// Exact inclusive `[min, max]` representable range in `i128` for integer types,
    /// or wide sentinel bounds for floating-point types.
    #[inline]
    pub const fn bounds(self) -> (i128, i128) {
        match self {
            Self::I8 => (i8::MIN as i128, i8::MAX as i128),
            Self::U8 => (0, u8::MAX as i128),
            Self::I16 => (i16::MIN as i128, i16::MAX as i128),
            Self::U16 => (0, u16::MAX as i128),
            Self::I32 => (i32::MIN as i128, i32::MAX as i128),
            Self::U32 => (0, u32::MAX as i128),
            Self::I64 => (i64::MIN as i128, i64::MAX as i128),
            Self::U64 => (0, u64::MAX as i128),
            Self::F32 => (-(1i128 << 100), 1i128 << 100),
            Self::F64 => (-(1i128 << 110), 1i128 << 110),
        }
    }

    #[inline]
    pub const fn byte_width(self) -> i128 {
        match self {
            Self::I8 | Self::U8 => 1,
            Self::I16 | Self::U16 => 2,
            Self::I32 | Self::U32 | Self::F32 => 4,
            Self::I64 | Self::U64 | Self::F64 => 8,
        }
    }

    #[inline]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }

    #[inline]
    pub const fn is_signed(self) -> bool {
        matches!(
            self,
            Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::F32 | Self::F64
        )
    }

    #[inline]
    pub const fn label(self) -> &'static str {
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

    /// Parses a language type annotation string into a scalar [`NumType`].
    /// Returns `None` for pointer, array, reference, or generic composite types.
    pub fn parse(raw: &str, lang: &str) -> Option<Self> {
        let mut s = raw.trim();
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
            "extern ",
        ] {
            while let Some(rest) = s.strip_prefix(q) {
                s = rest.trim();
            }
        }
        let lower = s.to_ascii_lowercase();
        match lower.as_str() {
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
            "short" | "short int" | "signed short" | "int16" | "int16_t" | "i16" => Some(Self::I16),
            "ushort" | "unsigned short" | "uint16" | "uint16_t" | "u16" | "wchar_t" => {
                Some(Self::U16)
            }
            "int" | "signed" | "signed int" | "int32" | "int32_t" | "i32" | "integer" | "long"
                if !matches!(lang, "java" | "csharp") || lower != "long" =>
            {
                Some(Self::I32)
            }
            "uint" | "unsigned" | "unsigned int" | "uint32" | "uint32_t" | "u32" | "dword" => {
                Some(Self::U32)
            }
            "long" | "long long" | "long long int" | "int64" | "int64_t" | "i64" | "int64_t "
            | "ssize_t" | "isize" | "intptr_t" => Some(Self::I64),
            "ulong" | "unsigned long" | "unsigned long long" | "uint64" | "uint64_t" | "u64"
            | "size_t" | "usize" | "uintptr_t" => Some(Self::U64),
            "float" | "single" | "f32" | "float32" => Some(Self::F32),
            "double" | "f64" | "float64" | "decimal" => Some(Self::F64),
            _ => None,
        }
    }

    /// Standard C/C++/Java/C# usual binary arithmetic promotion width.
    #[inline]
    pub const fn promote_binary(a: Self, b: Self) -> Self {
        if matches!(a, Self::F64) || matches!(b, Self::F64) {
            return Self::F64;
        }
        if matches!(a, Self::F32) || matches!(b, Self::F32) {
            return Self::F32;
        }
        if matches!(a, Self::U64) || matches!(b, Self::U64) {
            return Self::U64;
        }
        if matches!(a, Self::I64) || matches!(b, Self::I64) {
            return Self::I64;
        }
        if matches!(a, Self::U32) || matches!(b, Self::U32) {
            return Self::U32;
        }
        Self::I32
    }
}

/// Unique identifier for a memory region (array, heap allocation, stack buffer, string buffer).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct RegionId(pub u32);

/// Unique identifier for a heap/stack object or container (struct, class instance, list, map).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct ObjId(pub u32);

/// Unique identifier for a symbolic input variable introduced during a VM run.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct SymId(pub u32);

/// Allocation mechanism governing valid deallocation matching (CWE-590 / CWE-762).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum AllocKind {
    Stack,
    Alloca,
    Malloc,
    NewScalar,
    NewArray,
    Managed,
    StringLit,
}

impl AllocKind {
    #[inline]
    pub const fn is_heap_manual(self) -> bool {
        matches!(self, Self::Malloc | Self::NewScalar | Self::NewArray)
    }

    #[inline]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Stack => "stack",
            Self::Alloca => "alloca",
            Self::Malloc => "malloc",
            Self::NewScalar => "new",
            Self::NewArray => "new[]",
            Self::Managed => "managed-array",
            Self::StringLit => "string-literal",
        }
    }
}

/// Initialization status of a variable or memory region (CWE-457).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum InitState {
    Uninitialized,
    Initialized,
}

/// A live or freed memory region managed by the Concolic VM.
#[derive(Clone, Debug)]
pub struct Region {
    pub id: RegionId,
    pub kind: AllocKind,
    /// Capacity in elements.
    pub cap: i128,
    /// Size of each element in bytes (`1` for `char`, `2`/`4` for `wchar_t`, `4` for `int`, etc.).
    pub elem_bytes: i128,
    /// Whether the region is currently live (`false` once freed/deleted).
    pub alive: bool,
    /// Whether the region's contents have been initialized.
    pub init: InitState,
    /// Optional C-string content length (number of non-null elements currently stored).
    pub content_len: Option<i128>,
    /// Optional symbolic string contents if used as a character buffer.
    pub text: Option<String>,
    /// Whether contents inside this region are attacker-controlled.
    pub tainted_contents: bool,
    /// Sparse concrete element store for small arrays / containers (`index -> CVal`).
    pub elems: HashMap<i128, CVal>,
    /// Source span where the region was allocated.
    pub alloc_span: (u32, u32),
    /// Source span where the region was freed (if `!alive`).
    pub free_span: Option<(u32, u32)>,
}

impl Region {
    #[inline]
    pub const fn byte_cap(&self) -> i128 {
        self.cap.saturating_mul(self.elem_bytes)
    }
}

/// Structured object / class instance / dictionary / list stored on the VM heap.
#[derive(Clone, Debug, Default)]
pub struct VmObj {
    pub class_name: Option<String>,
    pub fields: HashMap<String, CVal>,
    pub list_elems: Vec<CVal>,
    pub map_entries: HashMap<String, CVal>,
    pub tainted_any: bool,
}

/// Provenance tracking whether a value is concrete, attacker-controlled symbolic, or opaque external.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Provenance {
    /// Deterministic value computed from literals, constants, and known operations.
    Concrete,
    /// Attacker-controlled symbolic input (subject to path constraints & differential probing).
    Symbolic { sym_id: SymId, label: String },
    /// Opaque return value from an unmodeled external library function.
    /// Critical for soundness: operations on `Unknown` propagate `Unknown` rather than faulting.
    Unknown,
}

/// Concrete runtime representation of a value inside Maple-MVM.
#[derive(Clone, Debug)]
pub enum Concrete {
    Uninit,
    Null,
    Bool(bool),
    Int {
        val: i128,
        ty: NumType,
    },
    Float {
        val: f64,
        ty: NumType,
    },
    Str(String),
    Ptr {
        region: RegionId,
        /// Element offset from region base (`0` = start of allocation).
        offset: i128,
    },
    Obj(ObjId),
    /// Pointer to a local/global variable (for C/C++ `&var` and C# `out`/`ref`).
    VarRef {
        frame_depth: usize,
        name: String,
    },
    /// Function pointer / first-class function reference (e.g. `void (*fp)(int*) = do_free;`).
    FnRef(String),
    /// Unknown/opaque runtime value.
    Unknown,
}

/// Dual concolic value `(concrete, provenance, numeric_bounds)` carried through every expression.
#[derive(Clone, Debug)]
pub struct CVal {
    pub concrete: Concrete,
    pub prov: Provenance,
    /// Optional explicit narrowed interval `[lo, hi]` derived from path guards on symbolic ints.
    pub sym_bounds: Option<(i128, i128)>,
    /// True if this value holds/derived from a symbolic string whose transformation is being tracked.
    pub tainted: bool,
}

impl CVal {
    #[inline]
    pub fn unknown() -> Self {
        Self {
            concrete: Concrete::Unknown,
            prov: Provenance::Unknown,
            sym_bounds: None,
            tainted: false,
        }
    }

    #[inline]
    pub fn uninit() -> Self {
        Self {
            concrete: Concrete::Uninit,
            prov: Provenance::Concrete,
            sym_bounds: None,
            tainted: false,
        }
    }

    #[inline]
    pub fn null() -> Self {
        Self {
            concrete: Concrete::Null,
            prov: Provenance::Concrete,
            sym_bounds: None,
            tainted: false,
        }
    }

    #[inline]
    pub fn bool_val(b: bool) -> Self {
        Self {
            concrete: Concrete::Bool(b),
            prov: Provenance::Concrete,
            sym_bounds: None,
            tainted: false,
        }
    }

    #[inline]
    pub fn int_val(val: i128, ty: NumType) -> Self {
        Self {
            concrete: Concrete::Int { val, ty },
            prov: Provenance::Concrete,
            sym_bounds: None,
            tainted: false,
        }
    }

    #[inline]
    pub fn sym_int(sym_id: SymId, label: impl Into<String>, val: i128, ty: NumType) -> Self {
        Self {
            concrete: Concrete::Int { val, ty },
            prov: Provenance::Symbolic {
                sym_id,
                label: label.into(),
            },
            sym_bounds: Some(ty.bounds()),
            tainted: true,
        }
    }

    #[inline]
    pub fn float_val(val: f64, ty: NumType) -> Self {
        Self {
            concrete: Concrete::Float { val, ty },
            prov: Provenance::Concrete,
            sym_bounds: None,
            tainted: false,
        }
    }

    #[inline]
    pub fn sym_float(sym_id: SymId, label: impl Into<String>, val: f64, ty: NumType) -> Self {
        Self {
            concrete: Concrete::Float { val, ty },
            prov: Provenance::Symbolic {
                sym_id,
                label: label.into(),
            },
            sym_bounds: Some(ty.bounds()),
            tainted: true,
        }
    }

    #[inline]
    pub fn str_val(s: impl Into<String>) -> Self {
        Self {
            concrete: Concrete::Str(s.into()),
            prov: Provenance::Concrete,
            sym_bounds: None,
            tainted: false,
        }
    }

    #[inline]
    pub fn sym_str(
        sym_id: SymId,
        label: impl Into<String>,
        concrete_probe: impl Into<String>,
    ) -> Self {
        Self {
            concrete: Concrete::Str(concrete_probe.into()),
            prov: Provenance::Symbolic {
                sym_id,
                label: label.into(),
            },
            sym_bounds: None,
            tainted: true,
        }
    }

    #[inline]
    pub fn ptr(region: RegionId, offset: i128) -> Self {
        Self {
            concrete: Concrete::Ptr { region, offset },
            prov: Provenance::Concrete,
            sym_bounds: None,
            tainted: false,
        }
    }

    #[inline]
    pub fn obj(id: ObjId) -> Self {
        Self {
            concrete: Concrete::Obj(id),
            prov: Provenance::Concrete,
            sym_bounds: None,
            tainted: false,
        }
    }

    #[inline]
    pub fn is_symbolic(&self) -> bool {
        matches!(self.prov, Provenance::Symbolic { .. }) || self.tainted
    }

    #[inline]
    pub fn is_unknown(&self) -> bool {
        matches!(self.concrete, Concrete::Unknown)
    }

    #[inline]
    pub fn as_int(&self) -> Option<(i128, NumType)> {
        match self.concrete {
            Concrete::Int { val, ty } => Some((val, ty)),
            Concrete::Bool(b) => Some((i128::from(b), NumType::I32)),
            _ => None,
        }
    }

    #[inline]
    pub fn as_bool(&self) -> Option<bool> {
        match self.concrete {
            Concrete::Bool(b) => Some(b),
            Concrete::Int { val, .. } => Some(val != 0),
            Concrete::Null => Some(false),
            Concrete::Ptr { .. } => Some(true),
            Concrete::Str(ref s) => Some(!s.is_empty() && s != "0"),
            _ => None,
        }
    }

    #[inline]
    pub fn as_str(&self) -> Option<&str> {
        match &self.concrete {
            Concrete::Str(s) => Some(s.as_str()),
            _ => None,
        }
    }

    #[inline]
    pub fn to_display_string(&self) -> Option<String> {
        match &self.concrete {
            Concrete::Str(s) => Some(s.clone()),
            Concrete::Int { val, .. } => Some(val.to_string()),
            Concrete::Float { val, .. } => Some(val.to_string()),
            Concrete::Bool(b) => Some(if *b { "true" } else { "false" }.to_string()),
            Concrete::Null => Some(String::new()),
            _ => None,
        }
    }
}
