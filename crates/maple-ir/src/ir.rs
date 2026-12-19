//! Maple MIR — Unified Polyglot Low-Level CFG, Place, and Byte-Addressable Memory IR.
//!
//! Pure compiler intermediate representation lowered syntactically from
//! [`ironoak_hir::HirFile`]. Contains zero domain-specific analysis heuristics.

use std::collections::{HashMap, HashSet};

use ironoak_hir::{BinOp, HirImport, UnaryOp};

/// Function-scoped local variable / temporary identifier.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LocalId(pub u32);

impl LocalId {
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Module-scoped global / static variable identifier.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct GlobalId(pub u32);

impl GlobalId {
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Function-scoped basic block identifier (`BlockId(0)` is always the entry block).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BlockId(pub u32);

impl BlockId {
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Module-scoped function identifier.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FnId(pub u32);

impl FnId {
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Language-independent low-level value type.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub enum MirType {
    Void,
    Bool,
    Int {
        bits: u8,
        signed: bool,
    },
    Float {
        bits: u8,
    },
    Ptr {
        elem_bits: Option<u8>,
    },
    Str,
    Aggregate,
    #[default]
    Unknown,
}

impl MirType {
    /// Parses a source-language type annotation string into a canonical [`MirType`].
    pub fn from_type_str(lang: &str, ty: &str) -> Self {
        let trimmed = ty.trim();
        if trimmed.is_empty() {
            return Self::Unknown;
        }

        // Strip trailing nullable `?` (C#, Kotlin, Swift, TS) and C++ references `&` / `&&`.
        let mut s = trimmed.trim_end_matches('?').trim();
        if let Some(stripped) = s.strip_suffix("&&") {
            s = stripped.trim();
        } else if let Some(stripped) = s.strip_suffix('&') {
            s = stripped.trim();
        }
        // Strip leading Rust/Go reference `&` / `&mut ` / `[]` slice prefix.
        if lang == "rust" {
            if let Some(rest) = s.strip_prefix("&mut ") {
                s = rest.trim();
            } else if let Some(rest) = s.strip_prefix('&') {
                s = rest.trim();
            }
        }
        if lang == "go" && s.starts_with('*') {
            let elem = Self::from_type_str(lang, s.trim_start_matches('*'));
            return Self::Ptr {
                elem_bits: elem.byte_width().and_then(|b| u8::try_from(b * 8).ok()),
            };
        }

        // C/C++ function pointer syntax `ret (*)(args)` -> opaque pointer.
        if s.contains("(*") {
            return Self::Ptr { elem_bits: None };
        }

        // Array declarator suffix `T[N]` or `T[]`.
        if let Some(bracket) = s.find('[') {
            let base = s[..bracket].trim();
            if !base.is_empty() {
                let elem = Self::from_type_str(lang, base);
                let elem_bits = elem
                    .byte_width()
                    .filter(|&b| b > 0)
                    .and_then(|b| u8::try_from(b * 8).ok());
                return Self::Ptr { elem_bits };
            }
        }

        // Pointer suffix `T *` / `T**` (C/C++/C# unsafe).
        if let Some(before_star) = s.strip_suffix('*') {
            let base = before_star.trim();
            if base.is_empty() {
                return Self::Ptr { elem_bits: None };
            }
            let elem = Self::from_type_str(lang, base);
            let elem_bits = elem
                .byte_width()
                .filter(|&b| b > 0)
                .and_then(|b| u8::try_from(b * 8).ok());
            return Self::Ptr { elem_bits };
        }

        // Normalize whitespace and strip type qualifiers/storage modifiers.
        let mut tokens: Vec<&str> = Vec::new();
        for tok in s.split_whitespace() {
            match tok {
                "const" | "volatile" | "restrict" | "__restrict" | "__restrict__" | "static"
                | "extern" | "register" | "mutable" | "inline" | "public" | "private"
                | "protected" | "readonly" | "final" | "virtual" | "override" | "abstract"
                | "sealed" | "ref" | "out" | "in" | "params" | "unsafe" | "constexpr"
                | "thread_local" | "typename" => {}
                _ => tokens.push(tok),
            }
        }
        if tokens.is_empty() {
            return Self::Unknown;
        }

        // Check `struct`/`union`/`class`/`enum` prefixes.
        if matches!(tokens[0], "struct" | "union" | "class" | "enum") {
            return Self::Aggregate;
        }

        let joined = tokens.join(" ");
        let norm = joined.as_str();

        // Exact multi-word C/C++ integer combinations.
        match norm {
            "signed char" => {
                return Self::Int {
                    bits: 8,
                    signed: true,
                };
            }
            "unsigned char" => {
                return Self::Int {
                    bits: 8,
                    signed: false,
                };
            }
            "short int" | "signed short" | "signed short int" => {
                return Self::Int {
                    bits: 16,
                    signed: true,
                };
            }
            "unsigned short" | "unsigned short int" => {
                return Self::Int {
                    bits: 16,
                    signed: false,
                };
            }
            "signed int" | "signed" => {
                return Self::Int {
                    bits: 32,
                    signed: true,
                };
            }
            "unsigned int" | "unsigned" => {
                return Self::Int {
                    bits: 32,
                    signed: false,
                };
            }
            "long int"
            | "signed long"
            | "signed long int"
            | "long long"
            | "long long int"
            | "signed long long"
            | "signed long long int" => {
                return Self::Int {
                    bits: 64,
                    signed: true,
                };
            }
            "unsigned long"
            | "unsigned long int"
            | "unsigned long long"
            | "unsigned long long int" => {
                return Self::Int {
                    bits: 64,
                    signed: false,
                };
            }
            "long double" => return Self::Float { bits: 64 },
            "unsigned __int128" => {
                return Self::Int {
                    bits: 128,
                    signed: false,
                };
            }
            _ => {}
        }

        // Strip generic type arguments for base-name classification (e.g., `List<int>` -> `List`).
        let base = norm.split('<').next().unwrap_or(norm).trim();

        match base {
            "void" | "Void" | "unit" | "Unit" | "()" | "None" | "never" | "!" => Self::Void,
            "bool" | "boolean" | "Boolean" | "_Bool" | "BOOL" => Self::Bool,
            "char" => match lang {
                "java" | "csharp" | "kotlin" => Self::Int {
                    bits: 16,
                    signed: false,
                },
                "rust" | "swift" => Self::Int {
                    bits: 32,
                    signed: false,
                },
                _ => Self::Int {
                    bits: 8,
                    signed: true,
                },
            },
            "i8" | "sbyte" | "SByte" | "int8" | "int8_t" | "Int8" | "CHAR" => Self::Int {
                bits: 8,
                signed: true,
            },
            "u8" | "byte" | "Byte" | "uint8" | "uint8_t" | "UInt8" | "BYTE" | "UCHAR" => {
                Self::Int {
                    bits: 8,
                    signed: false,
                }
            }
            "i16" | "short" | "Short" | "int16" | "int16_t" | "Int16" | "SHORT" => Self::Int {
                bits: 16,
                signed: true,
            },
            "u16" | "ushort" | "UShort" | "uint16" | "uint16_t" | "UInt16" | "WORD"
            | "char16_t" | "USHORT" => Self::Int {
                bits: 16,
                signed: false,
            },
            "i32" | "int" | "Int" | "Integer" | "int32" | "int32_t" | "Int32" | "rune"
            | "wchar_t" | "WCHAR" | "INT" => Self::Int {
                bits: 32,
                signed: true,
            },
            "u32" | "uint" | "UInt" | "uint32" | "uint32_t" | "UInt32" | "DWORD" | "char32_t"
            | "UINT" => Self::Int {
                bits: 32,
                signed: false,
            },
            "i64" | "long" | "Long" | "int64" | "int64_t" | "Int64" | "isize" | "ssize_t"
            | "ptrdiff_t" | "intptr_t" | "off_t" | "time_t" | "INT64" => Self::Int {
                bits: 64,
                signed: true,
            },
            "u64" | "ulong" | "ULong" | "uint64" | "uint64_t" | "UInt64" | "usize" | "size_t"
            | "uintptr_t" | "QWORD" | "UINT64" => Self::Int {
                bits: 64,
                signed: false,
            },
            "i128" | "__int128" => Self::Int {
                bits: 128,
                signed: true,
            },
            "u128" => Self::Int {
                bits: 128,
                signed: false,
            },
            "f32" | "float" | "Float" | "float32" | "Single" => Self::Float { bits: 32 },
            "f64" | "double" | "Double" | "float64" | "decimal" | "Decimal" | "number" => {
                Self::Float { bits: 64 }
            }
            "str" | "string" | "String" | "std::string" | "std::wstring" | "std::string_view"
            | "CharSequence" | "NSString" | "StringBuilder" => Self::Str,
            "auto" | "var" | "let" | "any" | "unknown" | "mixed" | "dynamic" | "object"
            | "Object" | "id" | "interface{}" => Self::Unknown,
            "dict" | "list" | "tuple" | "set" | "array" | "Array" | "Vec" | "List" | "Map"
            | "HashMap" | "Dictionary" => Self::Aggregate,
            other => {
                if other.starts_with("std::")
                    || other.contains("::")
                    || other.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                {
                    Self::Aggregate
                } else {
                    Self::Unknown
                }
            }
        }
    }

    /// Returns the storage width in bytes for fixed-width scalar and pointer types.
    #[inline]
    pub const fn byte_width(&self) -> Option<u32> {
        match self {
            Self::Void => Some(0),
            Self::Bool => Some(1),
            Self::Int { bits, .. } | Self::Float { bits } => Some((*bits as u32).div_ceil(8)),
            Self::Ptr { .. } => Some(8),
            Self::Str | Self::Aggregate | Self::Unknown => None,
        }
    }

    #[inline]
    pub const fn is_numeric(&self) -> bool {
        matches!(self, Self::Int { .. } | Self::Float { .. })
    }

    #[inline]
    pub const fn is_int(&self) -> bool {
        matches!(self, Self::Int { .. })
    }

    #[inline]
    pub const fn is_float(&self) -> bool {
        matches!(self, Self::Float { .. })
    }

    /// Returns the exact closed `[min, max]` integer bounds representable by this type.
    #[inline]
    pub const fn int_bounds(&self) -> Option<(i128, i128)> {
        match *self {
            Self::Int { bits, signed: true } => match bits {
                0 => None,
                8 => Some((i8::MIN as i128, i8::MAX as i128)),
                16 => Some((i16::MIN as i128, i16::MAX as i128)),
                32 => Some((i32::MIN as i128, i32::MAX as i128)),
                64 => Some((i64::MIN as i128, i64::MAX as i128)),
                128 => Some((i128::MIN, i128::MAX)),
                b if b < 128 => {
                    let half = 1i128 << (b - 1);
                    Some((-half, half - 1))
                }
                _ => None,
            },
            Self::Int {
                bits,
                signed: false,
            } => match bits {
                0 => None,
                8 => Some((0, u8::MAX as i128)),
                16 => Some((0, u16::MAX as i128)),
                32 => Some((0, u32::MAX as i128)),
                64 => Some((0, u64::MAX as i128)),
                127 => Some((0, i128::MAX)),
                b if b < 127 => Some((0, (1i128 << b) - 1)),
                _ => None,
            },
            _ => None,
        }
    }

    /// Returns the pointee [`MirType`] if `self` is a pointer with known element width.
    #[inline]
    pub const fn pointee_type(&self) -> Self {
        match *self {
            Self::Ptr {
                elem_bits: Some(bits),
            } => Self::Int { bits, signed: true },
            _ => Self::Unknown,
        }
    }
}

/// Storage allocation lifetime and allocator family.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum AllocKind {
    Stack,
    Static,
    Malloc,
    NewScalar,
    NewArray,
    Param,
    Object,
}

/// Unified byte-, field-, union-alias-, index-, and pointer-addressed L-value.
#[derive(Clone, Debug, PartialEq)]
pub enum Place {
    Local(LocalId),
    Global(GlobalId),
    Field {
        base: Box<Place>,
        field: String,
    },
    /// Offset-0 shared storage projection for C/C++ `union` member accesses.
    UnionAlias(Box<Place>),
    Index {
        base: Box<Place>,
        index: Box<Operand>,
    },
    /// Pointer dereference (`*p`, `**pp`, C++ `T&`, and by-ref out-parameters).
    Deref(Box<Place>),
}

impl Place {
    /// Returns the base [`LocalId`] if this place is rooted at a local variable.
    pub fn root_local(&self) -> Option<LocalId> {
        match self {
            Self::Local(id) => Some(*id),
            Self::Global(_) => None,
            Self::Field { base, .. }
            | Self::UnionAlias(base)
            | Self::Index { base, .. }
            | Self::Deref(base) => base.root_local(),
        }
    }

    /// Returns the base [`GlobalId`] if this place is rooted at a global variable.
    pub fn root_global(&self) -> Option<GlobalId> {
        match self {
            Self::Global(id) => Some(*id),
            Self::Local(_) => None,
            Self::Field { base, .. }
            | Self::UnionAlias(base)
            | Self::Index { base, .. }
            | Self::Deref(base) => base.root_global(),
        }
    }

    /// Returns `true` if computing the address of `self` depends on the runtime value
    /// of `Local(id)` (e.g. `&*p`, `&(*p)->next`, `&arr[i]`), as opposed to taking the fixed
    /// storage address of `Local(id)` itself (`&x`, `&u.f`).
    pub fn addr_depends_on_local(&self, id: LocalId) -> bool {
        match self {
            Self::Local(_) | Self::Global(_) => false,
            Self::UnionAlias(inner) => match inner.as_ref() {
                Self::Local(_) | Self::Global(_) => false,
                other => other.uses_local(id),
            },
            Self::Deref(inner) | Self::Field { base: inner, .. } => inner.uses_local(id),
            Self::Index { base, index } => base.uses_local(id) || index.uses_local(id),
        }
    }

    /// Returns `true` if `self` references `Local(id)` anywhere in its base or index operands.
    pub fn uses_local(&self, id: LocalId) -> bool {
        match self {
            Self::Local(loc) => *loc == id,
            Self::Global(_) => false,
            Self::Deref(inner) | Self::UnionAlias(inner) | Self::Field { base: inner, .. } => {
                inner.uses_local(id)
            }
            Self::Index { base, index } => base.uses_local(id) || index.uses_local(id),
        }
    }

    /// Global-variable analogue of [`Self::addr_depends_on_local`].
    pub fn addr_depends_on_global(&self, gid: GlobalId) -> bool {
        match self {
            Self::Local(_) | Self::Global(_) => false,
            Self::UnionAlias(inner) => match inner.as_ref() {
                Self::Local(_) | Self::Global(_) => false,
                other => other.uses_global(gid),
            },
            Self::Deref(inner) | Self::Field { base: inner, .. } => inner.uses_global(gid),
            Self::Index { base, index } => base.uses_global(gid) || index.uses_global(gid),
        }
    }

    /// Returns `true` if `self` references `Global(gid)` anywhere in its base or index operands.
    pub fn uses_global(&self, gid: GlobalId) -> bool {
        match self {
            Self::Global(g) => *g == gid,
            Self::Local(_) => false,
            Self::Deref(inner) | Self::UnionAlias(inner) | Self::Field { base: inner, .. } => {
                inner.uses_global(gid)
            }
            Self::Index { base, index } => base.uses_global(gid) || index.uses_global(gid),
        }
    }
}

/// Atomic value operand used by instructions and terminators.
#[derive(Clone, Debug, PartialEq)]
pub enum Operand {
    Copy(Place),
    ConstInt(i128, MirType),
    ConstFloat(f64, MirType),
    ConstBool(bool),
    ConstStr(String),
    ConstRegex { pattern: String, flags: String },
    ConstNull,
    FnRef(String),
}

impl Operand {
    /// Returns `true` if this operand reads `Local(id)`.
    pub fn uses_local(&self, id: LocalId) -> bool {
        matches!(self, Self::Copy(p) if p.uses_local(id))
    }

    /// Returns `true` if this operand reads `Global(gid)`.
    pub fn uses_global(&self, gid: GlobalId) -> bool {
        matches!(self, Self::Copy(p) if p.uses_global(gid))
    }
}

/// Right-hand side expression evaluated by [`MirInstKind::Assign`].
#[derive(Clone, Debug, PartialEq)]
pub enum Rvalue {
    Use(Operand),
    BinaryOp {
        op: BinOp,
        left: Operand,
        right: Operand,
        ty: MirType,
    },
    UnaryOp {
        op: UnaryOp,
        operand: Operand,
        ty: MirType,
    },
    Cast {
        operand: Operand,
        src_ty: MirType,
        dst_ty: MirType,
    },
    AddrOf(Place),
    /// Strictly unevaluated `sizeof(T)` per ISO C/C++ §6.5.3.4.
    SizeOf(MirType),
    Alloc {
        kind: AllocKind,
        count: Operand,
        elem_bytes: u32,
        class_name: Option<String>,
    },
    StringConcat(Vec<Operand>),
    Format {
        fmt: Operand,
        args: Vec<Operand>,
    },
    ArrayLit(Vec<Operand>),
    MapLit(Vec<(Option<Operand>, Operand)>),
    Closure {
        fn_name: String,
        captures: Vec<LocalId>,
    },
    RawExpr(String),
}

/// Call target classification.
#[derive(Clone, Debug, PartialEq)]
pub enum Callee {
    Direct(String),
    Method { receiver: Operand, method: String },
    Indirect(Operand),
}

/// Instruction payload within a [`BasicBlock`].
#[derive(Clone, Debug, PartialEq)]
pub enum MirInstKind {
    Assign {
        dest: LocalId,
        rvalue: Rvalue,
    },
    Store {
        place: Place,
        value: Operand,
    },
    Call {
        dest: Option<LocalId>,
        callee: Callee,
        args: Vec<Operand>,
        arg_names: Vec<Option<String>>,
        is_new: bool,
    },
    Nop,
}

/// Single MIR instruction with source byte span `[start, end)`.
#[derive(Clone, Debug, PartialEq)]
pub struct MirInst {
    pub kind: MirInstKind,
    pub span: (u32, u32),
}

/// Control-flow terminator closing a [`BasicBlock`].
#[derive(Clone, Debug, PartialEq)]
pub enum MirTerm {
    Goto(BlockId),
    Branch {
        cond: Operand,
        then_bb: BlockId,
        else_bb: BlockId,
        span: (u32, u32),
    },
    Return(Option<Operand>, (u32, u32)),
    Unreachable,
}

impl MirTerm {
    /// Returns the outgoing successor blocks in deterministic order.
    pub fn successors(&self) -> Vec<BlockId> {
        match *self {
            Self::Goto(bb) => vec![bb],
            Self::Branch {
                then_bb, else_bb, ..
            } => {
                if then_bb == else_bb {
                    vec![then_bb]
                } else {
                    vec![then_bb, else_bb]
                }
            }
            Self::Return(..) | Self::Unreachable => Vec::new(),
        }
    }
}

/// Single CFG basic block.
#[derive(Clone, Debug, PartialEq)]
pub struct BasicBlock {
    pub id: BlockId,
    pub insts: Vec<MirInst>,
    pub term: MirTerm,
}

/// Local variable, parameter, or compiler temporary in a [`MirFn`].
#[derive(Clone, Debug, PartialEq)]
pub struct MirLocal {
    pub id: LocalId,
    pub name: String,
    pub ty: MirType,
    pub type_name: Option<String>,
    pub is_param: bool,
    pub is_ref_param: bool,
    pub is_const: bool,
    pub is_union: bool,
    pub stack_array_len: Option<u32>,
    pub span: (u32, u32),
}

/// Module-level global or static storage binding.
#[derive(Clone, Debug, PartialEq)]
pub struct MirGlobal {
    pub id: GlobalId,
    pub name: String,
    pub ty: MirType,
    pub init_const: Option<Operand>,
    pub is_const: bool,
    pub is_static: bool,
    pub is_static_array: bool,
    pub is_union: bool,
    pub span: (u32, u32),
}

/// Class, struct, or record metadata lowered from [`ironoak_hir::HirClass`].
#[derive(Clone, Debug, PartialEq)]
pub struct MirClass {
    pub name: String,
    pub bases: Vec<String>,
    pub fields: Vec<(String, MirType, Option<Operand>)>,
    pub ctor_name: Option<String>,
    pub methods: Vec<String>,
    pub span: (u32, u32),
}

/// Lowered function, method, constructor, closure, or `<module>` entry routine.
#[derive(Clone, Debug, PartialEq)]
pub struct MirFn {
    pub id: FnId,
    pub file_id: u32,
    pub name: String,
    pub class_name: Option<String>,
    pub qualified_name: String,
    pub params: Vec<LocalId>,
    pub return_ty: MirType,
    pub annotations: Vec<String>,
    pub is_method: bool,
    pub is_constructor: bool,
    pub is_async: bool,
    pub is_test: bool,
    pub locals: Vec<MirLocal>,
    pub blocks: Vec<BasicBlock>,
    pub span: (u32, u32),
}

impl MirFn {
    /// Computes the reverse post-order (RPO) of all blocks reachable from `BlockId(0)`.
    pub fn rpo_order(&self) -> Vec<BlockId> {
        let n = self.blocks.len();
        if n == 0 {
            return Vec::new();
        }
        let mut visited = vec![false; n];
        let mut postorder = Vec::with_capacity(n);
        // Iterative DFS stack: `(block_idx, next_succ_idx)`.
        let mut stack: Vec<(usize, u8)> = Vec::with_capacity(n);
        visited[0] = true;
        stack.push((0, 0));

        while let Some((idx, step)) = stack.last_mut() {
            let b_idx = *idx;
            let next_succ = match (&self.blocks[b_idx].term, *step) {
                (MirTerm::Goto(target), 0) => {
                    *step = 1;
                    Some(target.index())
                }
                (MirTerm::Branch { then_bb, .. }, 0) => {
                    *step = 1;
                    Some(then_bb.index())
                }
                (MirTerm::Branch { else_bb, .. }, 1) => {
                    *step = 2;
                    Some(else_bb.index())
                }
                _ => None,
            };

            if let Some(succ) = next_succ {
                if succ < n && !visited[succ] {
                    visited[succ] = true;
                    stack.push((succ, 0));
                }
            } else {
                stack.pop();
                postorder.push(BlockId(b_idx as u32));
            }
        }

        postorder.reverse();
        postorder
    }

    /// Computes predecessor lists indexed by `BlockId::index()`.
    pub fn predecessors(&self) -> Vec<Vec<BlockId>> {
        let n = self.blocks.len();
        let mut preds = vec![Vec::new(); n];
        for bb in &self.blocks {
            for succ in bb.term.successors() {
                let si = succ.index();
                if si < n && !preds[si].contains(&bb.id) {
                    preds[si].push(bb.id);
                }
            }
        }
        preds
    }
}

/// Complete MIR compilation unit for a single source file.
#[derive(Clone, Debug, PartialEq)]
pub struct MirModule {
    pub file_id: u32,
    pub path: String,
    pub language: &'static str,
    pub imports: Vec<HirImport>,
    pub globals: Vec<MirGlobal>,
    pub unions: HashSet<String>,
    pub classes: Vec<MirClass>,
    pub functions: Vec<MirFn>,
    pub defines: HashMap<String, String>,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mir_type_parsing_and_bounds() {
        assert_eq!(
            MirType::from_type_str("c", "char *"),
            MirType::Ptr { elem_bits: Some(8) }
        );
        assert_eq!(
            MirType::from_type_str("c", "void *"),
            MirType::Ptr { elem_bits: None }
        );
        assert_eq!(
            MirType::from_type_str("c", "unsigned int"),
            MirType::Int {
                bits: 32,
                signed: false
            }
        );
        assert_eq!(
            MirType::from_type_str("cpp", "const char * &"),
            MirType::Ptr { elem_bits: Some(8) }
        );
        assert_eq!(
            MirType::from_type_str("c", "int").int_bounds(),
            Some((i32::MIN as i128, i32::MAX as i128))
        );
        assert_eq!(
            MirType::from_type_str("c", "unsigned char").int_bounds(),
            Some((0, 255))
        );
        assert_eq!(
            MirType::from_type_str("c", "uint64_t").int_bounds(),
            Some((0, u64::MAX as i128))
        );
        assert_eq!(MirType::from_type_str("c", "double").byte_width(), Some(8));
        assert!(MirType::from_type_str("c", "float").is_float());
        assert!(MirType::from_type_str("c", "int").is_int());
        assert!(MirType::from_type_str("c", "int").is_numeric());
    }

    #[test]
    fn rpo_and_predecessors_diamond_cfg() {
        let f = MirFn {
            id: FnId(0),
            file_id: 0,
            name: "f".into(),
            class_name: None,
            qualified_name: "f".into(),
            params: vec![],
            return_ty: MirType::Void,
            annotations: vec![],
            is_method: false,
            is_constructor: false,
            is_async: false,
            is_test: false,
            locals: vec![],
            blocks: vec![
                BasicBlock {
                    id: BlockId(0),
                    insts: vec![],
                    term: MirTerm::Branch {
                        cond: Operand::ConstBool(true),
                        then_bb: BlockId(1),
                        else_bb: BlockId(2),
                        span: (0, 0),
                    },
                },
                BasicBlock {
                    id: BlockId(1),
                    insts: vec![],
                    term: MirTerm::Goto(BlockId(3)),
                },
                BasicBlock {
                    id: BlockId(2),
                    insts: vec![],
                    term: MirTerm::Goto(BlockId(3)),
                },
                BasicBlock {
                    id: BlockId(3),
                    insts: vec![],
                    term: MirTerm::Return(None, (0, 0)),
                },
            ],
            span: (0, 0),
        };

        let rpo = f.rpo_order();
        assert_eq!(rpo.len(), 4);
        assert_eq!(rpo[0], BlockId(0));
        assert_eq!(rpo[3], BlockId(3));

        let preds = f.predecessors();
        assert!(preds[0].is_empty());
        assert_eq!(preds[1], vec![BlockId(0)]);
        assert_eq!(preds[2], vec![BlockId(0)]);
        assert_eq!(preds[3], vec![BlockId(1), BlockId(2)]);
    }
}
