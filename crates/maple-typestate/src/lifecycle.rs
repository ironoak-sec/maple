//! Memory & OS Resource Lifecycle Algebra (`RegionId`, `RegionLife`, `InitState`,
//! `DeallocKind`, `MemFault`, `PtrVal`, allocator target metadata).

use ironoak_hir::BinOp;
use maple_ir::{AllocKind, LocalId, MirFn, MirInstKind, MirType, Operand, Place, Rvalue};
use maple_value::NumInterval;

/// OS resource-family typestate tags stored on `MemoryRegion::resource_family`.
pub const RES_NONE: u8 = 0;
pub const RES_STDIO_FILE: u8 = 1;
pub const RES_PIPE_FILE: u8 = 2;
pub const RES_POSIX_FD: u8 = 3;
pub const RES_WIN_HANDLE: u8 = 4;

/// Maximum concrete array indices stored in `MemoryRegion::elems`.
pub const MAX_CONCRETE_ELEMS: usize = 64;
/// Maximum live + freed memory regions tracked per `MirState`.
pub const MAX_REGIONS: usize = 256;
/// Maximum alternate candidate regions retained on a joined [`PtrVal`].
pub const MAX_ALT_REGIONS: usize = 4;

/// Unique identifier for an allocated memory region.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct RegionId(pub u32);

impl RegionId {
    #[inline]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Lifetime state of an allocated memory region.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum RegionLife {
    Alive,
    Freed,
    MaybeNull,
}

impl RegionLife {
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Freed, _) | (_, Self::Freed) => Self::Freed,
            (Self::MaybeNull, _) | (_, Self::MaybeNull) => Self::MaybeNull,
            (Self::Alive, Self::Alive) => Self::Alive,
        }
    }
}

/// Initialization state of a local variable or memory region.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum InitState {
    Uninit,
    Partial,
    Init,
}

impl InitState {
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Init, Self::Init) => Self::Init,
            (Self::Uninit, Self::Uninit) => Self::Uninit,
            _ => Self::Partial,
        }
    }
}

/// Deallocator family checked against `MemoryRegion::alloc_kind`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum DeallocKind {
    Free,
    DeleteScalar,
    DeleteArray,
}

impl DeallocKind {
    /// Returns `true` iff `self` is the exact ISO C/C++ matching deallocator for `alloc_kind`.
    ///
    /// Rejects non-heap regions (`Stack`, `Static`, `Param`, `Object`) and cross-family
    /// mismatches (`free(new)`, `free(new[])`, `delete malloc`, `delete new[]`,
    /// `delete[] malloc`, `delete[] new`).
    #[inline]
    pub const fn matches_alloc(self, alloc_kind: AllocKind) -> bool {
        matches!(
            (alloc_kind, self),
            (AllocKind::Malloc, Self::Free)
                | (AllocKind::NewScalar, Self::DeleteScalar)
                | (AllocKind::NewArray, Self::DeleteArray)
        )
    }

    /// Variant of [`Self::matches_alloc`] for C++ runtime deallocation where `new ClassName()`
    /// is represented as [`AllocKind::Object`] and may be released only by scalar `delete`.
    #[inline]
    pub const fn matches_alloc_cpp(self, alloc_kind: AllocKind) -> bool {
        self.matches_alloc(alloc_kind)
            || matches!((alloc_kind, self), (AllocKind::Object, Self::DeleteScalar))
    }

    /// Canonical deallocator operator/function name for diagnostics.
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Free => "free",
            Self::DeleteScalar => "delete",
            Self::DeleteArray => "delete[]",
        }
    }
}

/// Sound memory-safety fault detected during place read, write, or deallocation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MemFault {
    NullDeref {
        span: (u32, u32),
        desc: String,
    },
    UseAfterFree {
        span: (u32, u32),
        free_span: Option<(u32, u32)>,
        desc: String,
    },
    DoubleFree {
        span: (u32, u32),
        free_span: Option<(u32, u32)>,
    },
    InvalidFree {
        span: (u32, u32),
        kind: AllocKind,
    },
    OobRead {
        span: (u32, u32),
        desc: String,
    },
    BufferOverflow {
        span: (u32, u32),
        desc: String,
    },
    UninitializedRead {
        span: (u32, u32),
        var_name: String,
    },
}

/// Pointer value pointing to a memory region at an element offset interval,
/// optionally retaining alternate candidate regions from CFG pointer joins.
#[derive(Clone, Debug, PartialEq)]
pub struct PtrVal {
    pub region: RegionId,
    pub offset_elems: NumInterval,
    pub alt_regions: Vec<RegionId>,
}

impl PtrVal {
    /// Base pointer to offset `0` of `region`.
    #[inline]
    pub fn new(region: RegionId) -> Self {
        Self {
            region,
            offset_elems: NumInterval::exact(
                0,
                MirType::Int {
                    bits: 64,
                    signed: true,
                },
            ),
            alt_regions: Vec::new(),
        }
    }

    /// Pointer to `region` displaced by `offset_elems`.
    #[inline]
    pub fn with_offset(region: RegionId, offset_elems: NumInterval) -> Self {
        Self {
            region,
            offset_elems,
            alt_regions: Vec::new(),
        }
    }

    /// Sound commutative, associative, idempotent join of two pointers across CFG merges.
    pub fn join(&self, other: &Self) -> Self {
        let primary = self.region.min(other.region);
        let mut alts: Vec<RegionId> = Vec::new();
        for r in self.all_regions().chain(other.all_regions()) {
            if r != primary && !alts.contains(&r) {
                alts.push(r);
            }
        }
        alts.sort_unstable();
        alts.truncate(MAX_ALT_REGIONS);
        Self {
            region: primary,
            offset_elems: self.offset_elems.join(&other.offset_elems),
            alt_regions: alts,
        }
    }

    /// Iterates over the primary region followed by any alternate joined regions.
    #[inline]
    pub fn all_regions(&self) -> impl Iterator<Item = RegionId> + '_ {
        std::iter::once(self.region).chain(self.alt_regions.iter().copied())
    }

    /// Remaps primary and alternate [`RegionId`]s through `map` while preserving canonical order.
    pub fn remap(&mut self, map: &[RegionId]) {
        let mut all: Vec<RegionId> = self
            .all_regions()
            .map(|r| map.get(r.index()).copied().unwrap_or(r))
            .collect();
        all.sort_unstable();
        all.dedup();
        if let Some((&first, rest)) = all.split_first() {
            self.region = first;
            self.alt_regions = rest.iter().copied().take(MAX_ALT_REGIONS).collect();
        }
    }

    /// Pointer addition `p + delta`.
    pub fn add_offset(&self, delta: &NumInterval) -> Self {
        let off_ty = MirType::Int {
            bits: 64,
            signed: true,
        };
        let (offset_elems, _) =
            NumInterval::eval_binop(BinOp::Add, &self.offset_elems, delta, off_ty);
        Self {
            region: self.region,
            offset_elems,
            alt_regions: self.alt_regions.clone(),
        }
    }

    /// Pointer subtraction `p - delta`.
    pub fn sub_offset(&self, delta: &NumInterval) -> Self {
        let off_ty = MirType::Int {
            bits: 64,
            signed: true,
        };
        let (offset_elems, _) =
            NumInterval::eval_binop(BinOp::Sub, &self.offset_elems, delta, off_ty);
        Self {
            region: self.region,
            offset_elems,
            alt_regions: self.alt_regions.clone(),
        }
    }

    /// Returns `true` iff the pointer offset interval has a known negative lower bound (`offset < 0`).
    #[inline]
    pub const fn may_be_negative(&self) -> bool {
        self.offset_elems.is_known && self.offset_elems.lo < 0
    }

    /// Returns `true` iff the pointer offset is proven strictly negative (`offset_hi < 0`).
    #[inline]
    pub const fn is_definitely_negative(&self) -> bool {
        self.offset_elems.is_known && self.offset_elems.hi < 0
    }

    /// Returns `true` iff the pointer is known to be displaced away from its base offset `0`.
    #[inline]
    pub fn is_nonzero_offset(&self) -> bool {
        self.offset_elems.exact_val().is_some_and(|off| off != 0)
            || (self.offset_elems.is_known
                && (self.offset_elems.lo > 0 || self.offset_elems.hi < 0))
    }
}

/// Infers `(elem_bytes, opaque_struct_rescale, is_wide_char)` for a C/C++ raw allocator call
/// (`malloc`/`calloc`/`realloc`/`alloca`) from its `size_op` `sizeof(T)` and target local type.
pub fn infer_alloc_target_meta(
    func: &MirFn,
    dest: Option<LocalId>,
    size_op: Option<&Operand>,
) -> (u32, bool, bool) {
    let sizeof_opaque = size_op.is_some_and(|op| operand_has_opaque_sizeof(func, op, 0));
    let mut cast_eb: Option<u32> = None;
    let mut cur = dest;
    for _ in 0..4 {
        let Some(cid) = cur else { break };
        if func
            .locals
            .get(cid.index())
            .is_some_and(|l| !l.name.starts_with("_t"))
        {
            break;
        }
        let mut next: Option<LocalId> = None;
        'scan: for bb in &func.blocks {
            for inst in &bb.insts {
                match &inst.kind {
                    MirInstKind::Assign {
                        dest: d,
                        rvalue:
                            Rvalue::Cast {
                                operand: Operand::Copy(Place::Local(s)),
                                dst_ty,
                                ..
                            },
                    } if *s == cid => {
                        if let Some(w) = dst_ty.pointee_type().byte_width().filter(|&b| b > 0) {
                            cast_eb = Some(w);
                        }
                        next = Some(*d);
                        break 'scan;
                    }
                    MirInstKind::Assign {
                        dest: d,
                        rvalue: Rvalue::Use(Operand::Copy(Place::Local(s))),
                    }
                    | MirInstKind::Store {
                        place: Place::Local(d),
                        value: Operand::Copy(Place::Local(s)),
                    } if *s == cid => {
                        next = Some(*d);
                        break 'scan;
                    }
                    _ => {}
                }
            }
        }
        if next.is_none() {
            break;
        }
        cur = next;
    }
    let loc = cur.and_then(|id| func.locals.get(id.index()));
    let loc_eb = loc.and_then(|l| l.ty.pointee_type().byte_width().filter(|&b| b > 0));
    let tname = loc.and_then(|l| l.type_name.as_deref());
    let wide = tname.is_some_and(is_wide_char_type_name);
    if let Some(eb) = cast_eb.or(loc_eb) {
        return (eb.max(1), false, wide);
    }
    if tname.is_some_and(is_opaque_struct_ptr_type_name) {
        return if sizeof_opaque {
            (8, false, false)
        } else {
            (1, true, false)
        };
    }
    (1, sizeof_opaque, wide)
}

fn operand_has_opaque_sizeof(func: &MirFn, op: &Operand, depth: u8) -> bool {
    if depth >= 2 {
        return false;
    }
    let Operand::Copy(Place::Local(id)) = op else {
        return false;
    };
    for bb in &func.blocks {
        for inst in &bb.insts {
            if let MirInstKind::Assign { dest, rvalue } = &inst.kind
                && *dest == *id
            {
                return match rvalue {
                    Rvalue::SizeOf(ty) => ty.byte_width().is_none(),
                    Rvalue::BinaryOp {
                        op: BinOp::Mul,
                        left,
                        right,
                        ..
                    } => {
                        operand_has_opaque_sizeof(func, left, depth + 1)
                            || operand_has_opaque_sizeof(func, right, depth + 1)
                    }
                    Rvalue::Use(inner) | Rvalue::Cast { operand: inner, .. } => {
                        operand_has_opaque_sizeof(func, inner, depth + 1)
                    }
                    _ => false,
                };
            }
        }
    }
    false
}

/// Returns `true` iff a C/C++ type annotation names a wide-character type (`wchar_t`, `WCHAR`, etc.).
pub fn is_wide_char_type_name(raw: &str) -> bool {
    raw.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .any(|t| {
            matches!(
                t,
                "wchar_t"
                    | "WCHAR"
                    | "char16_t"
                    | "char32_t"
                    | "LPWSTR"
                    | "LPCWSTR"
                    | "PWSTR"
                    | "PCWSTR"
            )
        })
}

fn is_opaque_struct_ptr_type_name(raw: &str) -> bool {
    let Some(base) = raw.trim().strip_suffix('*') else {
        return false;
    };
    let toks: Vec<&str> = base
        .split_whitespace()
        .filter(|t| {
            !matches!(
                *t,
                "const"
                    | "volatile"
                    | "restrict"
                    | "static"
                    | "extern"
                    | "struct"
                    | "class"
                    | "union"
            )
        })
        .collect();
    !toks.is_empty()
        && !toks.iter().any(|t| {
            matches!(
                *t,
                "void"
                    | "char"
                    | "signed"
                    | "unsigned"
                    | "int8_t"
                    | "uint8_t"
                    | "bool"
                    | "_Bool"
                    | "CHAR"
                    | "UCHAR"
                    | "BYTE"
            )
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dealloc_kind_matches_alloc_matrix() {
        assert!(DeallocKind::Free.matches_alloc(AllocKind::Malloc));
        assert!(!DeallocKind::Free.matches_alloc(AllocKind::NewScalar));
        assert!(DeallocKind::DeleteScalar.matches_alloc(AllocKind::NewScalar));
        assert!(DeallocKind::DeleteScalar.matches_alloc_cpp(AllocKind::Object));
        assert!(DeallocKind::DeleteArray.matches_alloc(AllocKind::NewArray));
        assert!(!DeallocKind::DeleteArray.matches_alloc(AllocKind::Malloc));
    }

    #[test]
    fn ptr_val_join_and_alt_regions() {
        let i32_ty = MirType::Int {
            bits: 32,
            signed: true,
        };
        let p0 = PtrVal::new(RegionId(2));
        let p1 = PtrVal::new(RegionId(0)).add_offset(&NumInterval::exact(3, i32_ty));
        let pj = p0.join(&p1);
        assert_eq!(pj, p1.join(&p0));
        assert_eq!(pj.region, RegionId(0));
        assert_eq!(pj.alt_regions, vec![RegionId(2)]);
        assert_eq!(
            pj.all_regions().collect::<Vec<_>>(),
            vec![RegionId(0), RegionId(2)]
        );
    }
}
