//! Unified byte-addressable abstract memory model (`RegionId`, `RegionLife`, `InitState`,
//! `DeallocKind`, `MemoryRegion`, `PtrVal`).

use std::collections::HashMap;

use ironoak_hir::BinOp;

use crate::ir::{AllocKind, MirType};

use super::numeric::NumInterval;
use super::string::StrDomain;
use super::val::MirVal;

/// Maximum concrete array indices stored in [`MemoryRegion::elems`].
pub const MAX_CONCRETE_ELEMS: usize = 64;
/// Maximum live + freed memory regions tracked per [`super::MirState`].
pub const MAX_REGIONS: usize = 256;

/// Unique identifier for an allocated memory region in [`super::MirState::regions`].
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

/// Deallocator family checked against [`MemoryRegion::alloc_kind`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum DeallocKind {
    Free,
    DeleteScalar,
    DeleteArray,
}

/// Abstract memory object backing stack arrays, heap buffers, structs, objects, and unions.
#[derive(Clone, Debug, PartialEq)]
pub struct MemoryRegion {
    pub id: RegionId,
    pub alloc_kind: AllocKind,
    pub life: RegionLife,
    pub init: InitState,
    pub elem_bytes: u32,
    pub cap_elems: Option<NumInterval>,
    pub cap_bytes: Option<NumInterval>,
    pub str_len: Option<NumInterval>,
    pub str_dom: StrDomain,
    pub union_slot: Option<Box<MirVal>>,
    pub fields: HashMap<String, MirVal>,
    pub elems: HashMap<i64, MirVal>,
    pub any_elem: Option<Box<MirVal>>,
    pub class_name: Option<String>,
    pub alloc_span: (u32, u32),
    pub free_span: Option<(u32, u32)>,
}

impl MemoryRegion {
    /// Creates a live [`MemoryRegion`] with optional element and byte capacities.
    pub fn new(
        id: RegionId,
        alloc_kind: AllocKind,
        elem_bytes: u32,
        cap_elems: Option<NumInterval>,
        cap_bytes: Option<NumInterval>,
        alloc_span: (u32, u32),
    ) -> Self {
        let cap_elems = cap_elems.map(|mut cap| {
            cap.sym = Some(format!("__cap__r{}", id.0));
            cap
        });
        Self {
            id,
            alloc_kind,
            life: RegionLife::Alive,
            init: InitState::Uninit,
            elem_bytes: elem_bytes.max(1),
            cap_elems,
            cap_bytes,
            str_len: None,
            str_dom: StrDomain::clean(),
            union_slot: None,
            fields: HashMap::new(),
            elems: HashMap::new(),
            any_elem: None,
            class_name: None,
            alloc_span,
            free_span: None,
        }
    }

    /// Returns the effective element capacity from `cap_elems` or `cap_bytes / elem_bytes`.
    pub fn effective_cap_elems(&self) -> Option<NumInterval> {
        if let Some(cap) = &self.cap_elems {
            let mut out = cap.clone();
            if out.sym.is_none() {
                out.sym = Some(format!("__cap__r{}", self.id.0));
            }
            return Some(out);
        }
        if let Some(bytes) = &self.cap_bytes
            && bytes.is_known
            && self.elem_bytes > 0
        {
            let eb = i128::from(self.elem_bytes);
            let mut out = NumInterval::range(
                bytes.lo / eb,
                bytes.hi / eb,
                MirType::Int {
                    bits: 64,
                    signed: false,
                },
                bytes.external,
            );
            out.sym = Some(format!("__cap__r{}", self.id.0));
            return Some(out);
        }
        None
    }

    /// Returns the ISO C99 `strlen`/`wcslen` interval for this buffer:
    /// - Exact length if initialized from a string literal or explicitly set,
    /// - Otherwise `0 <= strlen <= cap - 1` when element capacity `cap >= 1` is known.
    pub fn strlen_interval(&self, sym: Option<String>) -> NumInterval {
        if let Some(len) = &self.str_len {
            let mut out = len.clone();
            if out.sym.is_none() {
                out.sym = sym;
            }
            return out;
        }
        let size_ty = MirType::Int {
            bits: 64,
            signed: false,
        };
        if let Some(cap) = self.effective_cap_elems()
            && cap.is_known
            && cap.hi >= 1
        {
            let mut iv = NumInterval::range(0, cap.hi - 1, size_ty, cap.external);
            iv.sym = sym;
            return iv;
        }
        let mut iv = NumInterval::range(0, i64::MAX as i128, size_ty, true);
        iv.sym = sym;
        iv
    }

    /// Records a constant NUL-terminated string literal stored into this buffer.
    pub fn set_const_string(&mut self, s: &str) {
        self.str_len = Some(NumInterval::exact(
            s.len() as i128,
            MirType::Int {
                bits: 64,
                signed: false,
            },
        ));
        self.str_dom = StrDomain::constant(s);
        self.init = InitState::Init;
    }

    /// Overwrites the shared offset-0 union cell.
    pub fn write_union(&mut self, val: MirVal) {
        self.str_dom = val.str_dom.clone();
        self.union_slot = Some(Box::new(val));
        self.init = InitState::Init;
    }

    /// Reads the shared offset-0 union cell.
    #[inline]
    pub fn read_union(&self) -> Option<&MirVal> {
        self.union_slot.as_deref()
    }

    /// Writes a named struct/object/map field.
    pub fn write_field(&mut self, name: String, val: MirVal) {
        self.fields.insert(name, val);
        if self.init == InitState::Uninit {
            self.init = InitState::Partial;
        }
    }

    /// Reads a named struct/object/map field.
    #[inline]
    pub fn read_field(&self, name: &str) -> Option<&MirVal> {
        self.fields.get(name)
    }

    /// Writes an array/buffer element at concrete or symbolic index `idx`.
    pub fn write_elem(&mut self, idx: &NumInterval, val: MirVal) {
        if val.str_dom.is_tainted()
            || (!val.ty.is_numeric()
                && (val.str_dom.exact_lit.is_some() || val.str_dom.allowlist.is_some()))
        {
            if self.str_dom.is_unpopulated_clean() {
                self.str_dom = val.str_dom.clone();
            } else {
                self.str_dom = self.str_dom.join(&val.str_dom);
            }
        }
        if let Some(k) = idx.exact_val()
            && let Ok(k64) = i64::try_from(k)
            && (self.elems.len() < MAX_CONCRETE_ELEMS || self.elems.contains_key(&k64))
        {
            self.elems.insert(k64, val.clone());
        }
        self.any_elem = Some(Box::new(match &self.any_elem {
            Some(prev) => prev.join(&val),
            None => val,
        }));
        if self.init == InitState::Uninit {
            self.init = InitState::Partial;
        }
    }

    /// Reads an array/buffer element at concrete or symbolic index `idx`.
    pub fn read_elem(&self, idx: &NumInterval) -> Option<MirVal> {
        if let Some(k) = idx.exact_val()
            && let Ok(k64) = i64::try_from(k)
            && let Some(v) = self.elems.get(&k64)
        {
            return Some(v.clone());
        }
        self.any_elem.as_deref().cloned()
    }

    /// Sound lattice join of two snapshots of the same memory region.
    pub fn join(&self, other: &Self) -> Self {
        let cap_elems = match (&self.cap_elems, &other.cap_elems) {
            (Some(a), Some(b)) => Some(a.join(b)),
            (Some(a), None) | (None, Some(a)) => Some(a.clone()),
            (None, None) => None,
        };
        let cap_bytes = match (&self.cap_bytes, &other.cap_bytes) {
            (Some(a), Some(b)) => Some(a.join(b)),
            (Some(a), None) | (None, Some(a)) => Some(a.clone()),
            (None, None) => None,
        };
        let str_len = match (&self.str_len, &other.str_len) {
            (Some(a), Some(b)) => Some(a.join(b)),
            _ => None,
        };
        let union_slot = match (&self.union_slot, &other.union_slot) {
            (Some(a), Some(b)) => Some(Box::new(a.join(b))),
            (Some(a), None) | (None, Some(a)) => Some(a.clone()),
            (None, None) => None,
        };

        let mut fields = self.fields.clone();
        for (k, v) in &other.fields {
            fields
                .entry(k.clone())
                .and_modify(|prev| *prev = prev.join(v))
                .or_insert_with(|| v.clone());
        }

        let mut elems = self.elems.clone();
        for (&k, v) in &other.elems {
            if let Some(prev) = elems.get_mut(&k) {
                *prev = prev.join(v);
            } else if elems.len() < MAX_CONCRETE_ELEMS {
                elems.insert(k, v.clone());
            }
        }

        let any_elem = match (&self.any_elem, &other.any_elem) {
            (Some(a), Some(b)) => Some(Box::new(a.join(b))),
            (Some(a), None) | (None, Some(a)) => Some(a.clone()),
            (None, None) => None,
        };

        Self {
            id: self.id,
            alloc_kind: self.alloc_kind,
            life: self.life.join(other.life),
            init: self.init.join(other.init),
            elem_bytes: self.elem_bytes.min(other.elem_bytes).max(1),
            cap_elems,
            cap_bytes,
            str_len,
            str_dom: self.str_dom.join(&other.str_dom),
            union_slot,
            fields,
            elems,
            any_elem,
            class_name: self.class_name.clone().or_else(|| other.class_name.clone()),
            alloc_span: self.alloc_span,
            free_span: self.free_span.or(other.free_span),
        }
    }
}

/// Pointer value pointing to a [`MemoryRegion`] at an element offset interval.
#[derive(Clone, Debug, PartialEq)]
pub struct PtrVal {
    pub region: RegionId,
    pub offset_elems: NumInterval,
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
        }
    }

    /// Pointer to `region` displaced by `offset_elems`.
    #[inline]
    pub fn with_offset(region: RegionId, offset_elems: NumInterval) -> Self {
        Self {
            region,
            offset_elems,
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
        }
    }
}
