//! Unified byte-addressable abstract memory model (`RegionId`, `RegionLife`, `InitState`,
//! `DeallocKind`, `MemoryRegion`, `PtrVal`).

use std::collections::HashMap;

use ironoak_hir::BinOp;

use crate::ir::{AllocKind, LocalId, MirFn, MirInstKind, MirType, Operand, Place, Rvalue};

use super::MemFault;
use super::numeric::NumInterval;
use super::string::StrDomain;
use super::val::MirVal;

/// OS resource-family typestate tags stored on [`MemoryRegion::resource_family`].
pub const RES_NONE: u8 = 0;
pub const RES_STDIO_FILE: u8 = 1;
pub const RES_PIPE_FILE: u8 = 2;
pub const RES_POSIX_FD: u8 = 3;
pub const RES_WIN_HANDLE: u8 = 4;

/// Maximum concrete array indices stored in [`MemoryRegion::elems`].
pub const MAX_CONCRETE_ELEMS: usize = 64;
/// Maximum live + freed memory regions tracked per [`super::MirState`].
pub const MAX_REGIONS: usize = 256;
/// Maximum alternate candidate regions retained on a joined [`PtrVal`].
pub const MAX_ALT_REGIONS: usize = 4;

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
    pub non_nul_prefix: Option<i128>,
    pub init_elems_hi: Option<i128>,
    pub init_elems_sym: Option<String>,
    pub is_alloca: bool,
    pub is_wide_char: bool,
    pub resource_family: u8,
    pub str_dom: StrDomain,
    pub union_slot: Option<Box<MirVal>>,
    pub fields: HashMap<String, MirVal>,
    pub elems: HashMap<i64, MirVal>,
    pub any_elem: Option<Box<MirVal>>,
    pub class_name: Option<String>,
    pub alloc_span: (u32, u32),
    pub free_span: Option<(u32, u32)>,
    /// Denning-Dolev-Yao confidentiality may-bits stored orthogonally from memory elements.
    pub conf_may: u64,
    /// Must-safe confidentiality declassification flag (AND-joined across CFG merges).
    pub conf_decl: bool,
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
            non_nul_prefix: None,
            init_elems_hi: None,
            init_elems_sym: None,
            is_alloca: false,
            is_wide_char: false,
            resource_family: RES_NONE,
            str_dom: StrDomain::clean(),
            union_slot: None,
            fields: HashMap::new(),
            elems: HashMap::new(),
            any_elem: None,
            class_name: None,
            alloc_span,
            free_span: None,
            conf_may: 0,
            conf_decl: false,
        }
    }

    /// Returns the effective element capacity from `cap_elems` and/or `cap_bytes / elem_bytes`,
    /// guaranteeing the returned element count never exceeds what physically fits in `cap_bytes`.
    pub fn effective_cap_elems(&self) -> Option<NumInterval> {
        let size_ty = MirType::Int {
            bits: 64,
            signed: false,
        };
        let from_bytes = if let Some(bytes) = &self.cap_bytes
            && bytes.is_known
            && self.elem_bytes > 0
        {
            let eb = i128::from(self.elem_bytes);
            let mut out = NumInterval::range(
                bytes.lo / eb,
                bytes.hi / eb,
                size_ty.clone(),
                bytes.external,
            );
            out.sym = Some(format!("__cap__r{}", self.id.0));
            Some(out)
        } else {
            None
        };

        if let Some(cap) = &self.cap_elems {
            let mut out = cap.clone();
            if let Some(fb) = &from_bytes
                && out.is_known
                && self.elem_bytes > 1
            {
                // Byte capacity is an upper bound on how many `elem_bytes`-wide elements fit.
                out.lo = out.lo.min(fb.lo);
                out.hi = out.hi.min(fb.hi);
                if out.lo > out.hi {
                    out.lo = out.hi;
                }
            }
            if out.sym.is_none() {
                out.sym = Some(format!("__cap__r{}", self.id.0));
            }
            return Some(out);
        }
        from_bytes
    }

    /// Returns the effective byte capacity from `cap_bytes`, or `cap_elems * elem_bytes`.
    pub fn effective_cap_bytes(&self) -> Option<NumInterval> {
        if let Some(bytes) = &self.cap_bytes {
            return Some(bytes.clone());
        }
        if let Some(elems) = &self.cap_elems
            && elems.is_known
            && self.elem_bytes > 0
        {
            let eb = i128::from(self.elem_bytes);
            return Some(NumInterval::range(
                elems.lo.saturating_mul(eb),
                elems.hi.saturating_mul(eb),
                MirType::Int {
                    bits: 64,
                    signed: false,
                },
                elems.external,
            ));
        }
        None
    }

    /// Rescales a raw byte allocation (`elem_bytes == 1`) to typed element width `new_elem_bytes`
    /// (e.g. `(int *)malloc(10)` -> `elem_bytes = 4`, `cap_elems = 2`, `cap_bytes = 10`).
    pub fn rescale_elem_bytes(&mut self, new_elem_bytes: u32) {
        if self.elem_bytes != 1 || new_elem_bytes <= 1 {
            return;
        }
        self.elem_bytes = new_elem_bytes;
        if let Some(ref cb) = self.cap_bytes
            && cb.is_known
        {
            let eb = i128::from(new_elem_bytes);
            let mut elems = NumInterval::range(
                cb.lo / eb,
                cb.hi / eb,
                MirType::Int {
                    bits: 64,
                    signed: false,
                },
                cb.external,
            );
            elems.sym = Some(format!("__cap__r{}", self.id.0));
            self.cap_elems = Some(elems);
        }
    }

    /// Rescales a raw byte allocation (`elem_bytes == 1`) for an opaque struct/class pointer
    /// whose `sizeof(T)` is modeled as `struct_bytes` (typically `8`) when the byte capacity
    /// is a positive exact multiple of `struct_bytes`.
    pub fn rescale_opaque_struct_if_multiple(&mut self, struct_bytes: u32) {
        if self.elem_bytes != 1 || struct_bytes <= 1 {
            return;
        }
        let sb = i128::from(struct_bytes);
        if let Some(ref cb) = self.cap_bytes
            && cb.is_known
            && cb.lo >= sb
            && cb.lo % sb == 0
            && cb.hi % sb == 0
        {
            self.rescale_elem_bytes(struct_bytes);
        }
    }

    /// Updates initialization, wide-character provenance, non-NUL prefix length, and exact
    /// string length for ISO C `memset`/`wmemset`.
    pub fn record_memset(
        &mut self,
        fill_val: Option<i128>,
        count: &NumInterval,
        is_wide: bool,
        at_base: bool,
    ) {
        let u64_ty = MirType::Int {
            bits: 64,
            signed: false,
        };
        self.init = InitState::Init;
        if is_wide {
            self.is_wide_char = true;
        }
        if !count.is_known || count.lo < 0 {
            return;
        }
        if fill_val == Some(0) {
            if at_base {
                self.non_nul_prefix = Some(0);
                self.str_len = Some(NumInterval::exact(0, u64_ty));
                self.str_dom = StrDomain::constant("");
            }
            return;
        }
        let eb = i128::from(self.elem_bytes.max(1));
        let elem_cnt = if is_wide || eb <= 1 {
            count.clone()
        } else {
            NumInterval::range(count.lo / eb, count.hi / eb, u64_ty, count.external)
        };
        if at_base {
            if fill_val.is_some_and(|ch| ch != 0) && elem_cnt.lo > 0 {
                self.non_nul_prefix = Some(elem_cnt.lo);
            }
            self.str_len = Some(elem_cnt);
        }
    }

    /// Advances `init_elems_hi` (and promotes `InitState::Init` when full) using the
    /// relational loop-induction invariant `∀k ∈ [0, idx_var): elem[k] initialized`
    /// whenever `idx_var`'s lower bound rises on a loop-exit branch refinement.
    pub fn advance_init_from_sym_bound(&mut self, sym: &str, lo: i128) {
        if self.init == InitState::Init || lo <= 0 {
            return;
        }
        if self.init_elems_sym.as_deref() == Some(sym) {
            let hi = lo - 1;
            self.init_elems_hi = Some(self.init_elems_hi.map_or(hi, |prev| prev.max(hi)));
            if let Some(cap) = self.effective_cap_elems()
                && let Some(c) = cap.exact_val()
                && c > 0
                && self.init_elems_hi.is_some_and(|h| h >= c - 1)
            {
                self.init = InitState::Init;
            }
        }
    }

    /// Checks whether reading an element at `idx` from an `alloca`-backed stack region
    /// reads uninitialized memory (`CWE-457`).
    pub fn check_elem_init(&self, idx: &NumInterval, span: (u32, u32)) -> Option<MemFault> {
        if !self.is_alloca || self.alloc_kind != AllocKind::Stack {
            return None;
        }
        match self.init {
            InitState::Init => None,
            InitState::Uninit => Some(MemFault::UninitializedRead {
                span,
                var_name: format!("alloca#{}", self.id.0),
            }),
            InitState::Partial => {
                if !idx.is_known || idx.lo < 0 {
                    return None;
                }
                if let Some(k) = idx.exact_val()
                    && let Ok(k64) = i64::try_from(k)
                    && self.elems.contains_key(&k64)
                {
                    return None;
                }
                if self.init_elems_hi.is_none_or(|hi| idx.hi > hi) {
                    Some(MemFault::UninitializedRead {
                        span,
                        var_name: format!("alloca#{}", self.id.0),
                    })
                } else {
                    None
                }
            }
        }
    }

    /// Scales an element offset interval by `self.elem_bytes` into a signed byte offset interval.
    pub fn byte_offset_of(&self, elem_offset: &NumInterval) -> NumInterval {
        let eb = i128::from(self.elem_bytes.max(1));
        let off_ty = MirType::Int {
            bits: 64,
            signed: true,
        };
        if !elem_offset.is_known {
            return NumInterval::top(off_ty, elem_offset.external);
        }
        NumInterval::range(
            elem_offset.lo.saturating_mul(eb),
            elem_offset.hi.saturating_mul(eb),
            off_ty,
            elem_offset.external,
        )
    }

    /// Returns the remaining byte capacity starting from `ptr` (`cap_bytes - ptr_byte_offset`),
    /// clamped to `0` when `ptr` is already past the end of the region.
    pub fn remaining_cap_bytes(&self, ptr: &PtrVal) -> Option<NumInterval> {
        let cap_b = self.effective_cap_bytes()?;
        if !cap_b.is_known {
            return Some(cap_b);
        }
        if ptr.offset_elems.exact_val() == Some(0) {
            return Some(cap_b);
        }
        if !ptr.offset_elems.is_known || ptr.offset_elems.lo < 0 {
            return Some(cap_b);
        }
        let off_b = self.byte_offset_of(&ptr.offset_elems);
        let lo = cap_b.lo.saturating_sub(off_b.hi).max(0);
        let hi = cap_b.hi.saturating_sub(off_b.lo).max(0);
        Some(NumInterval::range(
            lo.min(hi),
            hi,
            MirType::Int {
                bits: 64,
                signed: false,
            },
            cap_b.external || off_b.external,
        ))
    }

    /// Returns the remaining element capacity starting from `ptr` (`cap_elems - ptr_elem_offset`),
    /// clamped to `0` when `ptr` is already past the end of the region.
    pub fn remaining_cap_elems(&self, ptr: &PtrVal) -> Option<NumInterval> {
        let cap_e = self.effective_cap_elems()?;
        if !cap_e.is_known {
            return Some(cap_e);
        }
        if ptr.offset_elems.exact_val() == Some(0) {
            return Some(cap_e);
        }
        if !ptr.offset_elems.is_known || ptr.offset_elems.lo < 0 {
            return Some(cap_e);
        }
        let lo = cap_e.lo.saturating_sub(ptr.offset_elems.hi).max(0);
        let hi = cap_e.hi.saturating_sub(ptr.offset_elems.lo).max(0);
        Some(NumInterval::range(
            lo.min(hi),
            hi,
            MirType::Int {
                bits: 64,
                signed: false,
            },
            cap_e.external || ptr.offset_elems.external,
        ))
    }

    /// Returns `true` iff accessing an element at `elem_idx` definitely or potentially violates
    /// physical byte bounds (`elem_idx < 0` or `(elem_idx + 1) * elem_bytes > cap_bytes`).
    pub fn elem_access_exceeds_bytes(&self, elem_idx: &NumInterval) -> bool {
        if elem_idx.is_known && elem_idx.lo < 0 {
            return true;
        }
        let Some(cap_b) = self.effective_cap_bytes() else {
            return false;
        };
        if !cap_b.is_known {
            return false;
        }
        if !elem_idx.is_known {
            return elem_idx.external;
        }
        let eb = i128::from(self.elem_bytes.max(1));
        let end_byte = elem_idx.hi.saturating_add(1).saturating_mul(eb);
        end_byte > cap_b.hi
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
        let nul_pos = s.bytes().position(|b| b == 0).unwrap_or(s.len()) as i128;
        self.str_len = Some(NumInterval::exact(
            nul_pos,
            MirType::Int {
                bits: 64,
                signed: false,
            },
        ));
        self.non_nul_prefix = Some(nul_pos);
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
        let u64_ty = MirType::Int {
            bits: 64,
            signed: false,
        };
        // ISO C99 NUL-termination algebra: writing concrete `0` (`'\0'` / `L'\0'`) at concrete
        // index `k >= 0` on a raw C/C++ buffer (never a high-level `AllocKind::Object` array)
        // establishes exact `str_len == 0` when `k == 0`, or exact `str_len == k` when all `k`
        // preceding elements are proven non-NUL (`non_nul_prefix >= k`).
        let is_raw_char_buf = self.alloc_kind != AllocKind::Object && self.elem_bytes <= 4;
        let char_code = is_raw_char_buf.then(|| extract_c_char_code(&val)).flatten();
        let is_char_nul = char_code == Some(0);
        if let Some(k) = idx.exact_val().filter(|&k| k >= 0) {
            if is_char_nul {
                if k == 0 {
                    self.str_len = Some(NumInterval::exact(0, u64_ty));
                    self.non_nul_prefix = Some(0);
                    self.str_dom = StrDomain::constant("");
                    self.init = InitState::Init;
                } else if self.non_nul_prefix.is_some_and(|p| p >= k) {
                    self.str_len = Some(NumInterval::exact(k, u64_ty));
                    self.non_nul_prefix = Some(k);
                }
            } else if char_code.is_none()
                && val.num.may_be_zero()
                && self.non_nul_prefix.is_some_and(|p| p > k)
            {
                self.non_nul_prefix = Some(k);
            }
        }
        // Writing a single clean C character (`buf[k] = 'A'` / `buf[k] = '\0'`) never replaces
        // the whole buffer's `str_dom` with a 1-char literal; only tainted or string-array writes do.
        let is_clean_c_char = char_code.is_some() && !val.str_dom.is_tainted();
        if !is_clean_c_char
            && (val.str_dom.is_tainted()
                || (!val.ty.is_numeric()
                    && (val.str_dom.exact_lit.is_some() || val.str_dom.allowlist.is_some())))
        {
            if self.str_dom.is_unpopulated_clean() {
                self.str_dom = val.str_dom.clone();
            } else {
                self.str_dom = self.str_dom.join(&val.str_dom);
            }
        }
        // Track highest initialized element index & induction-variable symbol for partial-init detection.
        if self.init != InitState::Init && idx.is_known && idx.lo >= 0 {
            let prev_hi = self.init_elems_hi;
            let new_hi = prev_hi.map_or(idx.hi, |p| p.max(idx.hi));
            self.init_elems_hi = Some(new_hi);
            if let Some(ref sym) = idx.sym {
                let extends_prefix = match (prev_hi, self.init_elems_sym.as_deref()) {
                    (None, _) => idx.lo == 0,
                    (Some(p), Some(prev_sym)) => prev_sym == sym.as_str() && idx.lo <= p + 1,
                    _ => false,
                };
                if extends_prefix {
                    self.init_elems_sym = Some(sym.clone());
                }
            }
            if let Some(cap) = self.effective_cap_elems()
                && let Some(c) = cap.exact_val()
                && c > 0
                && new_hi >= c - 1
            {
                self.init = InitState::Init;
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
        let distinct_allocs = self.alloc_kind != other.alloc_kind
            || (self.alloc_span != other.alloc_span
                && self.alloc_span != (0, 0)
                && other.alloc_span != (0, 0));
        let cap_elems = match (&self.cap_elems, &other.cap_elems) {
            (Some(a), Some(b)) => Some(join_capacity_interval(a, b)),
            (Some(_), None) | (None, Some(_)) if distinct_allocs => None,
            (Some(a), None) | (None, Some(a)) => Some(a.clone()),
            (None, None) => None,
        };
        let cap_bytes = match (&self.cap_bytes, &other.cap_bytes) {
            (Some(a), Some(b)) => Some(join_capacity_interval(a, b)),
            (Some(_), None) | (None, Some(_)) if distinct_allocs => None,
            (Some(a), None) | (None, Some(a)) => Some(a.clone()),
            (None, None) => None,
        };
        let str_len = match (&self.str_len, &other.str_len) {
            (Some(a), Some(b)) => Some(a.join(b)),
            _ => None,
        };
        let non_nul_prefix = match (self.non_nul_prefix, other.non_nul_prefix) {
            (Some(a), Some(b)) => Some(a.min(b)),
            _ => None,
        };
        let init_elems_hi = match (self.init_elems_hi, other.init_elems_hi) {
            (Some(a), Some(b)) => Some(a.min(b)),
            _ => None,
        };
        let init_elems_sym = if self.init_elems_sym == other.init_elems_sym {
            self.init_elems_sym.clone()
        } else {
            None
        };
        let resource_family = if self.resource_family == other.resource_family {
            self.resource_family
        } else if self.resource_family == RES_NONE {
            other.resource_family
        } else {
            self.resource_family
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
            non_nul_prefix,
            init_elems_hi,
            init_elems_sym,
            is_alloca: self.is_alloca && other.is_alloca,
            is_wide_char: self.is_wide_char || other.is_wide_char,
            resource_family,
            str_dom: self.str_dom.join(&other.str_dom),
            union_slot,
            fields,
            elems,
            any_elem,
            class_name: self.class_name.clone().or_else(|| other.class_name.clone()),
            alloc_span: self.alloc_span,
            free_span: self.free_span.or(other.free_span),
            conf_may: self.conf_may | other.conf_may,
            conf_decl: self.conf_decl && other.conf_decl,
        }
    }

    /// Remaps all nested [`PtrVal`] region references inside this region using `map`.
    pub fn remap_ptrs(&mut self, map: &[RegionId]) {
        if let Some(u) = self.union_slot.as_deref_mut()
            && let Some(p) = &mut u.ptr
        {
            p.remap(map);
        }
        for v in self.fields.values_mut() {
            if let Some(p) = &mut v.ptr {
                p.remap(map);
            }
        }
        for v in self.elems.values_mut() {
            if let Some(p) = &mut v.ptr {
                p.remap(map);
            }
        }
        if let Some(a) = self.any_elem.as_deref_mut()
            && let Some(p) = &mut a.ptr
        {
            p.remap(map);
        }
    }
}

/// Pointer value pointing to a [`MemoryRegion`] at an element offset interval,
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

/// Conservative lower-envelope capacity join across CFG branches.
///
/// When two incoming paths allocate different capacities for the same region slot
/// (e.g. `alloca(10)` vs `alloca(40)`), the guaranteed-safe capacity is the minimum
/// across paths so out-of-bounds accesses on the undersized path remain detectable.
fn join_capacity_interval(a: &NumInterval, b: &NumInterval) -> NumInterval {
    match (a.is_known, b.is_known) {
        (true, true) => {
            let mut out = NumInterval::range(
                a.lo.min(b.lo),
                a.hi.min(b.hi),
                a.ty.clone(),
                a.external || b.external,
            );
            if a.sym == b.sym {
                out.sym = a.sym.clone();
            }
            out
        }
        (true, false) => {
            let mut out = a.clone();
            out.external |= b.external;
            out
        }
        (false, true) => {
            let mut out = b.clone();
            out.external |= a.external;
            out
        }
        (false, false) => a.join(b),
    }
}

/// Extracts a concrete character code from either a numeric scalar (`0`, `67`)
/// or a single-character C/C++ literal (`'\0'`, `'C'`) lowered as a 1-char `ConstStr`.
pub fn extract_c_char_code(val: &MirVal) -> Option<i128> {
    if val.ptr.is_none()
        && val.ty.is_numeric()
        && let Some(n) = val.num.exact_val()
    {
        return Some(n);
    }
    if let Some(ref s) = val.str_dom.exact_lit {
        let mut chars = s.chars();
        if let (Some(c), None) = (chars.next(), chars.next()) {
            return Some(i128::from(c as u32));
        }
    }
    None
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
mod memory_tests {
    use super::*;

    fn u64_ty() -> MirType {
        MirType::Int {
            bits: 64,
            signed: false,
        }
    }

    fn i32_ty() -> MirType {
        MirType::Int {
            bits: 32,
            signed: true,
        }
    }

    #[test]
    fn wchar_byte_vs_elem_capacity_and_offset_remaining() {
        // `wchar_t buf[100]` -> elem_bytes = 4, cap_elems = 100, cap_bytes = 400
        let reg = MemoryRegion::new(
            RegionId(0),
            AllocKind::Stack,
            4,
            Some(NumInterval::exact(100, u64_ty())),
            None,
            (0, 10),
        );
        assert_eq!(reg.effective_cap_elems().unwrap().exact_val(), Some(100));
        assert_eq!(reg.effective_cap_bytes().unwrap().exact_val(), Some(400));

        // Displaced pointer `buf + 10` leaves 90 wchar_t elements = 360 bytes.
        let p = PtrVal::new(RegionId(0)).add_offset(&NumInterval::exact(10, i32_ty()));
        assert_eq!(reg.remaining_cap_elems(&p).unwrap().exact_val(), Some(90));
        assert_eq!(reg.remaining_cap_bytes(&p).unwrap().exact_val(), Some(360));
        assert!(!p.may_be_negative());
    }

    #[test]
    fn raw_byte_alloc_rescaled_to_int_catches_element_size_mismatch() {
        // `(int *)alloca(10)` -> 10 raw bytes rescaled to elem_bytes = 4 => only 2 ints fit!
        let mut reg = MemoryRegion::new(
            RegionId(1),
            AllocKind::Stack,
            1,
            Some(NumInterval::exact(10, u64_ty())),
            Some(NumInterval::exact(10, u64_ty())),
            (0, 10),
        );
        reg.rescale_elem_bytes(4);
        assert_eq!(reg.elem_bytes, 4);
        assert_eq!(reg.effective_cap_bytes().unwrap().exact_val(), Some(10));
        assert_eq!(reg.effective_cap_elems().unwrap().exact_val(), Some(2));
        assert!(!reg.elem_access_exceeds_bytes(&NumInterval::exact(0, i32_ty())));
        assert!(!reg.elem_access_exceeds_bytes(&NumInterval::exact(1, i32_ty())));
        assert!(reg.elem_access_exceeds_bytes(&NumInterval::exact(2, i32_ty())));
        assert!(reg.elem_access_exceeds_bytes(&NumInterval::exact(9, i32_ty())));
    }

    #[test]
    fn negative_pointer_offset_and_nul_zero_init() {
        let mut reg = MemoryRegion::new(
            RegionId(2),
            AllocKind::Stack,
            1,
            Some(NumInterval::exact(100, u64_ty())),
            Some(NumInterval::exact(100, u64_ty())),
            (0, 10),
        );
        let under = PtrVal::new(RegionId(2)).sub_offset(&NumInterval::exact(8, i32_ty()));
        assert!(under.may_be_negative());
        assert!(under.is_definitely_negative());
        assert!(under.is_nonzero_offset());
        assert!(reg.elem_access_exceeds_bytes(&under.offset_elems));

        // `data[0] = '\0'` initializes empty NUL-terminated string cleanly.
        let char_ty = MirType::Int {
            bits: 8,
            signed: true,
        };
        reg.write_elem(
            &NumInterval::exact(0, i32_ty()),
            MirVal::from_int(0, char_ty),
        );
        assert_eq!(reg.init, InitState::Init);
        assert_eq!(reg.str_len.as_ref().and_then(|iv| iv.exact_val()), Some(0));
        assert_eq!(reg.str_dom.exact_lit.as_deref(), Some(""));
    }

    #[test]
    fn dealloc_kind_matches_alloc_exact_matrix() {
        assert!(DeallocKind::Free.matches_alloc(AllocKind::Malloc));
        assert!(!DeallocKind::Free.matches_alloc(AllocKind::NewScalar));
        assert!(!DeallocKind::Free.matches_alloc(AllocKind::NewArray));
        assert!(!DeallocKind::Free.matches_alloc(AllocKind::Stack));
        assert!(!DeallocKind::Free.matches_alloc(AllocKind::Static));

        assert!(DeallocKind::DeleteScalar.matches_alloc(AllocKind::NewScalar));
        assert!(DeallocKind::DeleteScalar.matches_alloc_cpp(AllocKind::Object));
        assert!(!DeallocKind::DeleteScalar.matches_alloc(AllocKind::Malloc));
        assert!(!DeallocKind::DeleteScalar.matches_alloc(AllocKind::NewArray));
        assert!(!DeallocKind::DeleteScalar.matches_alloc(AllocKind::Stack));

        assert!(DeallocKind::DeleteArray.matches_alloc(AllocKind::NewArray));
        assert!(!DeallocKind::DeleteArray.matches_alloc(AllocKind::Malloc));
        assert!(!DeallocKind::DeleteArray.matches_alloc(AllocKind::NewScalar));
        assert!(!DeallocKind::DeleteArray.matches_alloc(AllocKind::Object));
        assert!(!DeallocKind::DeleteArray.matches_alloc(AllocKind::Stack));
    }

    #[test]
    fn region_capacity_join_preserves_undersized_branch_and_ptr_alt_regions() {
        let small = MemoryRegion::new(
            RegionId(1),
            AllocKind::Stack,
            4,
            Some(NumInterval::exact(2, u64_ty())),
            Some(NumInterval::exact(10, u64_ty())),
            (0, 10),
        );
        let big = MemoryRegion::new(
            RegionId(1),
            AllocKind::Stack,
            4,
            Some(NumInterval::exact(10, u64_ty())),
            Some(NumInterval::exact(40, u64_ty())),
            (10, 20),
        );
        let joined_ab = small.join(&big);
        let joined_ba = big.join(&small);
        assert_eq!(
            joined_ab.effective_cap_elems().unwrap().exact_val(),
            Some(2)
        );
        assert_eq!(
            joined_ab.effective_cap_bytes().unwrap().exact_val(),
            Some(10)
        );
        assert_eq!(
            joined_ab.effective_cap_elems().unwrap().exact_val(),
            joined_ba.effective_cap_elems().unwrap().exact_val()
        );
        assert!(joined_ab.elem_access_exceeds_bytes(&NumInterval::exact(2, i32_ty())));

        let p0 = PtrVal::new(RegionId(2));
        let p1 = PtrVal::new(RegionId(0)).add_offset(&NumInterval::exact(3, i32_ty()));
        let pj = p0.join(&p1);
        assert_eq!(pj, p1.join(&p0));
        assert_eq!(pj.region, RegionId(0));
        assert_eq!(pj.alt_regions, vec![RegionId(2)]);
        assert_eq!(
            pj.all_regions().collect::<Vec<_>>(),
            vec![RegionId(0), RegionId(2)]
        );
        assert_eq!(pj.offset_elems.lo, 0);
        assert_eq!(pj.offset_elems.hi, 3);
    }

    #[test]
    fn memset_nul_prefix_algebra_and_opaque_struct_rescaling() {
        let char_ty = MirType::Int {
            bits: 8,
            signed: true,
        };
        let mut reg = MemoryRegion::new(
            RegionId(3),
            AllocKind::Stack,
            1,
            Some(NumInterval::exact(100, u64_ty())),
            Some(NumInterval::exact(100, u64_ty())),
            (0, 10),
        );
        // `memset(buf, 'C', 99); buf[99] = '\0';` -> exact str_len == 99
        reg.record_memset(
            Some(i128::from(b'C')),
            &NumInterval::exact(99, u64_ty()),
            false,
            true,
        );
        assert_eq!(reg.init, InitState::Init);
        assert_eq!(reg.non_nul_prefix, Some(99));
        reg.write_elem(
            &NumInterval::exact(99, i32_ty()),
            MirVal::from_int(0, char_ty.clone()),
        );
        assert_eq!(reg.str_len.as_ref().and_then(|iv| iv.exact_val()), Some(99));

        // Earlier NUL `buf[40] = '\0'` shrinks exact str_len to 40; later NUL at 80 leaves 40.
        reg.write_elem(
            &NumInterval::exact(40, i32_ty()),
            MirVal::from_int(0, char_ty.clone()),
        );
        assert_eq!(reg.str_len.as_ref().and_then(|iv| iv.exact_val()), Some(40));
        reg.write_elem(
            &NumInterval::exact(80, i32_ty()),
            MirVal::from_int(0, char_ty),
        );
        assert_eq!(reg.str_len.as_ref().and_then(|iv| iv.exact_val()), Some(40));

        // Zero-fill `wmemset(wbuf, 0, 50)` -> `str_len == 0`, `non_nul_prefix == 0`, `is_wide_char == true`.
        let mut wreg = MemoryRegion::new(
            RegionId(4),
            AllocKind::Stack,
            4,
            Some(NumInterval::exact(50, u64_ty())),
            Some(NumInterval::exact(200, u64_ty())),
            (0, 10),
        );
        wreg.record_memset(Some(0), &NumInterval::exact(50, u64_ty()), true, true);
        assert!(wreg.is_wide_char);
        assert_eq!(wreg.non_nul_prefix, Some(0));
        assert_eq!(wreg.str_len.as_ref().and_then(|iv| iv.exact_val()), Some(0));

        // Opaque struct rescaling: 400 -> 50 elements of 8 bytes; 12 bytes stays untouched.
        let mut sreg = MemoryRegion::new(
            RegionId(5),
            AllocKind::Stack,
            1,
            Some(NumInterval::exact(400, u64_ty())),
            Some(NumInterval::exact(400, u64_ty())),
            (0, 10),
        );
        sreg.rescale_opaque_struct_if_multiple(8);
        assert_eq!(sreg.elem_bytes, 8);
        assert_eq!(sreg.effective_cap_elems().unwrap().exact_val(), Some(50));

        let mut odd = MemoryRegion::new(
            RegionId(6),
            AllocKind::Stack,
            1,
            Some(NumInterval::exact(12, u64_ty())),
            Some(NumInterval::exact(12, u64_ty())),
            (0, 10),
        );
        odd.rescale_opaque_struct_if_multiple(8);
        assert_eq!(odd.elem_bytes, 1);
        assert_eq!(odd.effective_cap_elems().unwrap().exact_val(), Some(12));
    }

    #[test]
    fn alloca_partial_init_tracking_and_sym_loop_promotion() {
        let mut reg = MemoryRegion::new(
            RegionId(7),
            AllocKind::Stack,
            4,
            Some(NumInterval::exact(10, u64_ty())),
            Some(NumInterval::exact(40, u64_ty())),
            (0, 10),
        );
        reg.is_alloca = true;
        // Uninit read at index 0 triggers UninitializedRead.
        assert!(matches!(
            reg.check_elem_init(&NumInterval::exact(0, i32_ty()), (1, 5)),
            Some(MemFault::UninitializedRead { .. })
        ));

        // Write elements 0..=2 with induction var `local_3`.
        for k in 0..=2 {
            let idx = NumInterval::exact(k, i32_ty()).with_sym("local_3".to_string());
            reg.write_elem(&idx, MirVal::from_int(42, i32_ty()));
        }
        assert_eq!(reg.init, InitState::Partial);
        assert_eq!(reg.init_elems_hi, Some(2));
        assert_eq!(reg.init_elems_sym.as_deref(), Some("local_3"));

        // Partial loop exit at `i >= 5`: elements 0..=4 initialized, reading 5 faults.
        let mut partial = reg.clone();
        partial.advance_init_from_sym_bound("local_3", 5);
        assert_eq!(partial.init, InitState::Partial);
        assert_eq!(partial.init_elems_hi, Some(4));
        assert!(
            partial
                .check_elem_init(&NumInterval::exact(4, i32_ty()), (1, 5))
                .is_none()
        );
        assert!(matches!(
            partial.check_elem_init(&NumInterval::exact(5, i32_ty()), (1, 5)),
            Some(MemFault::UninitializedRead { .. })
        ));

        // Full loop exit at `i >= 10`: promotes to `InitState::Init`, reading 0..9 is safe.
        reg.advance_init_from_sym_bound("local_3", 10);
        assert_eq!(reg.init, InitState::Init);
        assert!(
            reg.check_elem_init(&NumInterval::range(0, 9, i32_ty(), false), (1, 5))
                .is_none()
        );

        // Lattice join of `is_wide_char` (`||`) and `non_nul_prefix` (`min`) and `resource_family`.
        let mut a = MemoryRegion::new(RegionId(8), AllocKind::Object, 1, None, None, (0, 5));
        a.is_wide_char = true;
        a.non_nul_prefix = Some(10);
        a.resource_family = RES_STDIO_FILE;
        let mut b = MemoryRegion::new(RegionId(8), AllocKind::Object, 1, None, None, (0, 5));
        b.non_nul_prefix = Some(4);
        b.resource_family = RES_STDIO_FILE;
        let j = a.join(&b);
        assert!(j.is_wide_char);
        assert_eq!(j.non_nul_prefix, Some(4));
        assert_eq!(j.resource_family, RES_STDIO_FILE);
    }
}
