//! Unified MIR symbolic, memory, interval, charset, typestate, and path-condition domain.
//!
//! Pure compiler and formal-verification abstract domain for Maple MIR:
//! - Exact bit-width numeric intervals (`NumInterval`) and floating-point tracking (`FloatState`)
//!   with sound overflow, underflow, narrowing-truncation, division-by-zero, and shift-UB faults.
//! - Symbolic string template, finite literal allowlist, 128-bit ASCII charset (`MapleCharSet128`),
//!   and excluded-substring domain (`StrDomain`) implementing the universal numeric type theorem.
//! - Unified byte-addressable memory model (`RegionId`, `MemoryRegion`, `PtrVal`) with allocation
//!   provenance, lifetime/init tracking, offset-0 union aliasing, and ISO C99 `strlen` bounds.
//! - Automatic branch-edge refinement (`MirState::refine_edge`) with De Morgan predicate negation,
//!   path-condition propagation, and SMT feasibility checks (`maple_vm::smt`).

pub mod guard;
pub mod memory;
pub mod numeric;
pub mod string;
pub mod val;

#[cfg(test)]
mod tests;

use std::collections::HashMap;

use ironoak_hir::BinOp;
use maple_abi::MapleCharSet128;
use maple_lower::charset::charset_for_literal_allowlist;
use maple_vm::smt::{CmpOp, LinearExpr, SmtAtom, SmtVar};

use crate::ir::{AllocKind, MirFn, MirModule, MirType, Operand, Place};

pub use guard::{
    MAX_ACTIVE_GUARDS, MAX_PATH_ATOMS, PredOrigin, scale_or_div_linear, unwrap_pred_cmp,
};
pub use memory::{
    DeallocKind, InitState, MAX_CONCRETE_ELEMS, MAX_REGIONS, MemoryRegion, PtrVal, RegionId,
    RegionLife,
};
pub use numeric::{FloatState, NumInterval, NumericFault};
pub use string::{
    MAX_ALLOWLIST_ENTRIES, MAX_EXCLUDED_SUBSTRINGS, MAX_STR_PIECES, StrDomain, StrPiece,
    is_location_header_prefix, strip_location_header_prefix, strip_regex_delimiters,
};
pub use val::{
    ChannelKind, MirVal, TS_CONF_DATA_MASK, TS_CONF_DECLASSIFIED, TS_CONF_MASK,
    TS_CONF_PLAIN_NET_CHAN, TS_CONF_PLAIN_NET_DATA, TS_CONF_SECRET, TS_CONF_TLS_CHAN,
    TS_LINEAR_LEN,
};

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

/// Complete abstract execution state at a MIR program point.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct MirState {
    pub locals: Vec<MirVal>,
    pub globals: HashMap<String, MirVal>,
    pub regions: Vec<MemoryRegion>,
    pub path_atoms: Vec<SmtAtom>,
    pub active_guards: Vec<PredOrigin>,
}

impl MirState {
    /// Creates an empty state with `num_locals` uninitialized local slots.
    pub fn new(num_locals: usize) -> Self {
        Self {
            locals: vec![MirVal::uninit(MirType::Unknown); num_locals],
            globals: HashMap::new(),
            regions: Vec::new(),
            path_atoms: Vec::new(),
            active_guards: Vec::new(),
        }
    }

    /// Initializes the entry state for `func` within `module`, allocating stack arrays and
    /// populating module-level constant globals.
    pub fn from_fn(func: &MirFn, module: &MirModule) -> Self {
        let mut state = Self::default();
        state.locals.reserve(func.locals.len());

        for local in &func.locals {
            let mut val = if local.is_param {
                MirVal::unknown(local.ty.clone())
            } else {
                MirVal::uninit(local.ty.clone())
            };
            val.num.sym = Some(format!("local_{}", local.id.0));

            if let Some(arr_len) = local.stack_array_len {
                let elem_bytes = local.ty.pointee_type().byte_width().unwrap_or(1).max(1);
                let cap_elems = NumInterval::exact(
                    i128::from(arr_len),
                    MirType::Int {
                        bits: 64,
                        signed: false,
                    },
                );
                let cap_bytes = NumInterval::exact(
                    i128::from(arr_len) * i128::from(elem_bytes),
                    MirType::Int {
                        bits: 64,
                        signed: false,
                    },
                );
                if let Some(rid) = state.alloc_region(
                    AllocKind::Stack,
                    elem_bytes,
                    Some(cap_elems),
                    Some(cap_bytes),
                    None,
                    local.span,
                ) {
                    if local
                        .type_name
                        .as_deref()
                        .is_some_and(memory::is_wide_char_type_name)
                    {
                        state.regions[rid.index()].is_wide_char = true;
                    }
                    val = MirVal::from_ptr(PtrVal::new(rid), local.ty.clone());
                }
            } else if local.is_union
                && let Some(rid) =
                    state.alloc_region(AllocKind::Stack, 1, None, None, None, local.span)
            {
                val = MirVal::from_ptr(PtrVal::new(rid), MirType::Aggregate);
            }

            state.locals.push(val);
        }

        for g in &module.globals {
            let gval = match &g.init_const {
                Some(op) => state.eval_operand(op, module).0,
                None => MirVal::unknown(g.ty.clone()),
            };
            state.globals.insert(g.name.clone(), gval);
        }

        state
    }

    /// Allocates a new [`MemoryRegion`] bounded by [`MAX_REGIONS`].
    pub fn alloc_region(
        &mut self,
        alloc_kind: AllocKind,
        elem_bytes: u32,
        cap_elems: Option<NumInterval>,
        cap_bytes: Option<NumInterval>,
        class_name: Option<String>,
        alloc_span: (u32, u32),
    ) -> Option<RegionId> {
        if self.regions.len() >= MAX_REGIONS {
            return None;
        }
        let id = RegionId(self.regions.len() as u32);
        let mut reg =
            MemoryRegion::new(id, alloc_kind, elem_bytes, cap_elems, cap_bytes, alloc_span);
        reg.class_name = class_name;
        self.regions.push(reg);
        Some(id)
    }

    /// Updates the string/taint domain of `region` (appending via [`StrDomain::concat`] if
    /// `append` is `true`, or overwriting otherwise) and marks the region initialized.
    pub fn taint_region_str(&mut self, region: RegionId, dom: StrDomain, append: bool) {
        let Some(reg) = self.regions.get_mut(region.index()) else {
            return;
        };
        if append {
            if reg.str_dom.is_unpopulated_clean() {
                reg.str_dom = dom;
            } else {
                reg.str_dom = StrDomain::concat(&[reg.str_dom.clone(), dom]);
            }
        } else {
            reg.str_dom = dom;
        }
        reg.init = InitState::Init;
        if let Some(ref lit) = reg.str_dom.exact_lit {
            reg.str_len = Some(NumInterval::exact(
                lit.len() as i128,
                MirType::Int {
                    bits: 64,
                    signed: false,
                },
            ));
        } else if reg.str_dom.is_tainted() {
            reg.str_len = None;
        }
    }

    /// Resolves the effective [`StrDomain`] of `val`, following pointer provenance into
    /// [`MemoryRegion::str_dom`] (and [`MemoryRegion::any_elem`] when tainted on non-numeric
    /// values) while preserving any allowlist, charset, or excluded-substring refinements held
    /// directly on `val.str_dom`.
    pub fn resolve_str_domain(&self, val: &MirVal) -> StrDomain {
        let has_val_content = val.str_dom.is_tainted()
            || val.str_dom.exact_lit.is_some()
            || val.str_dom.allowlist.is_some();

        let Some(ptr) = &val.ptr else {
            return val.str_dom.clone();
        };
        let Some(reg) = self.regions.get(ptr.region.index()) else {
            return val.str_dom.clone();
        };

        let reg_dom: Option<&StrDomain> = if reg.str_dom.is_tainted() {
            Some(&reg.str_dom)
        } else if !val.ty.is_numeric()
            && let Some(any) = &reg.any_elem
            && any.str_dom.is_tainted()
        {
            Some(&any.str_dom)
        } else if reg.str_dom.exact_lit.is_some()
            || reg.str_dom.allowlist.is_some()
            || !reg.str_dom.pieces.is_empty()
        {
            Some(&reg.str_dom)
        } else {
            None
        };

        let Some(rdom) = reg_dom else {
            return val.str_dom.clone();
        };

        if val.str_dom.exact_lit.is_some() {
            return val.str_dom.clone();
        }

        if rdom.is_tainted() {
            let mut out = if val.str_dom.is_tainted() {
                val.str_dom.join(rdom)
            } else {
                rdom.clone()
            };
            if let Some(ref lits) = val.str_dom.allowlist {
                out.allowlist = Some(lits.clone());
                if let Some(allow_cs) = charset_for_literal_allowlist(lits) {
                    out.intersect_charset(allow_cs);
                }
            }
            if val.str_dom.charset != MapleCharSet128::ALL {
                out.intersect_charset(val.str_dom.charset);
            }
            for excl in &val.str_dom.excluded_substrings {
                out.exclude_substring(excl.clone());
            }
            if val.str_dom.canonicalized {
                out.canonicalized = true;
            }
            if val.str_dom.backslash_escaped_quotes {
                out.backslash_escaped_quotes = true;
            }
            return out;
        }

        if has_val_content {
            return val.str_dom.clone();
        }

        let mut out = rdom.clone();
        if val.str_dom.charset != MapleCharSet128::ALL {
            out.intersect_charset(val.str_dom.charset);
        }
        for excl in &val.str_dom.excluded_substrings {
            out.exclude_substring(excl.clone());
        }
        out
    }

    /// Returns the element capacity of the region referenced by `ptr` as an initialized `i32`
    /// [`MirVal`] bound to the canonical symbolic capacity variable `__cap__r{id}`.
    pub fn region_length_val(&self, ptr: &PtrVal) -> Option<MirVal> {
        let reg = self.regions.get(ptr.region.index())?;
        let mut cap = reg.effective_cap_elems()?;
        let i32_ty = MirType::Int {
            bits: 32,
            signed: true,
        };
        cap.ty = i32_ty.clone();
        cap.sym = Some(format!("__cap__r{}", ptr.region.0));
        Some(MirVal {
            ty: i32_ty,
            init: InitState::Init,
            num: cap,
            flt: None,
            str_dom: StrDomain::numeric_clean(),
            ptr: None,
            may_be_null: false,
            definitely_null: false,
            fn_ref: None,
            typestate: 0,
            ts_must_safe: TS_LINEAR_LEN,
            regex_pat: None,
            pred_origin: None,
            zero_means_true: false,
            channel: ChannelKind::None,
        })
    }

    /// Takes the address of `place`, backing stack/static locals with a [`MemoryRegion`] so
    /// provenance checks (`free(&stack)`) and pointer dereferences work uniformly.
    pub fn addr_of_place(&mut self, place: &Place, span: (u32, u32), module: &MirModule) -> MirVal {
        let (val, _) = self.read_place_raw(place, module);
        if val.ptr.is_some() {
            return val;
        }
        let kind = match place.root_global() {
            Some(_) => AllocKind::Static,
            None => AllocKind::Stack,
        };
        let elem_bytes = val.ty.byte_width().unwrap_or(8).max(1);
        let cap_elems = Some(NumInterval::exact(
            1,
            MirType::Int {
                bits: 64,
                signed: false,
            },
        ));
        let cap_bytes = Some(NumInterval::exact(
            i128::from(elem_bytes),
            MirType::Int {
                bits: 64,
                signed: false,
            },
        ));
        let ptr_ty = MirType::Ptr {
            elem_bits: u8::try_from(elem_bytes * 8).ok(),
        };
        if let Some(rid) = self.alloc_region(kind, elem_bytes, cap_elems, cap_bytes, None, span) {
            if val.init != InitState::Uninit {
                let zero = NumInterval::exact(
                    0,
                    MirType::Int {
                        bits: 64,
                        signed: true,
                    },
                );
                self.regions[rid.index()].write_elem(&zero, val);
                self.regions[rid.index()].init = InitState::Init;
            }
            MirVal::from_ptr(PtrVal::new(rid), ptr_ty)
        } else {
            MirVal::unknown(ptr_ty)
        }
    }

    /// Deallocates the region referenced by `ptr_val`, checking double-free, displaced-pointer
    /// free, and allocator/deallocator provenance mismatch (`free(&stack)`, `delete malloc(...)`,
    /// `delete new T[]`, `delete[] new T`, etc.).
    pub fn free_region(
        &mut self,
        ptr_val: &MirVal,
        dealloc_kind: DeallocKind,
        span: (u32, u32),
    ) -> Option<MemFault> {
        if ptr_val.definitely_null {
            return None;
        }
        let ptr = ptr_val.ptr.as_ref()?;
        let reg = self.regions.get_mut(ptr.region.index())?;

        if reg.life == RegionLife::Freed {
            return Some(MemFault::DoubleFree {
                span,
                free_span: reg.free_span,
            });
        }

        if ptr.offset_elems.exact_val().is_some_and(|off| off != 0)
            || (ptr.offset_elems.is_known && (ptr.offset_elems.lo > 0 || ptr.offset_elems.hi < 0))
        {
            return Some(MemFault::InvalidFree {
                span,
                kind: reg.alloc_kind,
            });
        }

        if !dealloc_kind.matches_alloc(reg.alloc_kind) {
            return Some(MemFault::InvalidFree {
                span,
                kind: reg.alloc_kind,
            });
        }

        reg.life = RegionLife::Freed;
        reg.free_span = Some(span);
        None
    }

    /// Evaluates an [`Operand`] in the current state.
    pub fn eval_operand(&self, op: &Operand, module: &MirModule) -> (MirVal, Option<MemFault>) {
        match op {
            Operand::Copy(place) => self.read_place(place, module),
            Operand::ConstInt(v, ty) => (MirVal::from_int(*v, ty.clone()), None),
            Operand::ConstFloat(v, ty) => (MirVal::from_float(*v, ty.clone()), None),
            Operand::ConstBool(b) => (MirVal::from_bool(*b), None),
            Operand::ConstStr(s) => (MirVal::from_string(s.clone()), None),
            Operand::ConstRegex { pattern, .. } => (MirVal::from_regex(pattern.clone()), None),
            Operand::ConstNull => (MirVal::null(MirType::Ptr { elem_bits: None }), None),
            Operand::FnRef(name) => (MirVal::from_fn_ref(name.clone()), None),
        }
    }

    /// Checks region liveness and index bounds (using SMT refutation when symbolic).
    fn check_region_access_in_bounds(
        &self,
        reg: &MemoryRegion,
        idx: &NumInterval,
        is_write: bool,
        span: (u32, u32),
    ) -> Option<MemFault> {
        match reg.life {
            RegionLife::Freed => {
                return Some(MemFault::UseAfterFree {
                    span,
                    free_span: reg.free_span,
                    desc: format!("access to freed region #{}", reg.id.0),
                });
            }
            RegionLife::MaybeNull => {
                return Some(MemFault::NullDeref {
                    span,
                    desc: format!("dereference of nullable region #{}", reg.id.0),
                });
            }
            RegionLife::Alive => {}
        }

        let is_widened_top_int = idx
            .ty
            .int_bounds()
            .is_some_and(|(tmin, tmax)| idx.lo == tmin && idx.hi == tmax);
        if idx.is_known && idx.lo < 0 && (!is_widened_top_int || idx.external) {
            return Some(if is_write {
                MemFault::BufferOverflow {
                    span,
                    desc: format!(
                        "negative index [{}, {}] on region #{}",
                        idx.lo, idx.hi, reg.id.0
                    ),
                }
            } else {
                MemFault::OobRead {
                    span,
                    desc: format!(
                        "negative index [{}, {}] on region #{}",
                        idx.lo, idx.hi, reg.id.0
                    ),
                }
            });
        }

        let cap = reg.effective_cap_elems()?;
        if !cap.is_known {
            return None;
        }
        if cap.hi <= 0 {
            if reg.cap_bytes.is_some() && reg.elem_access_exceeds_bytes(idx) {
                return Some(if is_write {
                    MemFault::BufferOverflow {
                        span,
                        desc: format!(
                            "element access [{}, {}] exceeds byte capacity of region #{}",
                            idx.lo, idx.hi, reg.id.0
                        ),
                    }
                } else {
                    MemFault::OobRead {
                        span,
                        desc: format!(
                            "element read [{}, {}] exceeds byte capacity of region #{}",
                            idx.lo, idx.hi, reg.id.0
                        ),
                    }
                });
            }
            return None;
        }

        if idx.is_known && idx.lo >= 0 && idx.hi < cap.lo {
            return None;
        }

        // Attempt SMT proof of `0 <= idx < cap` whenever the index has a linked symbolic variable.
        if let Some(sym) = &idx.sym {
            let expr = LinearExpr::from_var(SmtVar(sym.clone()));
            if let Some(exact_cap) = cap.exact_val() {
                let mut underflow_atoms = vec![SmtAtom::LinearCmp {
                    lhs: expr.clone(),
                    op: CmpOp::Lt,
                    rhs: 0,
                }];
                let mut overflow_atoms = vec![SmtAtom::LinearCmp {
                    lhs: expr,
                    op: CmpOp::Ge,
                    rhs: exact_cap,
                }];
                if let Some(cap_sym) = &cap.sym {
                    let cap_eq = SmtAtom::LinearCmp {
                        lhs: LinearExpr::from_var(SmtVar(cap_sym.clone())),
                        op: CmpOp::Eq,
                        rhs: exact_cap,
                    };
                    underflow_atoms.push(cap_eq.clone());
                    overflow_atoms.push(cap_eq);
                }
                let underflow_feasible = self.is_fault_feasible(&underflow_atoms);
                let overflow_feasible = self.is_fault_feasible(&overflow_atoms);
                if !underflow_feasible && !overflow_feasible {
                    return None;
                }
                let desc = if overflow_feasible {
                    format!("index may exceed buffer capacity {exact_cap}")
                } else {
                    "negative buffer index".to_string()
                };
                return if is_write {
                    Some(MemFault::BufferOverflow { span, desc })
                } else {
                    Some(MemFault::OobRead { span, desc })
                };
            } else if let Some(cap_sym) = &cap.sym
                && let Some(diff) = expr.sub(&LinearExpr::from_var(SmtVar(cap_sym.clone())))
            {
                let underflow_atom = SmtAtom::LinearCmp {
                    lhs: expr,
                    op: CmpOp::Lt,
                    rhs: 0,
                };
                let overflow_atom = SmtAtom::LinearCmp {
                    lhs: diff,
                    op: CmpOp::Ge,
                    rhs: 0,
                };
                if !self.is_fault_feasible(&[underflow_atom])
                    && !self.is_fault_feasible(&[overflow_atom])
                {
                    return None;
                }
            }
        }

        let out_of_bounds =
            (idx.is_known && (idx.lo < 0 || idx.hi >= cap.hi)) || (!idx.is_known && idx.external);
        if out_of_bounds {
            let desc = format!(
                "index [{}, {}] out of bounds for capacity [{}, {}]",
                idx.lo, idx.hi, cap.lo, cap.hi
            );
            return if is_write {
                Some(MemFault::BufferOverflow { span, desc })
            } else {
                Some(MemFault::OobRead { span, desc })
            };
        }
        None
    }

    /// Raw local/global read without emitting [`MemFault::UninitializedRead`].
    pub(super) fn read_place_raw(
        &self,
        place: &Place,
        module: &MirModule,
    ) -> (MirVal, Option<MemFault>) {
        match place {
            Place::Local(id) => {
                let val = self
                    .locals
                    .get(id.index())
                    .cloned()
                    .unwrap_or_else(|| MirVal::uninit(MirType::Unknown));
                (val, None)
            }
            Place::Global(id) => {
                let name = global_name(*id, module);
                if let Some(v) = self.globals.get(&name) {
                    (v.clone(), None)
                } else if let Some(g) = module.globals.get(id.index()) {
                    let v = match &g.init_const {
                        Some(op) => self.eval_operand(op, module).0,
                        None => MirVal::unknown(g.ty.clone()),
                    };
                    (v, None)
                } else {
                    (MirVal::unknown(MirType::Unknown), None)
                }
            }
            _ => self.read_place(place, module),
        }
    }

    /// Unified place read covering `Local`, `Global`, `Field`, `UnionAlias`, `Index`, and `Deref`.
    pub fn read_place(&self, place: &Place, module: &MirModule) -> (MirVal, Option<MemFault>) {
        match place {
            Place::Local(id) => {
                let Some(val) = self.locals.get(id.index()) else {
                    return (
                        MirVal::uninit(MirType::Unknown),
                        Some(MemFault::UninitializedRead {
                            span: (0, 0),
                            var_name: format!("local_{}", id.0),
                        }),
                    );
                };
                if val.init == InitState::Uninit {
                    return (
                        val.clone(),
                        Some(MemFault::UninitializedRead {
                            span: (0, 0),
                            var_name: format!("local_{}", id.0),
                        }),
                    );
                }
                (val.clone(), None)
            }
            Place::Global(id) => {
                let name = global_name(*id, module);
                if let Some(v) = self.globals.get(&name) {
                    (v.clone(), None)
                } else if let Some(g) = module.globals.get(id.index()) {
                    let v = match &g.init_const {
                        Some(op) => self.eval_operand(op, module).0,
                        None => MirVal::unknown(g.ty.clone()),
                    };
                    (v, None)
                } else {
                    (MirVal::unknown(MirType::Unknown), None)
                }
            }
            Place::UnionAlias(base) => {
                let (base_val, fault) = self.read_place(base, module);
                if fault.is_some() {
                    return (base_val, fault);
                }
                if base_val.definitely_null || base_val.may_be_null {
                    return (
                        MirVal::unknown(MirType::Unknown),
                        Some(MemFault::NullDeref {
                            span: (0, 0),
                            desc: "null union dereference".to_string(),
                        }),
                    );
                }
                if let Some(ptr) = &base_val.ptr
                    && let Some(reg) = self.regions.get(ptr.region.index())
                {
                    if reg.life == RegionLife::Freed {
                        return (
                            MirVal::unknown(MirType::Unknown),
                            Some(MemFault::UseAfterFree {
                                span: (0, 0),
                                free_span: reg.free_span,
                                desc: format!("read of freed union region #{}", reg.id.0),
                            }),
                        );
                    }
                    if let Some(slot) = reg.read_union() {
                        return (slot.clone(), None);
                    }
                    return (
                        MirVal::uninit(MirType::Unknown),
                        Some(MemFault::UninitializedRead {
                            span: (0, 0),
                            var_name: format!("union#{}", reg.id.0),
                        }),
                    );
                }
                (base_val, None)
            }
            Place::Field { base, field } => {
                let (base_val, fault) = self.read_place(base, module);
                if fault.is_some() {
                    return (MirVal::unknown(MirType::Unknown), fault);
                }
                if base_val.definitely_null || base_val.may_be_null {
                    return (
                        MirVal::unknown(MirType::Unknown),
                        Some(MemFault::NullDeref {
                            span: (0, 0),
                            desc: format!("null dereference reading field `{field}`"),
                        }),
                    );
                }
                if let Some(ptr) = &base_val.ptr
                    && let Some(reg) = self.regions.get(ptr.region.index())
                {
                    match reg.life {
                        RegionLife::Freed => {
                            return (
                                MirVal::unknown(MirType::Unknown),
                                Some(MemFault::UseAfterFree {
                                    span: (0, 0),
                                    free_span: reg.free_span,
                                    desc: format!("field `{field}` read on freed object"),
                                }),
                            );
                        }
                        RegionLife::MaybeNull => {
                            return (
                                MirVal::unknown(MirType::Unknown),
                                Some(MemFault::NullDeref {
                                    span: (0, 0),
                                    desc: format!("nullable object dereference on `{field}`"),
                                }),
                            );
                        }
                        RegionLife::Alive => {}
                    }
                    if let Some(fv) = reg.read_field(field) {
                        return (fv.clone(), None);
                    }
                }
                (MirVal::unknown(MirType::Unknown), None)
            }
            Place::Index { base, index } => {
                let (base_val, fault) = self.read_place(base, module);
                if fault.is_some() {
                    return (MirVal::unknown(base_val.ty.pointee_type()), fault);
                }
                let (idx_val, idx_fault) = self.eval_operand(index, module);
                if idx_fault.is_some() {
                    return (MirVal::unknown(base_val.ty.pointee_type()), idx_fault);
                }
                if base_val.definitely_null || base_val.may_be_null {
                    return (
                        MirVal::unknown(base_val.ty.pointee_type()),
                        Some(MemFault::NullDeref {
                            span: (0, 0),
                            desc: "null array/pointer index read".to_string(),
                        }),
                    );
                }
                if let Some(ptr) = &base_val.ptr
                    && let Some(reg) = self.regions.get(ptr.region.index())
                {
                    let eff_idx = combine_ptr_index(&ptr.offset_elems, &idx_val.num);
                    let bounds_fault =
                        self.check_region_access_in_bounds(reg, &eff_idx, false, (0, 0));
                    let elem = reg
                        .read_elem(&eff_idx)
                        .unwrap_or_else(|| MirVal::unknown(base_val.ty.pointee_type()));
                    return (elem, bounds_fault);
                }
                if base_val.carries_str_or_conf() {
                    let mut elem = base_val;
                    elem.str_dom.exact_lit = None;
                    if elem.str_dom.source_bits != 0 {
                        elem.num.external = true;
                    }
                    return (elem, None);
                }
                (MirVal::unknown(base_val.ty.pointee_type()), None)
            }
            Place::Deref(inner) => {
                let (ptr_val, fault) = self.read_place(inner, module);
                if fault.is_some() {
                    return (MirVal::unknown(ptr_val.ty.pointee_type()), fault);
                }
                if ptr_val.definitely_null || ptr_val.may_be_null {
                    return (
                        MirVal::unknown(ptr_val.ty.pointee_type()),
                        Some(MemFault::NullDeref {
                            span: (0, 0),
                            desc: "null pointer dereference".to_string(),
                        }),
                    );
                }
                if let Some(ptr) = &ptr_val.ptr
                    && let Some(reg) = self.regions.get(ptr.region.index())
                {
                    let bounds_fault =
                        self.check_region_access_in_bounds(reg, &ptr.offset_elems, false, (0, 0));
                    let elem = reg
                        .read_elem(&ptr.offset_elems)
                        .or_else(|| reg.read_union().cloned())
                        .unwrap_or_else(|| MirVal::unknown(ptr_val.ty.pointee_type()));
                    return (elem, bounds_fault);
                }
                (MirVal::unknown(ptr_val.ty.pointee_type()), None)
            }
        }
    }

    /// Unified place write covering `Local`, `Global`, `Field`, `UnionAlias`, `Index`, and `Deref`.
    pub fn write_place(
        &mut self,
        place: &Place,
        val: MirVal,
        span: (u32, u32),
        module: &MirModule,
    ) -> Option<MemFault> {
        match place {
            Place::Local(id) => {
                let idx = id.index();
                if idx >= self.locals.len() {
                    self.locals
                        .resize(idx + 1, MirVal::uninit(MirType::Unknown));
                }
                self.locals[idx] = val;
                None
            }
            Place::Global(id) => {
                let name = global_name(*id, module);
                self.globals.insert(name, val);
                None
            }
            Place::UnionAlias(base) => {
                let (base_val, fault) = self.read_place_raw(base, module);
                if fault.is_some() {
                    return fault;
                }
                if base_val.definitely_null || base_val.may_be_null {
                    return Some(MemFault::NullDeref {
                        span,
                        desc: "null union write".to_string(),
                    });
                }
                if let Some(ptr) = &base_val.ptr
                    && let Some(reg) = self.regions.get_mut(ptr.region.index())
                {
                    if reg.life == RegionLife::Freed {
                        return Some(MemFault::UseAfterFree {
                            span,
                            free_span: reg.free_span,
                            desc: format!("write to freed union region #{}", reg.id.0),
                        });
                    }
                    reg.write_union(val);
                    return None;
                }
                if let Some(rid) = self.alloc_region(AllocKind::Stack, 1, None, None, None, span) {
                    self.regions[rid.index()].write_union(val);
                    let ptr_val = MirVal::from_ptr(PtrVal::new(rid), MirType::Aggregate);
                    return self.write_place(base, ptr_val, span, module);
                }
                self.write_place(base, val, span, module)
            }
            Place::Field { base, field } => {
                let (base_val, fault) = self.read_place_raw(base, module);
                if fault.is_some() {
                    return fault;
                }
                if base_val.definitely_null || base_val.may_be_null {
                    return Some(MemFault::NullDeref {
                        span,
                        desc: format!("null dereference writing field `{field}`"),
                    });
                }
                if let Some(ptr) = &base_val.ptr
                    && let Some(reg) = self.regions.get_mut(ptr.region.index())
                {
                    match reg.life {
                        RegionLife::Freed => {
                            return Some(MemFault::UseAfterFree {
                                span,
                                free_span: reg.free_span,
                                desc: format!("field `{field}` write on freed object"),
                            });
                        }
                        RegionLife::MaybeNull => {
                            return Some(MemFault::NullDeref {
                                span,
                                desc: format!("nullable object dereference writing `{field}`"),
                            });
                        }
                        RegionLife::Alive => {}
                    }
                    reg.write_field(field.clone(), val);
                    return None;
                }
                if let Some(rid) = self.alloc_region(AllocKind::Object, 1, None, None, None, span) {
                    self.regions[rid.index()].write_field(field.clone(), val);
                    let mut ptr_val = base_val;
                    ptr_val.init = InitState::Init;
                    ptr_val.ptr = Some(PtrVal::new(rid));
                    ptr_val.may_be_null = false;
                    ptr_val.definitely_null = false;
                    return self.write_place(base, ptr_val, span, module);
                }
                None
            }
            Place::Index { base, index } => {
                let (base_val, fault) = self.read_place(base, module);
                if fault.is_some() {
                    return fault;
                }
                let (idx_val, idx_fault) = self.eval_operand(index, module);
                if idx_fault.is_some() {
                    return idx_fault;
                }
                if base_val.definitely_null || base_val.may_be_null {
                    return Some(MemFault::NullDeref {
                        span,
                        desc: "null array/pointer index write".to_string(),
                    });
                }
                if let Some(ptr) = &base_val.ptr
                    && ptr.region.index() < self.regions.len()
                {
                    let eff_idx = combine_ptr_index(&ptr.offset_elems, &idx_val.num);
                    let bounds_fault = self.check_region_access_in_bounds(
                        &self.regions[ptr.region.index()],
                        &eff_idx,
                        true,
                        span,
                    );
                    self.regions[ptr.region.index()].write_elem(&eff_idx, val);
                    return bounds_fault;
                }
                if let Some(rid) = self.alloc_region(AllocKind::Object, 1, None, None, None, span) {
                    self.regions[rid.index()].write_elem(&idx_val.num, val);
                    let ptr_val = MirVal::from_ptr(PtrVal::new(rid), base_val.ty);
                    return self.write_place(base, ptr_val, span, module);
                }
                None
            }
            Place::Deref(inner) => {
                let (ptr_val, fault) = self.read_place(inner, module);
                if fault.is_some() {
                    return fault;
                }
                if ptr_val.definitely_null || ptr_val.may_be_null {
                    return Some(MemFault::NullDeref {
                        span,
                        desc: "null pointer dereference write".to_string(),
                    });
                }
                if let Some(ptr) = &ptr_val.ptr
                    && ptr.region.index() < self.regions.len()
                {
                    let bounds_fault = self.check_region_access_in_bounds(
                        &self.regions[ptr.region.index()],
                        &ptr.offset_elems,
                        true,
                        span,
                    );
                    self.regions[ptr.region.index()].write_elem(&ptr.offset_elems, val);
                    return bounds_fault;
                }
                None
            }
        }
    }

    /// Sound CFG merge-point join of two execution states.
    pub fn join(&self, other: &Self) -> Self {
        self.join_with_remap(other).0
    }

    /// Sound CFG merge-point join aligned by allocation site `(alloc_span, alloc_kind)`.
    ///
    /// Prevents unrelated allocations from divergent branches that received the same sequential
    /// `RegionId` index from colliding and corrupting each other's `AllocKind` or capacity.
    /// Returns the joined state together with the remapping vector for `other`'s `RegionId`s.
    pub fn join_with_remap(&self, other: &Self) -> (Self, Vec<RegionId>) {
        let mut regions = self.regions.clone();
        let mut other_map: Vec<RegionId> = Vec::with_capacity(other.regions.len());
        let mut is_fresh: Vec<bool> = Vec::with_capacity(other.regions.len());
        for (j, b) in other.regions.iter().enumerate() {
            let matched = if b.alloc_span != (0, 0) {
                regions
                    .iter()
                    .position(|a| a.alloc_span == b.alloc_span && a.alloc_kind == b.alloc_kind)
            } else {
                regions
                    .get(j)
                    .is_some_and(|a| a.alloc_span == (0, 0) && a.alloc_kind == b.alloc_kind)
                    .then_some(j)
            };
            if let Some(i) = matched {
                other_map.push(RegionId(i as u32));
                is_fresh.push(false);
            } else if regions.len() < MAX_REGIONS {
                let nid = RegionId(regions.len() as u32);
                let mut cloned = b.clone();
                cloned.id = nid;
                regions.push(cloned);
                other_map.push(nid);
                is_fresh.push(true);
            } else {
                let clamped = j.min(regions.len().saturating_sub(1));
                other_map.push(RegionId(clamped as u32));
                is_fresh.push(false);
            }
        }
        let identity = other_map.iter().enumerate().all(|(j, r)| r.index() == j);

        for (j, b) in other.regions.iter().enumerate() {
            let dst = other_map[j].index();
            if dst >= regions.len() {
                continue;
            }
            if is_fresh[j] {
                if !identity {
                    regions[dst].remap_ptrs(&other_map);
                }
            } else if identity {
                regions[dst] = regions[dst].join(b);
            } else {
                let mut b_remapped = b.clone();
                b_remapped.id = RegionId(dst as u32);
                b_remapped.remap_ptrs(&other_map);
                regions[dst] = regions[dst].join(&b_remapped);
            }
        }

        let remap_val = |v: &MirVal| -> MirVal {
            let mut out = v.clone();
            if !identity && let Some(p) = &mut out.ptr {
                p.remap(&other_map);
            }
            out
        };

        let num_locals = self.locals.len().max(other.locals.len());
        let mut locals = Vec::with_capacity(num_locals);
        for i in 0..num_locals {
            match (self.locals.get(i), other.locals.get(i)) {
                (Some(a), Some(b)) => {
                    if identity {
                        locals.push(a.join(b));
                    } else {
                        locals.push(a.join(&remap_val(b)));
                    }
                }
                (Some(a), None) => locals.push(a.join(&MirVal::uninit(a.ty.clone()))),
                (None, Some(b)) => {
                    let rb = remap_val(b);
                    locals.push(MirVal::uninit(rb.ty.clone()).join(&rb));
                }
                (None, None) => locals.push(MirVal::uninit(MirType::Unknown)),
            }
        }

        let mut globals = HashMap::with_capacity(self.globals.len().max(other.globals.len()));
        for (k, v) in &self.globals {
            if let Some(ov) = other.globals.get(k) {
                if identity {
                    globals.insert(k.clone(), v.join(ov));
                } else {
                    globals.insert(k.clone(), v.join(&remap_val(ov)));
                }
            } else {
                globals.insert(k.clone(), v.join(&MirVal::uninit(v.ty.clone())));
            }
        }
        for (k, ov) in &other.globals {
            if !self.globals.contains_key(k) {
                let rov = remap_val(ov);
                globals.insert(k.clone(), MirVal::uninit(rov.ty.clone()).join(&rov));
            }
        }

        // Only constraints proven on BOTH incoming paths survive the join.
        let path_atoms = self
            .path_atoms
            .iter()
            .filter(|atom| other.path_atoms.contains(atom))
            .cloned()
            .collect();
        let active_guards = self
            .active_guards
            .iter()
            .filter(|g| other.active_guards.contains(g))
            .cloned()
            .collect();

        (
            Self {
                locals,
                globals,
                regions,
                path_atoms,
                active_guards,
            },
            other_map,
        )
    }
}

pub(super) fn global_name(id: crate::ir::GlobalId, module: &MirModule) -> String {
    module
        .globals
        .get(id.index())
        .map(|g| g.name.clone())
        .unwrap_or_else(|| format!("global_{}", id.0))
}

fn combine_ptr_index(offset: &NumInterval, idx: &NumInterval) -> NumInterval {
    if offset.exact_val() == Some(0) {
        return idx.clone();
    }
    let idx_ty = MirType::Int {
        bits: 64,
        signed: true,
    };
    NumInterval::eval_binop(BinOp::Add, offset, idx, idx_ty).0
}
