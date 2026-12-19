//! Concrete runtime values, byte/element-addressed memory regions, heap model,
//! and exact signed/unsigned arithmetic with fault observation.

use std::collections::BTreeMap;
use std::fmt;

use maple_ir::AllocKind;

use crate::{FaultKind, ObservedFault};

/// Maximum concrete string length tracked in the VM to keep execution DoS-bounded.
pub const MAX_STR_LEN: usize = 4096;

/// Maximum element slots eagerly kept inside a region vector (`default_val` covers the rest).
pub const MAX_MATERIALIZED_ELEMS: usize = 512;

/// Concrete runtime value manipulated by [`crate::MirVm`].
#[derive(Clone, Debug, PartialEq)]
pub enum ConcreteVal {
    /// Two's-complement integer value `(value, bit_width, signed)`.
    Int(i128, u8, bool),
    Float(f64),
    Bool(bool),
    Str(String),
    Ptr {
        region: usize,
        offset: i64,
    },
    Null,
    Uninit,
    Unknown,
}

impl ConcreteVal {
    #[inline]
    pub const fn i32(v: i32) -> Self {
        Self::Int(v as i128, 32, true)
    }

    #[inline]
    pub const fn u64(v: u64) -> Self {
        Self::Int(v as i128, 64, false)
    }

    /// Converts a concrete value to a branch truthiness boolean, if determined.
    pub fn as_truthy(&self) -> Option<bool> {
        match self {
            Self::Bool(b) => Some(*b),
            Self::Int(v, _, _) => Some(*v != 0),
            Self::Float(x) => Some(*x != 0.0 && !x.is_nan()),
            Self::Null => Some(false),
            Self::Ptr { .. } | Self::Str(_) => Some(true),
            Self::Uninit | Self::Unknown => None,
        }
    }

    /// Extracts an integer value if concrete and numeric.
    pub fn as_int(&self) -> Option<i128> {
        match self {
            Self::Int(v, _, _) => Some(*v),
            Self::Bool(b) => Some(i128::from(*b)),
            _ => None,
        }
    }

    /// Formats a concise witness description for human-readable reports.
    pub fn fmt_short(&self) -> String {
        match self {
            Self::Int(v, bits, signed) => {
                let p = if *signed { 'i' } else { 'u' };
                format!("{v}:{p}{bits}")
            }
            Self::Float(x) => format!("{x}"),
            Self::Bool(b) => format!("{b}"),
            Self::Str(s) if s.len() > 24 => format!("\"{}...\"(len={})", &s[..16], s.len()),
            Self::Str(s) => format!("{s:?}"),
            Self::Ptr { region, offset } => format!("ptr(r{region}+{offset})"),
            Self::Null => "NULL".to_string(),
            Self::Uninit => "<uninit>".to_string(),
            Self::Unknown => "<unknown>".to_string(),
        }
    }
}

impl fmt::Display for ConcreteVal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.fmt_short())
    }
}

/// Backing concrete allocation for stack arrays, heap buffers, structs, and params.
#[derive(Clone, Debug)]
pub struct ConcreteRegion {
    pub alloc_kind: AllocKind,
    pub elem_bytes: usize,
    pub cap_elems: usize,
    pub alive: bool,
    pub init_len: usize,
    pub default_val: ConcreteVal,
    pub elems: Vec<ConcreteVal>,
    pub fields: BTreeMap<String, ConcreteVal>,
    pub str_val: Option<String>,
    pub alloc_span: (u32, u32),
}

impl ConcreteRegion {
    pub fn new(
        alloc_kind: AllocKind,
        elem_bytes: usize,
        cap_elems: usize,
        default_val: ConcreteVal,
        init_len: usize,
        alloc_span: (u32, u32),
    ) -> Self {
        Self {
            alloc_kind,
            elem_bytes: elem_bytes.max(1),
            cap_elems,
            alive: true,
            init_len: init_len.min(cap_elems),
            default_val,
            elems: Vec::new(),
            fields: BTreeMap::new(),
            str_val: None,
            alloc_span,
        }
    }

    /// Marks the entire region zero-initialized (ISO C `calloc` or `{0}` brace init).
    pub fn zero_init(&mut self) {
        self.default_val = ConcreteVal::Int(0, (self.elem_bytes.min(8) * 8) as u8, true);
        self.elems.clear();
        self.init_len = self.cap_elems;
        if self.cap_elems > 0 {
            self.str_val = Some(String::new());
        }
    }

    /// Returns the total byte capacity of this region.
    #[inline]
    pub fn byte_cap(&self) -> usize {
        self.cap_elems.saturating_mul(self.elem_bytes)
    }

    fn read_slot(&self, idx: usize) -> ConcreteVal {
        if let Some(s) = &self.str_val {
            let bytes = s.as_bytes();
            if idx < bytes.len() {
                return ConcreteVal::Int(bytes[idx] as i128, 8, true);
            }
            if idx == bytes.len() {
                return ConcreteVal::Int(0, 8, true);
            }
        }
        if idx < self.elems.len() {
            self.elems[idx].clone()
        } else {
            self.default_val.clone()
        }
    }

    fn write_slot(&mut self, idx: usize, val: ConcreteVal) {
        if idx >= MAX_MATERIALIZED_ELEMS {
            return;
        }
        if idx >= self.elems.len() {
            self.elems.resize(idx + 1, self.default_val.clone());
        }
        self.elems[idx] = val.clone();
        if idx >= self.init_len {
            self.init_len = idx + 1;
        }
        if idx == 0 && matches!(val, ConcreteVal::Int(0, _, _)) && self.str_val.is_none() {
            self.str_val = Some(String::new());
        }
    }
}

/// Bounded concrete memory store with exact lifetime, bounds, and init checks.
#[derive(Clone, Debug)]
pub struct ConcreteHeap {
    pub regions: Vec<ConcreteRegion>,
    pub max_regions: usize,
    pub hit_region_limit: bool,
}

impl ConcreteHeap {
    pub fn new(max_regions: usize) -> Self {
        Self {
            regions: Vec::new(),
            max_regions,
            hit_region_limit: false,
        }
    }

    /// Allocates a new region and returns `Some(region_id)`, or `None` at capacity.
    pub fn alloc(&mut self, region: ConcreteRegion) -> Option<usize> {
        if self.regions.len() >= self.max_regions {
            self.hit_region_limit = true;
            return None;
        }
        let id = self.regions.len();
        self.regions.push(region);
        Some(id)
    }

    pub fn get(&self, id: usize) -> Option<&ConcreteRegion> {
        self.regions.get(id)
    }

    pub fn get_mut(&mut self, id: usize) -> Option<&mut ConcreteRegion> {
        self.regions.get_mut(id)
    }

    /// Frees a pointer per ISO C `free(p)` rules (`free(NULL)` is a no-op).
    pub fn free_ptr(
        &mut self,
        ptr: &ConcreteVal,
        span: (u32, u32),
        faults: &mut Vec<ObservedFault>,
    ) {
        match ptr {
            ConcreteVal::Null => {}
            ConcreteVal::Ptr { region, offset } => {
                let Some(reg) = self.regions.get_mut(*region) else {
                    faults.push(ObservedFault {
                        kind: FaultKind::InvalidFree,
                        span,
                        detail: format!("free of unknown region r{region}"),
                    });
                    return;
                };
                if *offset != 0 {
                    faults.push(ObservedFault {
                        kind: FaultKind::InvalidFree,
                        span,
                        detail: format!("free of offset pointer r{region}+{offset}"),
                    });
                    return;
                }
                if !matches!(
                    reg.alloc_kind,
                    AllocKind::Malloc | AllocKind::NewScalar | AllocKind::NewArray
                ) {
                    faults.push(ObservedFault {
                        kind: FaultKind::InvalidFree,
                        span,
                        detail: format!("free of non-heap {:?} region r{region}", reg.alloc_kind),
                    });
                    return;
                }
                if !reg.alive {
                    faults.push(ObservedFault {
                        kind: FaultKind::DoubleFree,
                        span,
                        detail: format!("double free of region r{region}"),
                    });
                    return;
                }
                reg.alive = false;
            }
            ConcreteVal::Uninit => faults.push(ObservedFault {
                kind: FaultKind::UninitRead,
                span,
                detail: "free of uninitialized pointer".to_string(),
            }),
            ConcreteVal::Int(..)
            | ConcreteVal::Float(..)
            | ConcreteVal::Bool(..)
            | ConcreteVal::Str(_) => {
                faults.push(ObservedFault {
                    kind: FaultKind::InvalidFree,
                    span,
                    detail: format!("free of non-pointer value {ptr}"),
                });
            }
            ConcreteVal::Unknown => {}
        }
    }

    /// Reads element `index` from `ptr` with null, UAF, OOB, and uninit checks.
    pub fn read_index(
        &self,
        ptr: &ConcreteVal,
        index: i64,
        span: (u32, u32),
        faults: &mut Vec<ObservedFault>,
    ) -> ConcreteVal {
        let (region, offset) = match ptr {
            ConcreteVal::Null => {
                faults.push(ObservedFault {
                    kind: FaultKind::NullDeref,
                    span,
                    detail: "null pointer read".to_string(),
                });
                return ConcreteVal::Unknown;
            }
            ConcreteVal::Ptr { region, offset } => (*region, *offset),
            ConcreteVal::Uninit => {
                faults.push(ObservedFault {
                    kind: FaultKind::UninitRead,
                    span,
                    detail: "read through uninitialized pointer".to_string(),
                });
                return ConcreteVal::Unknown;
            }
            ConcreteVal::Str(s) => {
                if index < 0 || index as usize > s.len() {
                    faults.push(ObservedFault {
                        kind: FaultKind::OobRead,
                        span,
                        detail: format!(
                            "string read index {index} out of bounds for len {}",
                            s.len()
                        ),
                    });
                    return ConcreteVal::Unknown;
                }
                let b = s.as_bytes().get(index as usize).copied().unwrap_or(0);
                return ConcreteVal::Int(b as i128, 8, true);
            }
            _ => return ConcreteVal::Unknown,
        };
        let Some(reg) = self.regions.get(region) else {
            return ConcreteVal::Unknown;
        };
        if !reg.alive {
            faults.push(ObservedFault {
                kind: FaultKind::UseAfterFree,
                span,
                detail: format!("read from freed region r{region}"),
            });
            return ConcreteVal::Unknown;
        }
        let eff = offset.saturating_add(index);
        if eff < 0 || eff as usize >= reg.cap_elems {
            faults.push(ObservedFault {
                kind: FaultKind::OobRead,
                span,
                detail: format!(
                    "read index {eff} out of bounds for capacity {}",
                    reg.cap_elems
                ),
            });
            return ConcreteVal::Unknown;
        }
        let val = reg.read_slot(eff as usize);
        if matches!(val, ConcreteVal::Uninit) {
            faults.push(ObservedFault {
                kind: FaultKind::UninitRead,
                span,
                detail: format!("read of uninitialized element r{region}[{eff}]"),
            });
        }
        val
    }

    /// Writes `val` to element `index` of `ptr` with null, UAF, and buffer-overflow checks.
    pub fn write_index(
        &mut self,
        ptr: &ConcreteVal,
        index: i64,
        val: ConcreteVal,
        span: (u32, u32),
        faults: &mut Vec<ObservedFault>,
    ) {
        let (region, offset) = match ptr {
            ConcreteVal::Null => {
                faults.push(ObservedFault {
                    kind: FaultKind::NullDeref,
                    span,
                    detail: "null pointer write".to_string(),
                });
                return;
            }
            ConcreteVal::Ptr { region, offset } => (*region, *offset),
            ConcreteVal::Uninit => {
                faults.push(ObservedFault {
                    kind: FaultKind::UninitRead,
                    span,
                    detail: "write through uninitialized pointer".to_string(),
                });
                return;
            }
            _ => return,
        };
        let Some(reg) = self.regions.get_mut(region) else {
            return;
        };
        if !reg.alive {
            faults.push(ObservedFault {
                kind: FaultKind::UseAfterFree,
                span,
                detail: format!("write to freed region r{region}"),
            });
            return;
        }
        let eff = offset.saturating_add(index);
        if eff < 0 || eff as usize >= reg.cap_elems {
            faults.push(ObservedFault {
                kind: FaultKind::BufferOverflow,
                span,
                detail: format!(
                    "write index {eff} out of bounds for capacity {}",
                    reg.cap_elems
                ),
            });
            return;
        }
        reg.write_slot(eff as usize, val);
    }

    /// Reads named field `field` from `ptr` with null, UAF, and uninit checks.
    pub fn read_field(
        &self,
        ptr: &ConcreteVal,
        field: &str,
        span: (u32, u32),
        faults: &mut Vec<ObservedFault>,
    ) -> ConcreteVal {
        let region = match ptr {
            ConcreteVal::Null => {
                faults.push(ObservedFault {
                    kind: FaultKind::NullDeref,
                    span,
                    detail: format!("null pointer field read '.{field}'"),
                });
                return ConcreteVal::Unknown;
            }
            ConcreteVal::Ptr { region, .. } => *region,
            ConcreteVal::Uninit => {
                faults.push(ObservedFault {
                    kind: FaultKind::UninitRead,
                    span,
                    detail: format!("field read '.{field}' through uninitialized pointer"),
                });
                return ConcreteVal::Unknown;
            }
            _ => return ConcreteVal::Unknown,
        };
        let Some(reg) = self.regions.get(region) else {
            return ConcreteVal::Unknown;
        };
        if !reg.alive {
            faults.push(ObservedFault {
                kind: FaultKind::UseAfterFree,
                span,
                detail: format!("field read '.{field}' on freed region r{region}"),
            });
            return ConcreteVal::Unknown;
        }
        match reg.fields.get(field) {
            Some(v) => {
                if matches!(v, ConcreteVal::Uninit) {
                    faults.push(ObservedFault {
                        kind: FaultKind::UninitRead,
                        span,
                        detail: format!("read of uninitialized field '.{field}'"),
                    });
                }
                v.clone()
            }
            None if reg.alloc_kind == AllocKind::Param => ConcreteVal::Unknown,
            None => reg.default_val.clone(),
        }
    }

    /// Writes named field `field` on `ptr` with null and UAF checks.
    pub fn write_field(
        &mut self,
        ptr: &ConcreteVal,
        field: &str,
        val: ConcreteVal,
        span: (u32, u32),
        faults: &mut Vec<ObservedFault>,
    ) {
        let region = match ptr {
            ConcreteVal::Null => {
                faults.push(ObservedFault {
                    kind: FaultKind::NullDeref,
                    span,
                    detail: format!("null pointer field write '.{field}'"),
                });
                return;
            }
            ConcreteVal::Ptr { region, .. } => *region,
            ConcreteVal::Uninit => {
                faults.push(ObservedFault {
                    kind: FaultKind::UninitRead,
                    span,
                    detail: format!("field write '.{field}' through uninitialized pointer"),
                });
                return;
            }
            _ => return,
        };
        let Some(reg) = self.regions.get_mut(region) else {
            return;
        };
        if !reg.alive {
            faults.push(ObservedFault {
                kind: FaultKind::UseAfterFree,
                span,
                detail: format!("field write '.{field}' on freed region r{region}"),
            });
            return;
        }
        reg.fields.insert(field.to_string(), val);
        if reg.init_len == 0 && reg.cap_elems > 0 {
            reg.init_len = 1;
        }
    }

    /// Reads a NUL-terminated C string from `ptr`, checking null, UAF, and uninit.
    pub fn read_c_string(
        &self,
        ptr: &ConcreteVal,
        span: (u32, u32),
        faults: &mut Vec<ObservedFault>,
    ) -> Option<String> {
        match ptr {
            ConcreteVal::Str(s) => Some(s.clone()),
            ConcreteVal::Null => {
                faults.push(ObservedFault {
                    kind: FaultKind::NullDeref,
                    span,
                    detail: "null pointer passed as C string".to_string(),
                });
                None
            }
            ConcreteVal::Uninit => {
                faults.push(ObservedFault {
                    kind: FaultKind::UninitRead,
                    span,
                    detail: "uninitialized pointer passed as C string".to_string(),
                });
                None
            }
            ConcreteVal::Ptr { region, offset } => {
                let reg = self.regions.get(*region)?;
                if !reg.alive {
                    faults.push(ObservedFault {
                        kind: FaultKind::UseAfterFree,
                        span,
                        detail: format!("C string read from freed region r{region}"),
                    });
                    return None;
                }
                if *offset < 0 || *offset as usize >= reg.cap_elems {
                    faults.push(ObservedFault {
                        kind: FaultKind::OobRead,
                        span,
                        detail: format!("C string pointer offset {offset} out of bounds"),
                    });
                    return None;
                }
                if let Some(s) = &reg.str_val {
                    let start = (*offset as usize).min(s.len());
                    return Some(s[start..].to_string());
                }
                if reg.init_len == 0
                    || matches!(reg.read_slot(*offset as usize), ConcreteVal::Uninit)
                {
                    faults.push(ObservedFault {
                        kind: FaultKind::UninitRead,
                        span,
                        detail: format!("C string read from uninitialized buffer r{region}"),
                    });
                    return None;
                }
                let mut out = String::new();
                let mut i = *offset as usize;
                while i < reg.cap_elems && out.len() < MAX_STR_LEN {
                    match reg.read_slot(i) {
                        ConcreteVal::Int(0, _, _) => return Some(out),
                        ConcreteVal::Int(b, _, _) => out.push((b as u8) as char),
                        ConcreteVal::Uninit => {
                            faults.push(ObservedFault {
                                kind: FaultKind::UninitRead,
                                span,
                                detail: format!("uninitialized byte at r{region}[{i}]"),
                            });
                            return None;
                        }
                        _ => return None,
                    }
                    i += 1;
                }
                faults.push(ObservedFault {
                    kind: FaultKind::OobRead,
                    span,
                    detail: format!("unterminated C string read past capacity {}", reg.cap_elems),
                });
                None
            }
            _ => None,
        }
    }

    /// Writes string bytes + NUL terminator into `dst`, checking null, UAF, and overflow.
    pub fn write_c_string(
        &mut self,
        dst: &ConcreteVal,
        data: &str,
        max_bytes: Option<usize>,
        span: (u32, u32),
        faults: &mut Vec<ObservedFault>,
    ) -> bool {
        let (region, offset) = match dst {
            ConcreteVal::Null => {
                faults.push(ObservedFault {
                    kind: FaultKind::NullDeref,
                    span,
                    detail: "null pointer string write".to_string(),
                });
                return false;
            }
            ConcreteVal::Uninit => {
                faults.push(ObservedFault {
                    kind: FaultKind::UninitRead,
                    span,
                    detail: "string write through uninitialized pointer".to_string(),
                });
                return false;
            }
            ConcreteVal::Ptr { region, offset } => (*region, *offset),
            _ => return false,
        };
        let Some(reg) = self.regions.get_mut(region) else {
            return false;
        };
        if !reg.alive {
            faults.push(ObservedFault {
                kind: FaultKind::UseAfterFree,
                span,
                detail: format!("string write to freed region r{region}"),
            });
            return false;
        }
        let byte_cap = reg.byte_cap();
        if offset < 0 || offset as usize >= byte_cap {
            faults.push(ObservedFault {
                kind: FaultKind::BufferOverflow,
                span,
                detail: format!("string write offset {offset} out of bounds for {byte_cap} bytes"),
            });
            return false;
        }
        let avail = byte_cap - offset as usize;
        let clamped_len = data.len().min(MAX_STR_LEN);
        let needed = max_bytes.unwrap_or(clamped_len.saturating_add(1));
        if needed > avail {
            faults.push(ObservedFault {
                kind: FaultKind::BufferOverflow,
                span,
                detail: format!("write of {needed} bytes overflows remaining capacity {avail}"),
            });
            let take = avail.saturating_sub(1).min(clamped_len);
            let s = data[..take].to_string();
            reg.init_len = reg.cap_elems;
            reg.str_val = Some(s);
            return true;
        }
        let copy_len = match max_bytes {
            Some(n) => n.min(clamped_len),
            None => clamped_len,
        };
        let stored = data[..copy_len].to_string();
        let bytes_written = copy_len.saturating_add(usize::from(max_bytes.is_none()));
        reg.init_len = reg.init_len.max(
            (offset as usize)
                .saturating_add(bytes_written)
                .min(reg.cap_elems),
        );
        reg.str_val = Some(stored);
        true
    }
}

pub use crate::arith::{eval_binop, eval_cast, eval_unop, int_bounds};
