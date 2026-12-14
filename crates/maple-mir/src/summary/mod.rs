//! Unified bi-abductive intra-file and cross-file MIR summary engine.
//!
//! Extracts compact per-function summaries ([`MirFnSummary`]) from [`MirModule`]s
//! and composes them bottom-up across iterative Tarjan SCCs using a deterministic
//! 4-tier closed-world call resolver. Works identically for single-file (`1` module)
//! and whole-workspace (`N` modules) analyses without any file-count gating.

mod compose;
mod env;
mod extract;
mod extract_calls;
mod extract_compose;
mod extract_eval;
mod extract_sinks;
mod helpers;

#[cfg(test)]
mod tests;

use std::collections::{HashMap, HashSet};

use ironoak_hir::BinOp;
use maple_abi::MapleCharSet128;
use maple_vm::oracle::SinkGrammar;

use crate::ir::{AllocKind, FnId, LocalId, MirFn, MirModule, MirType};

pub use compose::build_workspace_summaries;

use compose::{
    import_candidate_stems, is_ctor_method_name, module_matches_import, simple_type_name,
    split_qualified_callee, unique_in_file,
};

/// Upper bound on instructions transferred per function pass to guarantee linear time.
pub(super) const MAX_SUMMARY_INSTS: usize = 4096;

/// Upper bound on CFG blocks for full per-block predecessor joining before falling back
/// to monotone single-pass transfer.
pub(super) const MAX_PER_BLOCK_CFG: usize = 256;

/// Maximum number of recorded string transforms tracked per local for behavioral probing.
pub(super) const MAX_STRING_TRANSFORMS: usize = 8;

/// Maximum length of tracked prefix/suffix string templates.
pub(super) const MAX_TEMPLATE_AFFIX_LEN: usize = 256;

// =============================================================================
// 1. Compact Summary IR Types
// =============================================================================

/// Stable workspace-wide identifier for a MIR function.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct SymFnKey {
    pub file_id: u32,
    pub fn_id: FnId,
}

/// Abstract value effect returned by or stored from a function.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum ValueEffect {
    #[default]
    Unknown,
    ConstInt(i128, MirType),
    ConstBool(bool),
    ConstStr(String),
    Null,
    Tainted {
        source_bits: u64,
        hazards: u64,
        charset: MapleCharSet128,
    },
    Alloc {
        kind: AllocKind,
        elem_bytes: u32,
        cap_elems: Option<i128>,
        cap_param: Option<(usize, u32)>,
        class_name: Option<String>,
    },
    Param(usize),
    ParamTransformed {
        param_idx: usize,
        clear_hazards: u64,
        charset: Option<MapleCharSet128>,
        prefix: String,
        suffix: String,
        numeric_cast: Option<MirType>,
    },
    GlobalRead(String),
    ThisFieldRead(String),
    ThisFieldTemplate {
        field: String,
        prefix: String,
        suffix: String,
    },
    DerefParam(usize),
}

impl ValueEffect {
    /// Returns `true` if this effect represents attacker-tainted data.
    #[inline]
    pub const fn is_tainted(&self) -> bool {
        matches!(self, Self::Tainted { .. })
    }

    /// Sound upper-bound join of two [`ValueEffect`]s across CFG branches.
    pub fn join(&self, other: &Self) -> Self {
        if self == other {
            return self.clone();
        }
        match (self, other) {
            (Self::Unknown, x) | (x, Self::Unknown) => x.clone(),

            (
                Self::Tainted {
                    source_bits: s1,
                    hazards: h1,
                    charset: c1,
                },
                Self::Tainted {
                    source_bits: s2,
                    hazards: h2,
                    charset: c2,
                },
            ) => Self::Tainted {
                source_bits: s1 | s2,
                hazards: h1 | h2,
                charset: c1.union(*c2),
            },
            (t @ Self::Tainted { .. }, _) | (_, t @ Self::Tainted { .. }) => t.clone(),

            (Self::Param(p1), Self::Param(p2)) if p1 == p2 => Self::Param(*p1),
            (Self::Param(p1), Self::ParamTransformed { param_idx: p2, .. })
            | (Self::ParamTransformed { param_idx: p2, .. }, Self::Param(p1))
                if p1 == p2 =>
            {
                Self::Param(*p1)
            }
            (
                Self::ParamTransformed {
                    param_idx: p1,
                    clear_hazards: h1,
                    charset: c1,
                    prefix: pre1,
                    suffix: suf1,
                    numeric_cast: nc1,
                },
                Self::ParamTransformed {
                    param_idx: p2,
                    clear_hazards: h2,
                    charset: c2,
                    prefix: pre2,
                    suffix: suf2,
                    numeric_cast: nc2,
                },
            ) if p1 == p2 => Self::ParamTransformed {
                param_idx: *p1,
                clear_hazards: h1 & h2,
                charset: match (c1, c2) {
                    (Some(a), Some(b)) => Some(a.union(*b)),
                    _ => None,
                },
                prefix: if pre1 == pre2 {
                    pre1.clone()
                } else {
                    String::new()
                },
                suffix: if suf1 == suf2 {
                    suf1.clone()
                } else {
                    String::new()
                },
                numeric_cast: if nc1 == nc2 { nc1.clone() } else { None },
            },

            (
                Self::Alloc {
                    kind: k1,
                    elem_bytes: e1,
                    cap_elems: cap1,
                    cap_param: cp1,
                    class_name: cls1,
                },
                Self::Alloc {
                    kind: k2,
                    elem_bytes: e2,
                    cap_elems: cap2,
                    cap_param: cp2,
                    class_name: cls2,
                },
            ) if k1 == k2 => Self::Alloc {
                kind: *k1,
                elem_bytes: if e1 == e2 { *e1 } else { 1 },
                cap_elems: if cap1 == cap2 { *cap1 } else { None },
                cap_param: if cp1 == cp2 { *cp1 } else { None },
                class_name: if cls1 == cls2 { cls1.clone() } else { None },
            },
            // Common allocator pattern: `if (!p) return NULL; return p;` preserves `Alloc`.
            (a @ Self::Alloc { .. }, Self::Null) | (Self::Null, a @ Self::Alloc { .. }) => {
                a.clone()
            }

            (p @ (Self::Param(_) | Self::ParamTransformed { .. } | Self::DerefParam(_)), other)
            | (other, p @ (Self::Param(_) | Self::ParamTransformed { .. } | Self::DerefParam(_)))
                if matches!(
                    other,
                    Self::ConstInt(..) | Self::ConstBool(_) | Self::ConstStr(_) | Self::Null
                ) =>
            {
                p.clone()
            }

            (
                r @ (Self::GlobalRead(_) | Self::ThisFieldRead(_) | Self::ThisFieldTemplate { .. }),
                other,
            )
            | (
                other,
                r @ (Self::GlobalRead(_) | Self::ThisFieldRead(_) | Self::ThisFieldTemplate { .. }),
            ) if matches!(
                other,
                Self::ConstInt(..) | Self::ConstBool(_) | Self::ConstStr(_) | Self::Null
            ) =>
            {
                r.clone()
            }

            _ => Self::Unknown,
        }
    }
}

/// Bounded numeric or floating-point range effect propagated across call boundaries,
/// return values, out-parameters, globals, and receiver fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NumRangeEffect {
    pub lo: i128,
    pub hi: i128,
    pub ty: MirType,
    pub external: bool,
    pub may_be_zero: bool,
}

impl NumRangeEffect {
    /// Full representable range for `ty` (integer type bounds or unbounded float range).
    pub fn full_type(ty: MirType, external: bool) -> Self {
        let (lo, hi) = ty.int_bounds().unwrap_or((i128::MIN, i128::MAX));
        let may_be_zero = lo <= 0 && hi >= 0;
        Self {
            lo,
            hi,
            ty,
            external,
            may_be_zero,
        }
    }

    /// Exact singleton integer range `[v, v]`.
    pub const fn exact_int(v: i128, ty: MirType, external: bool) -> Self {
        Self {
            lo: v,
            hi: v,
            ty,
            external,
            may_be_zero: v == 0,
        }
    }

    /// Closed integer range `[lo, hi]`.
    pub const fn range(lo: i128, hi: i128, ty: MirType, external: bool) -> Self {
        Self {
            lo,
            hi,
            ty,
            external,
            may_be_zero: lo <= 0 && hi >= 0,
        }
    }

    /// Floating-point range effect (extremal or constant).
    pub const fn float_range(
        lo: i128,
        hi: i128,
        bits: u8,
        external: bool,
        may_be_zero: bool,
    ) -> Self {
        Self {
            lo,
            hi,
            ty: MirType::Float { bits },
            external,
            may_be_zero,
        }
    }

    /// Sound upper-bound join of two numeric ranges across CFG branches.
    pub fn join(&self, other: &Self) -> Self {
        let lo = self.lo.min(other.lo);
        let hi = self.hi.max(other.hi);
        let ty = if self.ty == other.ty {
            self.ty.clone()
        } else if self.ty.is_float() || other.ty.is_float() {
            let b1 = match self.ty {
                MirType::Float { bits } => bits,
                _ => 0,
            };
            let b2 = match other.ty {
                MirType::Float { bits } => bits,
                _ => 0,
            };
            MirType::Float {
                bits: b1.max(b2).max(32),
            }
        } else if self.ty.is_int() {
            self.ty.clone()
        } else {
            other.ty.clone()
        };
        Self {
            lo,
            hi,
            ty,
            external: self.external || other.external,
            may_be_zero: self.may_be_zero || other.may_be_zero || (lo <= 0 && hi >= 0),
        }
    }
}

/// Out-parameter write recorded for C++ `T&`, C `*out`, C# `out`/`ref`, and PHP `&$x`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OutParamWrite {
    pub param_idx: usize,
    pub effect: ValueEffect,
    pub span: (u32, u32),
}

/// Write to a field (or indexed field element) of `this` inside a constructor or method.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldWrite {
    pub field: String,
    pub index: Option<i64>,
    pub effect: ValueEffect,
    pub span: (u32, u32),
}

/// Write to a module- or file-scoped global / static variable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GlobalWrite {
    pub global_name: String,
    pub effect: ValueEffect,
    pub span: (u32, u32),
}

/// Parameter deallocation recorded for `free` / `delete` / `delete[]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamFree {
    pub param_idx: usize,
    pub kind: AllocKind,
    pub span: (u32, u32),
}

/// Sink metadata template attached to a [`SinkTrigger`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SinkTemplate {
    pub rule_id: u32,
    pub hazard_mask: u64,
    pub grammar: Option<SinkGrammar>,
    pub prefix: String,
    pub suffix: String,
    pub span: (u32, u32),
}

/// Trigger describing which caller-controlled slot flows into a sink inside this function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SinkTrigger {
    Param {
        param_idx: usize,
        template: SinkTemplate,
    },
    Global {
        global_name: String,
        template: SinkTemplate,
    },
    ThisField {
        field: String,
        template: SinkTemplate,
    },
}

/// Parameter precondition fault template for bi-abductive memory/arithmetic defect checking.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParamFaultTemplate {
    NullDeref {
        param_idx: usize,
        span: (u32, u32),
    },
    DivByZero {
        param_idx: usize,
        is_float: bool,
        span: (u32, u32),
    },
    OobAccess {
        param_idx: usize,
        cap_elems: i128,
        is_write: bool,
        span: (u32, u32),
    },
    PtrIndexAccess {
        param_idx: usize,
        index: i128,
        is_write: bool,
        span: (u32, u32),
    },
    UninitRead {
        param_idx: usize,
        span: (u32, u32),
    },
}

/// Inter-procedural numeric and float fault template covering integer overflow,
/// narrowing casts, global/field division-by-zero, and unbounded collection/array allocation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NumericFaultTemplate {
    IntOverflow {
        param_idx: usize,
        op: BinOp,
        rhs_const: Option<i128>,
        ty: MirType,
        span: (u32, u32),
    },
    NarrowingCast {
        param_idx: usize,
        dst_ty: MirType,
        span: (u32, u32),
    },
    GlobalIntOverflow {
        global_name: String,
        op: BinOp,
        rhs_const: Option<i128>,
        ty: MirType,
        span: (u32, u32),
    },
    FieldIntOverflow {
        field: String,
        op: BinOp,
        rhs_const: Option<i128>,
        ty: MirType,
        span: (u32, u32),
    },
    GlobalNarrowingCast {
        global_name: String,
        dst_ty: MirType,
        span: (u32, u32),
    },
    FieldNarrowingCast {
        field: String,
        dst_ty: MirType,
        span: (u32, u32),
    },
    GlobalDivByZero {
        global_name: String,
        is_float: bool,
        span: (u32, u32),
    },
    FieldDivByZero {
        field: String,
        is_float: bool,
        span: (u32, u32),
    },
    AllocSize {
        param_idx: usize,
        span: (u32, u32),
    },
    GlobalAllocSize {
        global_name: String,
        span: (u32, u32),
    },
    FieldAllocSize {
        field: String,
        span: (u32, u32),
    },
}

impl NumericFaultTemplate {
    /// Returns the source span of this numeric fault template.
    #[inline]
    pub const fn span(&self) -> (u32, u32) {
        match *self {
            Self::IntOverflow { span, .. }
            | Self::NarrowingCast { span, .. }
            | Self::GlobalIntOverflow { span, .. }
            | Self::FieldIntOverflow { span, .. }
            | Self::GlobalNarrowingCast { span, .. }
            | Self::FieldNarrowingCast { span, .. }
            | Self::GlobalDivByZero { span, .. }
            | Self::FieldDivByZero { span, .. }
            | Self::AllocSize { span, .. }
            | Self::GlobalAllocSize { span, .. }
            | Self::FieldAllocSize { span, .. } => span,
        }
    }
}

/// Complete bi-abductive MIR summary for one function, method, constructor, or `<module>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirFnSummary {
    pub key: SymFnKey,
    pub name: String,
    pub class_name: Option<String>,
    pub qualified_name: String,
    pub language: &'static str,
    pub is_constructor: bool,
    pub is_method: bool,
    pub ret: ValueEffect,
    pub ret_ty: MirType,
    pub out_param_writes: Vec<OutParamWrite>,
    pub this_field_writes: Vec<FieldWrite>,
    pub global_writes: Vec<GlobalWrite>,
    pub param_frees: Vec<ParamFree>,
    pub sink_triggers: Vec<SinkTrigger>,
    pub fault_templates: Vec<ParamFaultTemplate>,
    pub direct_callees: Vec<(String, Option<String>)>,
    pub behavioral_sanitizer_clear_mask: HashMap<usize, u64>,
    pub span: (u32, u32),
    /// Bounded numeric/float range returned by this function, if known.
    pub ret_num_range: Option<NumRangeEffect>,
    /// Numeric/float range written into by-ref/pointer out-parameters.
    pub out_param_num_ranges: Vec<(usize, NumRangeEffect)>,
    /// Numeric/float range stored into module/file-scope globals.
    pub global_num_writes: Vec<(String, NumRangeEffect)>,
    /// Numeric/float range stored into `this.<field>`.
    pub this_field_num_writes: Vec<(String, NumRangeEffect)>,
    /// Inter-procedural numeric & float fault templates (overflow, narrowing cast, global/field div-by-zero, alloc size).
    pub numeric_fault_templates: Vec<NumericFaultTemplate>,
    /// Global or class-field control-flag guards keyed by sink/fault span `(start, end) -> (flag_name, expected_truthy)`.
    pub sink_guards: HashMap<(u32, u32), (String, bool)>,
}

/// Closed-world summary repository and 4-tier deterministic call resolver.
#[derive(Clone, Debug, Default)]
pub struct WorkspaceSummaries {
    pub by_key: HashMap<SymFnKey, MirFnSummary>,
    pub by_file_and_name: HashMap<(u32, String), Vec<SymFnKey>>,
    pub by_class_method: HashMap<(String, String), Vec<SymFnKey>>,
    pub by_qualified: HashMap<String, Vec<SymFnKey>>,
    pub by_short_name: HashMap<String, Vec<SymFnKey>>,
    pub class_ctors: HashMap<String, Vec<SymFnKey>>,
    pub class_field_inits: HashMap<(String, String), ValueEffect>,
    pub global_init_effects: HashMap<(u32, String), ValueEffect>,
    pub called_fns: HashSet<SymFnKey>,
    pub resolved_edges: usize,
    /// $O(1)$ lookup from `file_id` to index in `modules`.
    pub(super) file_id_to_idx: HashMap<u32, usize>,
    /// $O(1)$ class inheritance table (`class_name -> simple base names`).
    pub(super) class_bases: HashMap<String, Vec<String>>,
    /// $O(1)$ lowercase file-stem to `file_id`s index for fast import resolution.
    pub(super) by_stem_lower: HashMap<String, Vec<u32>>,
    /// Precomputed normalized parent directory per `file_id`.
    pub(super) file_dirs: HashMap<u32, String>,
}

// =============================================================================
// 2. Public Helpers & Exact 4-Tier Call Resolver
// =============================================================================

/// Maps a built-in Maple SAST `rule_id` to its formal downstream [`SinkGrammar`].
#[inline]
pub const fn rule_id_to_sink_grammar(rule_id: u32) -> Option<SinkGrammar> {
    match rule_id {
        1 => Some(SinkGrammar::Sql),
        2 => Some(SinkGrammar::Shell),
        3 => Some(SinkGrammar::Html),
        4 => Some(SinkGrammar::FilePath),
        5 => Some(SinkGrammar::Ssrf),
        8 => Some(SinkGrammar::Ldap),
        9 => Some(SinkGrammar::XPath),
        10 => Some(SinkGrammar::CodeEval),
        11 => Some(SinkGrammar::UrlRedirect),
        12 => Some(SinkGrammar::HttpHeader),
        25 => Some(SinkGrammar::FormatString),
        _ => None,
    }
}

/// Maps a built-in Maple SAST `rule_id` to its Plane-3 injection hazard bit.
#[inline]
pub const fn rule_id_to_hazard_mask(rule_id: u32) -> u64 {
    match rule_id {
        1 => maple_abi::HAZ_SQLI,
        2 => maple_abi::HAZ_CMDI,
        3 => maple_abi::HAZ_XSS,
        4 => maple_abi::HAZ_PATH,
        5 => maple_abi::HAZ_SSRF,
        6 => maple_abi::HAZ_DESER,
        7 => maple_abi::HAZ_XXE,
        8 => maple_abi::HAZ_LDAPI,
        9 => maple_abi::HAZ_XPATHI,
        10 => maple_abi::HAZ_CODEI,
        11 => maple_abi::HAZ_REDIRECT,
        12 => maple_abi::HAZ_HEADER,
        15 => maple_abi::HAZ_TRUSTBOUND,
        _ => maple_abi::ALL_INJECTION_HAZ,
    }
}

/// Returns `true` when `template` exhibits standard ISO SQL DDL/DML syntax.
pub(crate) fn is_sql_template(template: &str) -> bool {
    let up = template.to_ascii_uppercase();
    let trimmed = up.trim_start();
    (trimmed.starts_with("SELECT ") && trimmed.contains(" FROM "))
        || trimmed.starts_with("INSERT INTO ")
        || (trimmed.starts_with("UPDATE ") && trimmed.contains(" SET "))
        || trimmed.starts_with("DELETE FROM ")
        || (trimmed.starts_with("WITH ")
            && trimmed.contains(" SELECT ")
            && trimmed.contains(" FROM "))
        || trimmed.starts_with("EXEC ")
}

fn is_xpath_template(template: &str) -> bool {
    let trimmed = template.trim_start();
    if trimmed.starts_with("//")
        && (trimmed.contains('[')
            || trimmed.contains("[@")
            || trimmed.contains("/text()")
            || trimmed.contains("contains("))
    {
        return true;
    }
    if trimmed.starts_with('/') && trimmed.contains("[@") {
        return true;
    }
    if (trimmed.contains("[@") && trimmed.contains(']')) || trimmed.contains("/text()") {
        return true;
    }
    trimmed.contains("ancestor::")
        || trimmed.contains("descendant::")
        || trimmed.contains("following-sibling::")
}

fn is_ldap_template(template: &str) -> bool {
    let low = template.trim().to_ascii_lowercase();
    if low.starts_with("(&(") || low.starts_with("(|(") || low.starts_with("(!(") {
        return true;
    }
    if low.starts_with('(')
        && low.ends_with(')')
        && [
            "(uid=",
            "(cn=",
            "(sn=",
            "(mail=",
            "(objectclass=",
            "(samaccountname=",
            "(memberof=",
            "(ou=",
            "(dc=",
            "(userprincipalname=",
            "(givenname=",
            "(displayname=",
        ]
        .iter()
        .any(|pat| low.contains(pat))
    {
        return true;
    }
    low.contains("dc=") && (low.contains("ou=") || low.contains("cn=") || low.contains("uid="))
}

fn is_html_template(template: &str) -> bool {
    let low = template.to_ascii_lowercase();
    if low.contains("<!--") {
        return true;
    }
    let bytes = low.as_bytes();
    let mut i = 0usize;
    while i + 2 < bytes.len() {
        if bytes[i] == b'<' {
            let next = bytes[i + 1];
            if (next.is_ascii_alphabetic() || (next == b'/' && bytes[i + 2].is_ascii_alphabetic()))
                && low[i + 1..].contains('>')
            {
                return true;
            }
        }
        i += 1;
    }
    for attr in ["href=", "src=", "style=", "action=", "formaction="] {
        if low.contains(attr) {
            return true;
        }
    }
    for (idx, _) in low.match_indices("on") {
        let preceded_ok = idx == 0 || matches!(bytes[idx - 1], b' ' | b'\t' | b'\n' | b'\r' | b'<');
        if preceded_ok {
            let rest = &bytes[idx + 2..];
            let alpha_len = rest.iter().take_while(|b| b.is_ascii_alphabetic()).count();
            if alpha_len >= 3 && rest.get(alpha_len) == Some(&b'=') {
                return true;
            }
        }
    }
    false
}

fn is_filepath_template(prefix: &str) -> bool {
    let p = prefix.trim_start();
    if p.starts_with("./") || p.starts_with("../") || p.starts_with(".\\") || p.starts_with("..\\")
    {
        return true;
    }
    let bytes = p.as_bytes();
    if bytes.len() >= 3
        && bytes[0].is_ascii_alphabetic()
        && bytes[1] == b':'
        && matches!(bytes[2], b'\\' | b'/')
    {
        return true;
    }
    let low = p.to_ascii_lowercase();
    [
        "/var/",
        "/tmp/",
        "/etc/",
        "/home/",
        "/opt/",
        "/srv/",
        "/usr/",
        "/data/",
        "/mnt/",
        "/app/",
        "/uploads/",
        "/files/",
        "/public/",
        "/static/",
    ]
    .iter()
    .any(|root| low.starts_with(root))
}

/// Pure Grammar-Driven Boundary Inference: inspects a dynamically constructed
/// tainted string template `(prefix, suffix, full_template)` crossing any
/// unresolved external call or external object store and infers the embedded
/// target language `(rule_id, SinkGrammar)` for strict verification by Maple's
/// differential parser oracles (`maple_vm::oracle::check_noninterference`).
pub(crate) fn infer_embedded_grammar(
    prefix: &str,
    suffix: &str,
    full_template: &str,
) -> Option<(u32, SinkGrammar)> {
    let _ = suffix;
    if is_sql_template(full_template) {
        return Some((1, SinkGrammar::Sql));
    }
    if is_xpath_template(full_template) {
        return Some((9, SinkGrammar::XPath));
    }
    if is_ldap_template(full_template) {
        return Some((8, SinkGrammar::Ldap));
    }
    if is_html_template(full_template) {
        return Some((3, SinkGrammar::Html));
    }
    if crate::state::is_location_header_prefix(prefix) {
        return Some((11, SinkGrammar::UrlRedirect));
    }
    let low_trim = full_template.trim_start().to_ascii_lowercase();
    if low_trim.starts_with("http://") || low_trim.starts_with("https://") {
        return Some((5, SinkGrammar::Ssrf));
    }
    if is_filepath_template(prefix) {
        return Some((4, SinkGrammar::FilePath));
    }
    None
}

/// Returns `true` when `name_lower` denotes an HTTP server-side session trust store
/// (`session`, `$_session`, `httpsession`, `flask.session`, `request.getsession`).
#[inline]
pub(crate) fn is_session_boundary_name(name_lower: &str) -> bool {
    name_lower == "session"
        || name_lower == "$_session"
        || name_lower == "httpsession"
        || name_lower.ends_with(".session")
        || name_lower.ends_with(".httpsession")
        || name_lower.ends_with(".getsession")
        || name_lower == "getsession"
        || name_lower.contains("httpsession")
}

/// Returns the implicit/explicit receiver `this`/`self`/`cls` [`LocalId`] of `func`, if any.
#[inline]
pub fn fn_this_local(func: &MirFn) -> Option<LocalId> {
    if !(func.is_method || func.is_constructor) {
        return None;
    }
    let first = *func.params.first()?;
    let local = func.locals.get(first.index())?;
    let clean = local.name.trim_start_matches('$');
    matches!(clean, "this" | "self" | "cls").then_some(first)
}

/// Returns the slice of explicit (non-receiver) parameter [`LocalId`]s matching call `args`.
#[inline]
pub fn fn_explicit_params(func: &MirFn) -> &[LocalId] {
    if fn_this_local(func).is_some() && !func.params.is_empty() {
        &func.params[1..]
    } else {
        &func.params
    }
}

impl WorkspaceSummaries {
    /// Looks up a function summary by its [`SymFnKey`].
    #[inline]
    pub fn get(&self, key: SymFnKey) -> Option<&MirFnSummary> {
        self.by_key.get(&key)
    }

    /// Looks up a [`MirModule`] by `file_id` in $O(1)$.
    #[inline]
    fn find_module<'a>(&self, modules: &'a [MirModule], file_id: u32) -> Option<&'a MirModule> {
        let &idx = self.file_id_to_idx.get(&file_id)?;
        modules.get(idx)
    }

    /// Collects candidate `file_id`s imported by `caller_mod` in $O(|\text{imports}|)$.
    fn imported_file_ids(&self, caller_mod: &MirModule, modules: &[MirModule]) -> Vec<u32> {
        if caller_mod.imports.is_empty() {
            return Vec::new();
        }
        let mut out = Vec::new();
        for imp in &caller_mod.imports {
            for stem in import_candidate_stems(&imp.module) {
                if let Some(fids) = self.by_stem_lower.get(&stem) {
                    for &fid in fids {
                        if fid != caller_mod.file_id
                            && !out.contains(&fid)
                            && self
                                .find_module(modules, fid)
                                .is_some_and(|m| module_matches_import(m, &imp.module))
                        {
                            out.push(fid);
                            if out.len() >= 64 {
                                return out;
                            }
                        }
                    }
                }
            }
        }
        out
    }

    /// Resolves the constructor of `class_name` visible from `caller_file_id`.
    pub fn resolve_ctor(
        &self,
        caller_file_id: u32,
        class_name: &str,
        modules: &[MirModule],
    ) -> Option<SymFnKey> {
        let simple = simple_type_name(class_name);
        let cands = self.class_ctors.get(simple)?;
        self.pick_best_candidate(cands, caller_file_id, modules)
    }

    /// Deterministic 4-tier closed-world call resolution:
    /// - Tier 1: Same-file exact class method or same-file function.
    /// - Tier 2: Exact qualified name (`class::method`) across workspace (preferring imports).
    /// - Tier 3: Imported module matching short name (or imported alias).
    /// - Tier 4: Unique workspace-wide definition (`len == 1` ONLY; never guesses on ambiguity).
    pub fn resolve_call(
        &self,
        caller_file_id: u32,
        caller_class: Option<&str>,
        receiver_class_hint: Option<&str>,
        callee_name: &str,
        modules: &[MirModule],
    ) -> Option<SymFnKey> {
        let trimmed = callee_name.trim();
        if trimmed.is_empty() {
            return None;
        }

        let (explicit_qual, short_name) = split_qualified_callee(trimmed);
        let recv_cls = receiver_class_hint
            .map(simple_type_name)
            .filter(|s| !s.is_empty())
            .or(explicit_qual);

        // Tier 1: Same-file exact class method or same-file function.
        if let Some(cls) = recv_cls {
            if let Some(key) =
                self.resolve_class_method_in_file(caller_file_id, cls, short_name, modules)
            {
                return Some(key);
            }
            if is_ctor_method_name(short_name, cls)
                && let Some(cands) = self.class_ctors.get(cls)
                && let Some(key) = unique_in_file(cands, caller_file_id)
            {
                return Some(key);
            }
        } else {
            if let Some(cls) = caller_class
                && let Some(key) =
                    self.resolve_class_method_in_file(caller_file_id, cls, short_name, modules)
            {
                return Some(key);
            }
            if let Some(cands) = self
                .by_file_and_name
                .get(&(caller_file_id, short_name.to_string()))
            {
                if cands.len() == 1 {
                    return Some(cands[0]);
                }
                if caller_class.is_none() {
                    let free: Vec<SymFnKey> = cands
                        .iter()
                        .copied()
                        .filter(|k| self.by_key.get(k).is_some_and(|s| s.class_name.is_none()))
                        .collect();
                    if free.len() == 1 {
                        return Some(free[0]);
                    }
                }
            }
        }

        // Tier 2: Exact qualified name (`class::method` or `module::fn`) across workspace.
        if let Some(cls) = recv_cls {
            if let Some(cands) = self
                .by_class_method
                .get(&(cls.to_string(), short_name.to_string()))
                && let Some(key) = self.pick_best_candidate(cands, caller_file_id, modules)
            {
                return Some(key);
            }
            if let Some(key) =
                self.resolve_inherited_method(caller_file_id, cls, short_name, modules)
            {
                return Some(key);
            }
            if is_ctor_method_name(short_name, cls)
                && let Some(key) = self.resolve_ctor(caller_file_id, cls, modules)
            {
                return Some(key);
            }
            if let Some(fids) = self.by_stem_lower.get(&cls.to_ascii_lowercase()) {
                let mut in_mod = Vec::new();
                for &fid in fids {
                    if let Some(cands) = self.by_file_and_name.get(&(fid, short_name.to_string())) {
                        for &k in cands {
                            if !in_mod.contains(&k) {
                                in_mod.push(k);
                            }
                        }
                    }
                }
                if let Some(key) = self.pick_best_candidate(&in_mod, caller_file_id, modules) {
                    return Some(key);
                }
            }
            return None;
        }
        if trimmed.contains("::")
            && let Some(cands) = self.by_qualified.get(trimmed)
            && let Some(key) = self.pick_best_candidate(cands, caller_file_id, modules)
        {
            return Some(key);
        }

        // Tier 3: Imported module matching short name (inverted via stem index: $O(|\text{imports}|)$).
        if let Some(caller_mod) = self.find_module(modules, caller_file_id)
            && !caller_mod.imports.is_empty()
        {
            for imp in &caller_mod.imports {
                for (orig, alias) in &imp.names {
                    let matched = alias.as_deref() == Some(short_name) || orig == short_name;
                    if matched {
                        let mut in_imp = Vec::new();
                        for stem in import_candidate_stems(&imp.module) {
                            if let Some(fids) = self.by_stem_lower.get(&stem) {
                                for &fid in fids {
                                    if self
                                        .find_module(modules, fid)
                                        .is_some_and(|m| module_matches_import(m, &imp.module))
                                        && let Some(cands) =
                                            self.by_file_and_name.get(&(fid, orig.clone()))
                                    {
                                        for &k in cands {
                                            if !in_imp.contains(&k) {
                                                in_imp.push(k);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(key) =
                            self.pick_best_candidate(&in_imp, caller_file_id, modules)
                        {
                            return Some(key);
                        }
                    }
                }
            }
            let imp_fids = self.imported_file_ids(caller_mod, modules);
            if !imp_fids.is_empty() {
                let mut imported = Vec::new();
                for fid in imp_fids {
                    if let Some(cands) = self.by_file_and_name.get(&(fid, short_name.to_string())) {
                        for &k in cands {
                            if !imported.contains(&k) {
                                imported.push(k);
                            }
                        }
                    }
                }
                if let Some(key) = self.pick_best_candidate(&imported, caller_file_id, modules) {
                    return Some(key);
                }
            }
        }

        // Tier 4: Unique workspace-wide definition (`len == 1` ONLY — never guess!).
        if let Some(cands) = self.by_short_name.get(short_name)
            && cands.len() == 1
        {
            return Some(cands[0]);
        }

        None
    }

    fn resolve_class_method_in_file(
        &self,
        file_id: u32,
        cls: &str,
        method: &str,
        modules: &[MirModule],
    ) -> Option<SymFnKey> {
        let qname = format!("{cls}::{method}");
        if let Some(cands) = self.by_file_and_name.get(&(file_id, qname))
            && cands.len() == 1
        {
            return Some(cands[0]);
        }
        if let Some(m) = self.find_module(modules, file_id)
            && let Some(c) = m.classes.iter().find(|c| c.name == cls)
        {
            for base in &c.bases {
                let base_simple = simple_type_name(base);
                let bq = format!("{base_simple}::{method}");
                if let Some(cands) = self.by_file_and_name.get(&(file_id, bq))
                    && cands.len() == 1
                {
                    return Some(cands[0]);
                }
            }
        }
        None
    }

    fn resolve_inherited_method(
        &self,
        caller_file_id: u32,
        cls: &str,
        method: &str,
        modules: &[MirModule],
    ) -> Option<SymFnKey> {
        let bases = self.class_bases.get(cls)?;
        if bases.is_empty() {
            return None;
        }
        let mut visited = HashSet::new();
        let mut frontier: Vec<&str> = Vec::with_capacity(bases.len());
        visited.insert(cls);
        for b in bases {
            if visited.insert(b.as_str()) {
                frontier.push(b.as_str());
            }
        }

        for _ in 0..4 {
            let mut next = Vec::new();
            for cur in frontier {
                if let Some(cands) = self
                    .by_class_method
                    .get(&(cur.to_string(), method.to_string()))
                    && let Some(key) = self.pick_best_candidate(cands, caller_file_id, modules)
                {
                    return Some(key);
                }
                if let Some(cur_bases) = self.class_bases.get(cur) {
                    for b in cur_bases {
                        if visited.insert(b.as_str()) {
                            next.push(b.as_str());
                        }
                    }
                }
            }
            if next.is_empty() {
                break;
            }
            frontier = next;
        }
        None
    }

    fn pick_best_candidate(
        &self,
        cands: &[SymFnKey],
        caller_file_id: u32,
        modules: &[MirModule],
    ) -> Option<SymFnKey> {
        if cands.is_empty() {
            return None;
        }
        if let Some(same_file) = unique_in_file(cands, caller_file_id) {
            return Some(same_file);
        }
        if cands.len() == 1 {
            return Some(cands[0]);
        }
        if cands.len() > 64 {
            return None;
        }
        if let Some(caller_mod) = self.find_module(modules, caller_file_id) {
            let caller_dir = self
                .file_dirs
                .get(&caller_file_id)
                .map(String::as_str)
                .unwrap_or("");
            if !caller_dir.is_empty() {
                let mut same_dir_found: Option<SymFnKey> = None;
                let mut same_dir_ambig = false;
                for &k in cands {
                    if self.file_dirs.get(&k.file_id).map(String::as_str) == Some(caller_dir) {
                        if same_dir_found.is_some() {
                            same_dir_ambig = true;
                            break;
                        }
                        same_dir_found = Some(k);
                    }
                }
                if !same_dir_ambig && let Some(k) = same_dir_found {
                    return Some(k);
                }
            }
            if !caller_mod.imports.is_empty() {
                let imported: Vec<SymFnKey> = cands
                    .iter()
                    .copied()
                    .filter(|k| {
                        self.find_module(modules, k.file_id).is_some_and(|target| {
                            caller_mod
                                .imports
                                .iter()
                                .any(|imp| module_matches_import(target, &imp.module))
                        })
                    })
                    .collect();
                if imported.len() == 1 {
                    return Some(imported[0]);
                }
                if imported.len() > 1 && !caller_dir.is_empty() {
                    let mut found: Option<SymFnKey> = None;
                    let mut ambig = false;
                    for k in imported {
                        if self.file_dirs.get(&k.file_id).map(String::as_str) == Some(caller_dir) {
                            if found.is_some() {
                                ambig = true;
                                break;
                            }
                            found = Some(k);
                        }
                    }
                    if !ambig && let Some(k) = found {
                        return Some(k);
                    }
                }
            }
        }
        None
    }
}
