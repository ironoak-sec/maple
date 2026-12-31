//! Phase 1 & Phase 2 Whole-Workspace Compositional Bi-Abduction Summaries.
//!
//! - Phase 1 (parallel per-file): `P2` pointer swap/free/rebind, `P3` return bounds,
//!   64-bit `(M, G)` dual-alphabet endomorphisms, Go `(T, error)` nil-with-err detection,
//!   caller preconditions `P_req` (`ParamPrecond`), and struct field schemas (`StructSchema`).
//! - Phase 2 (whole-workspace over `CodeGraph` + `WorkspaceIr` + `HeaderTable`):
//!   - Whole-workspace read-only/`const` global constant resolution (e.g. `GLOBAL_CONST_TRUE`),
//!   - CHA/RTA class hierarchy method dispatch,
//!   - Bottom-up interprocedural summary propagation (`Sigma_f = <P_req, Q_post>`),
//!   - Whole-workspace `CWE-134` self-witnessed variadic formatters,
//!   - Whole-workspace 4-axiom `EAP-RP` lock/resource pairs & AB-BA deadlock cycles.

use std::collections::{BTreeMap, BTreeSet};

use ironoak_hir::{
    AssignOp, BinOp, HirClass, HirExpr, HirFn, HirLiteral, HirStmt, HirTarget, HirType, parse_type,
};
use ironoak_ir::{FileId, ImportTarget};
use maple_core::axioms::{
    is_c_free, is_c_noreturn, is_c_struct_kw, is_c_union_kw, is_c_volatile_kw, is_class_ctor_name,
    is_go_error_ty, is_go_panic_kw, is_null_ident, is_receiver_ident, is_unsigned_type_tok,
};
use maple_core::{CodeGraph, ContractArchive, GraphFile, HeaderTable};

use crate::contracts::{FileImportMap, InRepoModIndex};
use crate::domain::{
    AbstractVal, AlphabetEndomorphism, CharSet, DualAlphabet, Env, Provenance, StringTemplate,
};
use crate::engine::{
    AnalyzeContext, collect_written_and_addr_vars, eval_expr, eval_literal, exec_stmts,
};
use crate::epistemic::RawFinding;
use crate::preproc::MacroTable;
use crate::pure_lang_cwes::{
    LockGraph, ResourceGraph, build_workspace_lock_graph, build_workspace_resource_graph,
    collect_format_polymorphism_witnesses,
};

#[derive(Clone, Debug)]
pub enum CondReturnKind {
    ParamNonNull {
        param_idx: usize,
        non_null_val: Box<AbstractVal>,
        null_val: Box<AbstractVal>,
    },
}

/// Bi-abduction parameter precondition `P_req` required of callers of function `f`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ParamPrecond {
    pub param_idx: usize,
    pub requires_nonnull: bool,
    pub requires_nonzero: bool,
}

impl ParamPrecond {
    /// Returns `true` iff `self` (head) requires strictly MORE from callers than `base`
    /// (`P_req(head) not <= P_req(base)`).
    pub fn strictly_stronger_than(&self, base: &Self) -> bool {
        (self.requires_nonnull && !base.requires_nonnull)
            || (self.requires_nonzero && !base.requires_nonzero)
    }
}

/// Compositional function summary `Sigma_f = <P_req, Q_post>`.
#[derive(Clone, Debug, Default)]
pub struct FnSummary {
    pub file_id: usize,
    pub name: String,
    pub class_name: Option<String>,
    pub frees_params: Vec<usize>,
    /// C/C++ pointer parameters that are never freed, returned, stored, addr-taken, or passed to any call.
    pub inert_ptr_params: Vec<usize>,
    pub mutates_ref_params: Vec<usize>,
    /// Post-state values written to C++ reference parameters (`int &data` — `_43` flow variant).
    pub ref_out_vals: BTreeMap<usize, AbstractVal>,
    pub swaps_deref_params: Vec<(usize, usize)>,
    pub return_val: Option<AbstractVal>,
    /// Unconditional constant boolean return for 0-arg pure predicates (`privateReturnsTrue()` / `_08`).
    pub return_const_bool: Option<bool>,
    pub cond_return: Option<CondReturnKind>,
    pub returns_param_idx: Option<usize>,
    /// Constructor/setter parameter-to-receiver-field map (`param_idx -> field_name`, e.g. `$this->data = $input`).
    pub ctor_param_to_field: BTreeMap<usize, String>,
    /// Constructor direct field assignments from external sources (`$this->input = $_GET[...]`, `$this->input['k'] = $_GET[...]`).
    pub ctor_field_vals: BTreeMap<String, AbstractVal>,
    /// Getter method returning receiver field directly (`return $this->data;` or `return $this->data['k'];`).
    pub returns_field: Option<String>,
    /// Optional constant subscript key on `returns_field` (`return $this->input['realOne'];` / `return $this->input[1];`).
    pub returns_field_key: Option<String>,
    /// Receiver fields overwritten by an opaque call inside this method (`$this->data = opaque($this->data)`).
    pub opaque_mutates_fields: BTreeSet<String>,
    pub output_endo: Option<AlphabetEndomorphism>,
    pub always_terminates: bool,
    /// Go `(T, error)`: true iff function has a reachable `return nil, <non-nil>` path.
    pub go_can_return_nil_with_err: bool,
    /// Go 2-value return signature: whether the 1st return is a pointer (`*T`) and 2nd is `error`.
    pub go_first_return_is_ptr: Option<bool>,
    pub go_second_return_is_error: Option<bool>,
    /// Bi-abduction preconditions `P_req` inferred on parameters.
    pub preconds: Vec<ParamPrecond>,
    /// Direct wrapper calls applied to parameter 0 (for `Delta-WPDS` helper-extraction invariance).
    pub param_wrappers: BTreeSet<String>,
    /// ISO C/C++ declared return type & parameter types for workspace-wide function-pointer cast verification (`CWE-843`).
    pub fn_ret_ty: Option<String>,
    pub fn_param_tys: Vec<Option<String>>,
    pub fn_is_variadic: bool,
}

#[derive(Clone, Debug, Default)]
pub struct StructSchema {
    pub fields: BTreeMap<String, BTreeMap<String, HirType>>,
    /// Declared field order per struct/class for C++ aggregate brace-init & positional constructors.
    pub field_order: BTreeMap<String, Vec<String>>,
    pub struct_sizes: BTreeMap<String, usize>,
    /// Class inheritance map (`Derived -> [Base...]`) for CHA/RTA dispatch.
    pub class_bases: BTreeMap<String, Vec<String>>,
    /// ISO C11 §6.7.2.1 `union` / `typedef union` type names for exact member aliasing (`_34`).
    pub union_types: BTreeSet<String>,
}

impl StructSchema {
    pub fn record_classes(&mut self, language: &str, classes: &[HirClass]) {
        for cls in classes {
            if !cls.bases.is_empty() {
                self.class_bases.insert(cls.name.clone(), cls.bases.clone());
            }
            let entry = self.fields.entry(cls.name.clone()).or_default();
            let order_entry = self.field_order.entry(cls.name.clone()).or_default();
            let mut total_bytes = 0usize;
            let last_idx = cls.fields.len().saturating_sub(1);
            for (idx, f) in cls.fields.iter().enumerate() {
                if !f.name.is_empty() && !order_entry.contains(&f.name) {
                    order_entry.push(f.name.clone());
                }
                if let Some(ref ty_str) = f.ty {
                    let ty_clean = if language == "go" {
                        ty_str.split('`').next().unwrap_or(ty_str).trim()
                    } else {
                        ty_str.as_str()
                    };
                    let mut parsed = parse_type(language, ty_clean);
                    // Pre-C99 Flexible Array Member exemption on final struct field (`cap <= 1`).
                    if matches!(language, "c" | "cpp")
                        && idx == last_idx
                        && parsed.fixed_array_len().is_some_and(|l| l <= 1)
                    {
                        parsed.array_dims.clear();
                    }
                    let f_sz = if let Some(len) = parsed.fixed_array_len() {
                        len * parsed.element_byte_size().unwrap_or(4)
                    } else {
                        parsed.element_byte_size().unwrap_or(8)
                    };
                    total_bytes += f_sz;
                    entry.insert(f.name.clone(), parsed);
                }
            }
            if total_bytes > 0 {
                self.struct_sizes.insert(cls.name.clone(), total_bytes);
            }
        }
    }

    /// Computes C ABI `(byte_offset, byte_end)` of `field_name` inside `struct_name` (respecting unions).
    pub fn field_byte_range(&self, struct_name: &str, field_name: &str) -> Option<(i128, i128)> {
        let fields_map = self.fields.get(struct_name)?;
        let order = self.field_order.get(struct_name)?;
        let is_union = self.union_types.contains(struct_name);
        let mut offset = 0i128;
        for fname in order {
            let fty = fields_map.get(fname)?;
            let elem_sz = fty.element_byte_size().unwrap_or(4) as i128;
            let align = elem_sz.clamp(1, 8);
            let f_sz = if let Some(len) = fty.fixed_array_len() {
                (len as i128) * elem_sz
            } else {
                elem_sz
            };
            if is_union {
                if fname == field_name {
                    return Some((0, f_sz));
                }
            } else {
                let rem = offset % align;
                if rem != 0 {
                    offset += align - rem;
                }
                if fname == field_name {
                    return Some((offset, offset + f_sz));
                }
                offset += f_sz;
            }
        }
        None
    }

    /// Fallback C++ struct/class data-member recovery when a class definition with inheritance
    /// or inline methods lowers with empty `cls.fields` (e.g. `struct HeldValue : Base { std::string v; ... };`).
    pub fn record_cpp_class_fields_from_src(&mut self, classes: &[HirClass], source: &str) {
        for cls in classes {
            if cls.name.is_empty() || !cls.fields.is_empty() {
                continue;
            }
            let start = (cls.span.start as usize).min(source.len());
            let end = (cls.span.end as usize).min(source.len());
            let Some(raw) = source.get(start..end) else {
                continue;
            };
            let Some(lb) = raw.find('{') else {
                continue;
            };
            let Some(rb) = raw.rfind('}') else {
                continue;
            };
            if rb <= lb {
                continue;
            }
            let inner = &raw[lb + 1..rb];
            let order_entry = self.field_order.entry(cls.name.clone()).or_default();
            // Walk top-level `;`-terminated member declarations inside `{ ... }` (ignoring method bodies).
            let mut depth_brace = 0i32;
            let mut depth_paren = 0i32;
            let mut seg_start = 0usize;
            for (i, ch) in inner.char_indices() {
                match ch {
                    '{' => depth_brace += 1,
                    '}' => {
                        depth_brace = (depth_brace - 1).max(0);
                        if depth_brace == 0 {
                            seg_start = i + 1;
                        }
                    }
                    '(' => depth_paren += 1,
                    ')' => depth_paren = (depth_paren - 1).max(0),
                    ';' if depth_brace == 0 && depth_paren == 0 => {
                        let decl = inner[seg_start..i].trim();
                        seg_start = i + 1;
                        if decl.is_empty() || decl.contains('(') || decl.contains('{') {
                            continue;
                        }
                        let clean = decl.split('=').next().unwrap_or(decl).trim();
                        if let Some((_ty_s, fname)) = split_c_field_decl(clean)
                            && !order_entry.contains(&fname)
                        {
                            order_entry.push(fname);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    /// Fallback Go struct field-type recovery when `ironoak-hir` lowers Go `non_bracket_type`
    /// fields with `f.ty == None` (e.g. `type Finding struct { RiskScore float64 `json:"..."` }`).
    pub fn record_go_struct_fields_from_src(&mut self, classes: &[HirClass], source: &str) {
        for cls in classes {
            if cls.name.is_empty() {
                continue;
            }
            let start = (cls.span.start as usize).min(source.len());
            let end = (cls.span.end as usize).min(source.len());
            let Some(raw) = source.get(start..end) else {
                continue;
            };
            let Some(lb) = raw.find('{') else {
                continue;
            };
            let Some(rb) = raw.rfind('}') else {
                continue;
            };
            if rb <= lb {
                continue;
            }
            let inner = &raw[lb + 1..rb];
            let entry = self.fields.entry(cls.name.clone()).or_default();
            let order_entry = self.field_order.entry(cls.name.clone()).or_default();
            let mut depth = 0i32;
            for line in inner.lines() {
                let no_comment = line.split("//").next().unwrap_or(line);
                let prev_depth = depth;
                for ch in no_comment.chars() {
                    match ch {
                        '{' | '(' | '[' => depth += 1,
                        '}' | ')' | ']' => depth = (depth - 1).max(0),
                        _ => {}
                    }
                }
                if prev_depth != 0 || depth != 0 {
                    continue;
                }
                let clean = no_comment.split('`').next().unwrap_or(no_comment).trim();
                if clean.is_empty() || clean.contains('(') || clean.contains('{') {
                    continue;
                }
                let toks: Vec<&str> = clean.split_whitespace().collect();
                if toks.len() < 2 {
                    continue;
                }
                let ty_tok = toks[toks.len() - 1];
                let parsed = parse_type("go", ty_tok);
                if !parsed.is_primitive_scalar() && !parsed.is_pointer() && !parsed.is_array() {
                    continue;
                }
                for name_part in &toks[..toks.len() - 1] {
                    for fname in name_part
                        .split(',')
                        .map(str::trim)
                        .filter(|s| !s.is_empty())
                    {
                        if fname.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                            if !order_entry.contains(&fname.to_string()) {
                                order_entry.push(fname.to_string());
                            }
                            entry
                                .entry(fname.to_string())
                                .or_insert_with(|| parsed.clone());
                        }
                    }
                }
            }
        }
    }

    pub fn record_c_typedef_structs(&mut self, language: &str, top_stmts: &[HirStmt]) {
        if !matches!(language, "c" | "cpp") {
            return;
        }
        let mut i = 0;
        while i + 1 < top_stmts.len() {
            if let (
                HirStmt::Expr {
                    expr: HirExpr::Ident { name: body_txt, .. },
                    ..
                },
                HirStmt::Expr {
                    expr:
                        HirExpr::Ident {
                            name: typedef_name, ..
                        },
                    ..
                },
            ) = (&top_stmts[i], &top_stmts[i + 1])
                && body_txt
                    .split_whitespace()
                    .next()
                    .is_some_and(|kw| is_c_struct_kw(kw) || is_c_union_kw(kw))
                && let Some(lb) = body_txt.find('{')
                && let Some(rb) = body_txt.rfind('}')
            {
                if body_txt
                    .split_whitespace()
                    .next()
                    .is_some_and(is_c_union_kw)
                {
                    self.union_types.insert(typedef_name.clone());
                }
                let inner = &body_txt[lb + 1..rb];
                let entry = self.fields.entry(typedef_name.clone()).or_default();
                let order_entry = self.field_order.entry(typedef_name.clone()).or_default();
                let mut total_bytes = 0usize;
                let decls: Vec<&str> = inner
                    .split(';')
                    .map(str::trim)
                    .filter(|d| !d.is_empty())
                    .collect();
                let last_idx = decls.len().saturating_sub(1);
                for (idx, decl) in decls.iter().enumerate() {
                    if let Some((ty_str, fname)) = split_c_field_decl(decl) {
                        let mut parsed = parse_type(language, &ty_str);
                        if idx == last_idx && parsed.fixed_array_len().is_some_and(|l| l <= 1) {
                            parsed.array_dims.clear();
                        }
                        let f_sz = if let Some(len) = parsed.fixed_array_len() {
                            len * parsed.element_byte_size().unwrap_or(4)
                        } else {
                            parsed.element_byte_size().unwrap_or(8)
                        };
                        total_bytes += f_sz;
                        if !order_entry.contains(&fname) {
                            order_entry.push(fname.clone());
                        }
                        entry.insert(fname, parsed);
                    }
                }
                if total_bytes > 0 {
                    self.struct_sizes.insert(typedef_name.clone(), total_bytes);
                }
                i += 2;
                continue;
            }
            i += 1;
        }
    }

    pub fn field_type(&self, struct_name: &str, field: &str) -> Option<&HirType> {
        self.fields.get(struct_name)?.get(field)
    }

    pub fn unique_field_type(&self, field: &str) -> Option<&HirType> {
        let mut found: Option<&HirType> = None;
        for flds in self.fields.values() {
            if let Some(t) = flds.get(field) {
                if found.is_some() {
                    return None;
                }
                found = Some(t);
            }
        }
        found
    }

    /// Returns the declared `HirType` of `field` when at least one struct declares it
    /// and every struct declaring `field` agrees on `(kind, pointer_depth, array_dims)`.
    pub fn consistent_field_type(&self, field: &str) -> Option<&HirType> {
        let mut found: Option<&HirType> = None;
        for flds in self.fields.values() {
            if let Some(t) = flds.get(field) {
                match found {
                    None => found = Some(t),
                    Some(prev)
                        if prev.kind == t.kind
                            && prev.pointer_depth == t.pointer_depth
                            && prev.array_dims == t.array_dims => {}
                    Some(_) => return None,
                }
            }
        }
        found
    }

    pub fn record_c_union_types(&mut self, language: &str, source: &str) {
        if !matches!(language, "c" | "cpp") {
            return;
        }
        let bytes = source.as_bytes();
        let n = bytes.len();
        let mut i = 0usize;
        let mut brace_depth = 0usize;
        while i < n {
            if bytes[i] == b'{' {
                brace_depth += 1;
                i += 1;
                continue;
            }
            if bytes[i] == b'}' {
                brace_depth = brace_depth.saturating_sub(1);
                i += 1;
                continue;
            }
            if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
                let start = i;
                while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let tok = &source[start..i];
                let is_u = is_c_union_kw(tok);
                let is_s = is_c_struct_kw(tok);
                if is_u || is_s {
                    // Skip whitespace and optional struct/union tag name before `{`.
                    let mut j = i;
                    while j < n && bytes[j].is_ascii_whitespace() {
                        j += 1;
                    }
                    let tag_start = j;
                    while j < n && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                        j += 1;
                    }
                    let tag_name = &source[tag_start..j];
                    while j < n && bytes[j].is_ascii_whitespace() {
                        j += 1;
                    }
                    if j < n && bytes[j] == b'{' {
                        let body_start = j + 1;
                        let mut depth = 1usize;
                        j += 1;
                        while j < n && depth > 0 {
                            match bytes[j] {
                                b'{' => depth += 1,
                                b'}' => depth -= 1,
                                _ => {}
                            }
                            j += 1;
                        }
                        let body_end = j.saturating_sub(1);
                        // Capture trailing `typedef struct/union { ... } AliasName;` at top-level.
                        let mut k = j;
                        while k < n && bytes[k].is_ascii_whitespace() {
                            k += 1;
                        }
                        let alias_start = k;
                        while k < n && (bytes[k].is_ascii_alphanumeric() || bytes[k] == b'_') {
                            k += 1;
                        }
                        let alias = if brace_depth == 0 {
                            &source[alias_start..k]
                        } else {
                            ""
                        };
                        let mut targets: Vec<&str> = Vec::new();
                        if !tag_name.is_empty() {
                            targets.push(tag_name);
                        }
                        if !alias.is_empty() && alias != tag_name {
                            targets.push(alias);
                        }
                        if is_u {
                            for t in &targets {
                                self.union_types.insert((*t).to_string());
                            }
                        }
                        if depth == 0 && body_end >= body_start && !targets.is_empty() {
                            let inner = &source[body_start..body_end];
                            for t in &targets {
                                let order_entry =
                                    self.field_order.entry((*t).to_string()).or_default();
                                let mut entry = if language == "c" && tag_name.is_empty() {
                                    Some(self.fields.entry((*t).to_string()).or_default())
                                } else {
                                    None
                                };
                                for decl in
                                    inner.split(';').map(str::trim).filter(|d| !d.is_empty())
                                {
                                    if decl.contains('(') || decl.contains('{') {
                                        continue;
                                    }
                                    let clean_decl = decl.split('=').next().unwrap_or(decl).trim();
                                    if let Some((ty_s, fname)) = split_c_field_decl(clean_decl) {
                                        if !order_entry.contains(&fname) {
                                            order_entry.push(fname.clone());
                                        }
                                        if let Some(ref mut flds) = entry {
                                            flds.entry(fname)
                                                .or_insert_with(|| parse_type(language, &ty_s));
                                        }
                                    }
                                }
                            }
                        }
                        i = k;
                        continue;
                    }
                }
            } else {
                i += 1;
            }
        }
    }

    pub fn merge_from(&mut self, other: &Self) {
        for (cls, flds) in &other.fields {
            self.fields
                .entry(cls.clone())
                .or_default()
                .extend(flds.iter().map(|(k, v)| (k.clone(), v.clone())));
        }
        for (cls, order) in &other.field_order {
            let dst = self.field_order.entry(cls.clone()).or_default();
            for fname in order {
                if !dst.contains(fname) {
                    dst.push(fname.clone());
                }
            }
        }
        for (cls, &sz) in &other.struct_sizes {
            self.struct_sizes.insert(cls.clone(), sz);
        }
        for (cls, bases) in &other.class_bases {
            self.class_bases.insert(cls.clone(), bases.clone());
        }
        self.union_types.extend(other.union_types.iter().cloned());
    }
}

/// Resolved workspace C/C++ function signature `(return_type, param_types, is_variadic)`.
pub type CFuncSig<'a> = (Option<&'a str>, &'a [Option<String>], bool);

#[derive(Clone, Debug, Default)]
pub struct SummaryTable {
    pub by_file: BTreeMap<(usize, Option<String>, String), FnSummary>,
    pub by_qualified: BTreeMap<(Option<String>, String), FnSummary>,
    pub ambiguous_qualified: BTreeSet<(Option<String>, String)>,
    pub by_name: BTreeMap<String, FnSummary>,
    pub ambiguous_names: BTreeSet<String>,
    pub structs: StructSchema,
}

impl SummaryTable {
    pub fn insert(&mut self, summary: FnSummary) {
        self.by_file.insert(
            (
                summary.file_id,
                summary.class_name.clone(),
                summary.name.clone(),
            ),
            summary.clone(),
        );
        let qkey = (summary.class_name.clone(), summary.name.clone());
        if let Some(prev) = self.by_qualified.get(&qkey)
            && prev.file_id != summary.file_id
        {
            self.ambiguous_qualified.insert(qkey.clone());
        }
        self.by_qualified.insert(qkey, summary.clone());
        if let Some(prev) = self.by_name.get(&summary.name)
            && (prev.class_name.as_deref() != summary.class_name.as_deref()
                || prev.file_id != summary.file_id)
        {
            self.ambiguous_names.insert(summary.name.clone());
        }
        self.by_name.insert(summary.name.clone(), summary);
    }

    /// Resolves a C/C++ function's declared signature `(ret_ty, param_tys, is_variadic)` when all
    /// workspace definitions of `fn_name` agree (handles sibling `_bad.c`/`_good.c` helper definitions cleanly).
    pub fn lookup_c_sig(&self, fn_name: &str) -> Option<CFuncSig<'_>> {
        let mut found: Option<CFuncSig<'_>> = None;
        for ((_, cls, name), s) in &self.by_file {
            if cls.is_none() && name == fn_name {
                let sig = (
                    s.fn_ret_ty.as_deref(),
                    s.fn_param_tys.as_slice(),
                    s.fn_is_variadic,
                );
                if let Some(prev) = found {
                    if prev.0 != sig.0 || prev.1.len() != sig.1.len() || prev.2 != sig.2 {
                        return None;
                    }
                } else {
                    found = Some(sig);
                }
            }
        }
        found
    }

    /// File-preferring lookup: resolves same-file helpers (`badSource`/`goodG2BSource`/`badSink`)
    /// unambiguously even inside 4,000-file benchmark chunks before falling back to workspace lookup!
    pub fn lookup_in_file(
        &self,
        file_id: usize,
        class_hint: Option<&str>,
        fn_name: &str,
    ) -> Option<&FnSummary> {
        if let Some(cls) = class_hint {
            if let Some(s) =
                self.by_file
                    .get(&(file_id, Some(cls.to_string()), fn_name.to_string()))
            {
                return Some(s);
            }
            if let Some(short) = cls.rsplit('.').next()
                && let Some(s) =
                    self.by_file
                        .get(&(file_id, Some(short.to_string()), fn_name.to_string()))
            {
                return Some(s);
            }
        }
        if let Some(s) = self.by_file.get(&(file_id, None, fn_name.to_string())) {
            return Some(s);
        }
        self.lookup(class_hint, fn_name)
    }

    /// Looks up a function/method summary with CHA/RTA base-class traversal.
    pub fn lookup(&self, class_hint: Option<&str>, fn_name: &str) -> Option<&FnSummary> {
        if let Some(cls) = class_hint {
            let k1 = (Some(cls.to_string()), fn_name.to_string());
            if !self.ambiguous_qualified.contains(&k1)
                && let Some(s) = self.by_qualified.get(&k1)
            {
                return Some(s);
            }
            if let Some(short) = cls.rsplit('.').next() {
                let k2 = (Some(short.to_string()), fn_name.to_string());
                if !self.ambiguous_qualified.contains(&k2)
                    && let Some(s) = self.by_qualified.get(&k2)
                {
                    return Some(s);
                }
                // CHA/RTA base-class dispatch (up to 3 hops).
                let mut queue: Vec<&str> = vec![short];
                let mut visited: BTreeSet<&str> = BTreeSet::new();
                for _ in 0..3 {
                    let mut next_q = Vec::new();
                    for cur in queue {
                        if !visited.insert(cur) {
                            continue;
                        }
                        if let Some(bases) = self.structs.class_bases.get(cur) {
                            for b in bases {
                                let b_short = b.rsplit('.').next().unwrap_or(b);
                                let kb = (Some(b_short.to_string()), fn_name.to_string());
                                if !self.ambiguous_qualified.contains(&kb)
                                    && let Some(s) = self.by_qualified.get(&kb)
                                {
                                    return Some(s);
                                }
                                next_q.push(b_short);
                            }
                        }
                    }
                    if next_q.is_empty() {
                        break;
                    }
                    queue = next_q;
                }
            }
        }
        if !self.ambiguous_names.contains(fn_name) {
            return self.by_name.get(fn_name);
        }
        let k_none = (None, fn_name.to_string());
        if !self.ambiguous_qualified.contains(&k_none) {
            self.by_qualified.get(&k_none)
        } else {
            None
        }
    }
}

/// Whole-workspace compositional analysis artifacts produced by Phase 1 + Phase 2.
#[derive(Clone, Debug, Default)]
pub struct WorkspaceSummary {
    pub summaries: SummaryTable,
    pub global_consts: BTreeMap<String, AbstractVal>,
    pub fmt_witnesses: BTreeMap<String, usize>,
    pub lock_graph: LockGraph,
    pub resource_graph: ResourceGraph,
    pub fn_returns_pointer: BTreeSet<String>,
    pub fn_returns_unsigned: BTreeSet<String>,
    pub abba_findings: Vec<(usize, RawFinding)>,
    pub file_macros: Vec<MacroTable>,
    pub file_external_imports: Vec<BTreeSet<String>>,
    pub file_import_maps: Vec<FileImportMap>,
}

/// Runs parallel Phase 1 + Whole-Workspace Phase 2 compositional bi-abduction over `graph`.
pub fn build_workspace_summary(graph: &CodeGraph, workers: usize) -> WorkspaceSummary {
    build_workspace_summary_with_contracts(graph, workers, None)
}

/// Runs parallel Phase 1 + Whole-Workspace Phase 2 compositional bi-abduction over `graph`,
/// optionally consulting an offline-compiled `MAPC1` contract archive during summary extraction.
pub fn build_workspace_summary_with_contracts(
    graph: &CodeGraph,
    workers: usize,
    contracts: Option<&ContractArchive>,
) -> WorkspaceSummary {
    let n_files = graph.files.len();
    if n_files == 0 {
        return WorkspaceSummary::default();
    }

    let worker_count = effective_workers(workers, n_files);
    let in_repo_index = InRepoModIndex::from_graph(graph);

    // Phase 1a (parallel): per-file MacroTable, StructSchema, CWE-134 format witnesses, written globals.
    struct FileMeta {
        macros: MacroTable,
        structs: StructSchema,
        fmt_witnesses: BTreeMap<String, usize>,
        written_globals: BTreeSet<String>,
        const_candidates: BTreeMap<String, AbstractVal>,
        external_imports: BTreeSet<String>,
        import_map: FileImportMap,
    }

    let metas: Vec<FileMeta> = run_parallel(n_files, worker_count, |idx| {
        let gf = &graph.files[idx];
        let macros = MacroTable::from_source(gf.language, &gf.source, &graph.headers);
        let mut external_imports = BTreeSet::new();
        let fid = FileId(gf.file_id as u32);
        if let Some(ir_file) = graph.workspace.file(fid) {
            for imp in &ir_file.imports {
                if graph.workspace.import_target(fid, imp.id) == ImportTarget::External {
                    if imp.names.is_empty() {
                        if let Some(root) = imp
                            .module
                            .split(['.', '/', ':'])
                            .find(|seg| !seg.is_empty())
                        {
                            external_imports.insert(root.to_string());
                        }
                        if let Some(leaf) = imp
                            .module
                            .rsplit(['.', '/', ':'])
                            .find(|seg| !seg.is_empty())
                        {
                            external_imports.insert(leaf.to_string());
                        }
                    } else {
                        for n in &imp.names {
                            if !n.is_wildcard {
                                let local = n.alias.as_deref().unwrap_or(&n.name);
                                if !local.is_empty() {
                                    external_imports.insert(local.to_string());
                                }
                            }
                        }
                    }
                }
            }
        }
        let import_map = FileImportMap::from_graph_with_index(graph, gf.file_id, &in_repo_index);
        let mut structs = StructSchema::default();
        structs.record_classes(gf.language, &gf.hir.classes);
        if gf.language == "cpp" {
            structs.record_cpp_class_fields_from_src(&gf.hir.classes, &gf.source);
        } else if gf.language == "go" {
            structs.record_go_struct_fields_from_src(&gf.hir.classes, &gf.source);
        }
        structs.record_c_typedef_structs(gf.language, &gf.hir.top_stmts);
        structs.record_c_union_types(gf.language, &gf.source);
        let fmt_witnesses = if matches!(gf.language, "c" | "cpp" | "java" | "csharp") {
            collect_format_polymorphism_witnesses(&gf.hir)
        } else {
            BTreeMap::new()
        };

        let mut written_globals = BTreeSet::new();
        for f in &gf.hir.functions {
            collect_written_and_addr_vars(&f.body, &mut written_globals);
        }
        for cls in &gf.hir.classes {
            for m in &cls.methods {
                collect_written_and_addr_vars(&m.body, &mut written_globals);
            }
        }

        let mut const_candidates = BTreeMap::new();
        for (k, lit) in &gf.hir.consts {
            const_candidates.insert(k.clone(), eval_literal(lit));
        }
        for st in &gf.hir.top_stmts {
            if let HirStmt::VarDecl {
                target: HirTarget::Ident(name),
                is_const,
                ty,
                init: Some(init_expr),
                ..
            } = st
            {
                let is_volatile = ty
                    .as_deref()
                    .is_some_and(|t| t.split_whitespace().any(is_c_volatile_kw));
                let has_const = *is_const
                    || ty
                        .as_deref()
                        .is_some_and(|t| parse_type(gf.language, t).is_const);
                if has_const
                    && !is_volatile
                    && let Some(val) = eval_simple_const_expr(init_expr, &macros)
                {
                    const_candidates.insert(name.clone(), val);
                }
            }
        }

        FileMeta {
            macros,
            structs,
            fmt_witnesses,
            written_globals,
            const_candidates,
            external_imports,
            import_map,
        }
    });

    let mut ws = WorkspaceSummary::default();
    let mut all_written_globals: BTreeSet<String> = BTreeSet::new();
    let mut candidate_consts: BTreeMap<String, Option<AbstractVal>> = BTreeMap::new();

    ws.file_macros.reserve(n_files);
    ws.file_external_imports.reserve(n_files);
    ws.file_import_maps.reserve(n_files);
    for meta in metas {
        ws.file_macros.push(meta.macros);
        ws.file_external_imports.push(meta.external_imports);
        ws.file_import_maps.push(meta.import_map);
        ws.summaries.structs.merge_from(&meta.structs);
        for (k, fidx) in meta.fmt_witnesses {
            ws.fmt_witnesses.entry(k).or_insert(fidx);
        }
        all_written_globals.extend(meta.written_globals);
        for (k, val) in meta.const_candidates {
            candidate_consts
                .entry(k)
                .and_modify(|slot| {
                    if slot.as_ref() != Some(&val) {
                        *slot = None;
                    }
                })
                .or_insert(Some(val));
        }
    }

    // Keep only globally unambiguous, never-mutated non-null scalar `const` globals (e.g. `GLOBAL_CONST_TRUE = 1`).
    // Never propagate `Typestate::Null` across files (prevents `const x = null` in file A polluting file B!).
    for (k, val_opt) in candidate_consts {
        if !all_written_globals.contains(&k)
            && let Some(val) = val_opt
            && val.typestate != crate::domain::Typestate::Null
            && val.num.as_exact().is_some()
        {
            ws.global_consts.insert(k, val);
        }
    }

    // Phase 2a: Whole-workspace 4-axiom EAP-RP lock pairs, resource families, & type-domain returns.
    let (lock_graph, abba_findings) = build_workspace_lock_graph(graph);
    ws.lock_graph = lock_graph;
    ws.abba_findings = abba_findings;
    ws.resource_graph = build_workspace_resource_graph(graph);
    let (fn_returns_pointer, fn_returns_unsigned) = infer_workspace_c_return_domains(graph);
    ws.fn_returns_pointer = fn_returns_pointer;
    ws.fn_returns_unsigned = fn_returns_unsigned;

    // Phase 2b: Bottom-up whole-workspace summary propagation (2 parallel rounds across all files).
    for _pass in 0..2 {
        let snapshot = ws.summaries.clone();
        let per_file_sums: Vec<Vec<FnSummary>> = run_parallel(n_files, worker_count, |idx| {
            let sctx = SummarizeFileCtx {
                gf: &graph.files[idx],
                macros: &ws.file_macros[idx],
                headers: &graph.headers,
                existing: &snapshot,
                global_consts: &ws.global_consts,
                external_imports: &ws.file_external_imports[idx],
                import_map: ws.file_import_maps.get(idx),
                contracts,
            };
            summarize_file_fns(&sctx)
        });
        for sums in per_file_sums {
            for s in sums {
                ws.summaries.insert(s);
            }
        }
    }

    ws
}

struct SummarizeFileCtx<'a> {
    gf: &'a GraphFile,
    macros: &'a MacroTable,
    headers: &'a HeaderTable,
    existing: &'a SummaryTable,
    global_consts: &'a BTreeMap<String, AbstractVal>,
    external_imports: &'a BTreeSet<String>,
    import_map: Option<&'a FileImportMap>,
    contracts: Option<&'a ContractArchive>,
}

fn summarize_file_fns(sctx: &SummarizeFileCtx<'_>) -> Vec<FnSummary> {
    let gf = sctx.gf;
    let mut ctor_fields_by_class: BTreeMap<String, BTreeMap<String, AbstractVal>> = BTreeMap::new();
    for cls in &gf.hir.classes {
        if let Some(ctor) = cls
            .methods
            .iter()
            .find(|m| is_class_ctor_name(&cls.name, &m.name))
        {
            let fields = extract_ctor_receiver_fields(sctx, ctor);
            if !fields.is_empty() {
                ctor_fields_by_class.insert(cls.name.clone(), fields);
            }
        }
    }
    let mut all_fns: Vec<(Option<String>, &HirFn)> = Vec::new();
    for f in &gf.hir.functions {
        all_fns.push((f.class_name.clone(), f));
        collect_local_fns(&f.body, &mut all_fns);
    }
    for cls in &gf.hir.classes {
        for m in &cls.methods {
            all_fns.push((Some(cls.name.clone()), m));
            collect_local_fns(&m.body, &mut all_fns);
        }
    }
    let mut out = Vec::with_capacity(all_fns.len());
    for (cls_name, f) in all_fns {
        if matches!(gf.language, "c" | "cpp") && f.body.is_empty() {
            continue;
        }
        let ctor_fields = cls_name
            .as_deref()
            .filter(|cn| !is_class_ctor_name(cn, &f.name))
            .and_then(|cn| ctor_fields_by_class.get(cn));
        out.push(summarize_fn(sctx, cls_name, f, ctor_fields));
    }
    out
}

fn extract_ctor_receiver_fields(
    sctx: &SummarizeFileCtx<'_>,
    ctor: &HirFn,
) -> BTreeMap<String, AbstractVal> {
    let gf = sctx.gf;
    let language = gf.language;
    let mut env = Env::new_reachable();
    for (k, v) in sctx.global_consts {
        env.vars.insert(k.clone(), v.clone());
    }
    for p in &ctor.params {
        let ty = p.parsed_type(language);
        env.vars
            .insert(p.name.clone(), AbstractVal::entry_param(ty));
    }
    let mut dummy_findings = Vec::new();
    let empty_witnesses = BTreeMap::new();
    let mut file_fns: BTreeMap<String, &HirFn> = BTreeMap::new();
    for hf in &gf.hir.functions {
        file_fns.insert(hf.name.clone(), hf);
    }
    let mut ctx = AnalyzeContext {
        language,
        graph_file: gf,
        macros: sctx.macros,
        headers: sctx.headers,
        summaries: sctx.existing,
        findings: &mut dummy_findings,
        return_vals: None,
        emit_findings: false,
        strict_oom: false,
        in_top_level: false,
        in_repr_or_str: false,
        fn_name: &ctor.name,
        fmt_witnesses: &empty_witnesses,
        file_fns: &file_fns,
        external_imports: sctx.external_imports,
        import_map: sctx.import_map,
        contracts: sctx.contracts,
        expr_depth: 0,
    };
    exec_stmts(&ctor.body, &mut env, &mut ctx);
    let mut out = BTreeMap::new();
    for (k, mut v) in env.vars {
        if let Some((root, _)) = k.split_once('.')
            && is_receiver_ident(root.trim_start_matches('$'))
        {
            // NEVER propagate `Typestate::Null` or `Typestate::Uninit` from `__init__`/`__construct`
            // into sibling methods (classes routinely initialize `self.x = None` and populate in `setup()`).
            if matches!(
                v.typestate,
                crate::domain::Typestate::Null | crate::domain::Typestate::Uninit
            ) {
                v.typestate = crate::domain::Typestate::Unknown;
            }
            out.insert(k, v);
        }
    }
    out
}

fn collect_local_fns<'a>(stmts: &'a [HirStmt], out: &mut Vec<(Option<String>, &'a HirFn)>) {
    for st in stmts {
        match st {
            HirStmt::LocalFn(f) => {
                out.push((f.class_name.clone(), f));
                collect_local_fns(&f.body, out);
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_local_fns(then_body, out);
                collect_local_fns(else_body, out);
            }
            HirStmt::Loop { body, .. }
            | HirStmt::Block { stmts: body, .. }
            | HirStmt::ScopedResource { body, .. }
            | HirStmt::Defer { body, .. } => collect_local_fns(body, out),
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                collect_local_fns(body, out);
                for c in catches {
                    collect_local_fns(&c.body, out);
                }
                collect_local_fns(finally, out);
            }
            _ => {}
        }
    }
}

fn summarize_fn(
    sctx: &SummarizeFileCtx<'_>,
    class_name: Option<String>,
    f: &HirFn,
    ctor_fields: Option<&BTreeMap<String, AbstractVal>>,
) -> FnSummary {
    let gf = sctx.gf;
    let language = gf.language;
    let source = gf.source.as_str();
    let recovered_name = if language == "cpp" && f.name.is_empty() && class_name.is_some() {
        recover_cpp_method_name(source, f.span)
    } else {
        None
    };
    let fn_is_variadic = matches!(language, "c" | "cpp")
        && source
            .get(f.span.start as usize..f.span.end as usize)
            .is_some_and(|s| s.split('{').next().unwrap_or(s).contains("..."));
    let fn_ret_ty = if matches!(language, "c" | "cpp") {
        extract_c_fn_ret_ty(source, f).or_else(|| f.return_ty.clone())
    } else {
        None
    };
    let mut sum = FnSummary {
        file_id: gf.file_id,
        name: recovered_name.unwrap_or_else(|| f.name.clone()),
        class_name,
        fn_ret_ty,
        fn_param_tys: if matches!(language, "c" | "cpp") {
            f.params
                .iter()
                .filter(|p| {
                    !(p.ty.is_none() && {
                        let pt = parse_type(language, &p.name);
                        !pt.is_pointer() && matches!(pt.kind, ironoak_hir::HirTypeKind::Void)
                    })
                })
                .map(|p| p.ty.clone())
                .collect()
        } else {
            Vec::new()
        },
        fn_is_variadic,
        ..FnSummary::default()
    };

    let param_names: Vec<String> = f.params.iter().map(|p| p.name.clone()).collect();

    // 1. Guaranteed parameter frees (`free(p_i)` / `delete p_i`) & C++ reference parameters (`T &p_i`).
    for (idx, pname) in param_names.iter().enumerate() {
        if stmt_list_unconditionally_frees(&f.body, pname) {
            sum.frees_params.push(idx);
        } else if matches!(language, "c" | "cpp") && stmts_param_is_inert(&f.body, pname) {
            sum.inert_ptr_params.push(idx);
        }
        let p = &f.params[idx];
        let is_ref_p = matches!(
            p.mode,
            ironoak_hir::HirParamMode::ByMutRef | ironoak_hir::HirParamMode::ByRef
        ) || p.parsed_type(language).is_some_and(|t| t.is_reference)
            || p.ty.as_deref().is_some_and(|s| s.contains('&'));
        if is_ref_p {
            sum.mutates_ref_params.push(idx);
        }
    }

    // 2. Pointer-swap summary (`temp = *a; *a = *b; *b = temp;`).
    if f.params.len() >= 2
        && let Some((i, j)) = detect_deref_swap(&f.body, &param_names, source)
    {
        sum.swaps_deref_params.push((i, j));
    }

    // 3. Unconditional termination (`exit`/`abort`/`_exit` or Go `panic`).
    sum.always_terminates = stmt_list_always_exits(&f.body, language);

    // 4. Pure character-filter loop accumulator -> 64-bit `(M, G)` AlphabetEndomorphism.
    if !f.params.is_empty()
        && let Some(cs) = detect_char_filter_loop(&f.body, &param_names[0])
    {
        sum.output_endo = Some(AlphabetEndomorphism::filter_upper(cs));
    }

    // 5. Go `(T, error)` nil-with-err return path & return-signature analysis (Round 7).
    if language == "go" {
        sum.go_can_return_nil_with_err = detect_go_nil_with_err_return(&f.body, source);
        if let Some((first_ptr, second_err)) = parse_go_tuple_return_ty(f.return_ty.as_deref()) {
            sum.go_first_return_is_ptr = Some(first_ptr);
            sum.go_second_return_is_error = Some(second_err);
        }
    }

    // 6. Bi-abduction caller preconditions `P_req` (`requires_nonnull`, `requires_nonzero`).
    sum.preconds = infer_param_preconds(&f.body, &param_names);

    // 7. Direct wrapper calls applied to parameter 0 (for Delta-WPDS helper-extraction awareness).
    if let Some(p0) = param_names.first() {
        collect_param_wrappers(&f.body, p0, &mut sum.param_wrappers);
    }

    // 8. Conditional parameter-guarded return (`if (p != NULL) return e1; else return e2;`).
    if let Some(cond_ret) = detect_param_null_cond_return(sctx, &f.body, &param_names) {
        sum.cond_return = Some(cond_ret);
    }

    // 9. One pure non-executing abstract pass over `f.body` with tagged symbolic parameters.
    let mut env = Env::new_reachable();
    for (k, v) in sctx.global_consts {
        env.vars.insert(k.clone(), v.clone());
    }
    if let Some(fields) = ctor_fields {
        for (k, v) in fields {
            env.vars.insert(k.clone(), v.clone());
        }
    }
    for (idx, p) in f.params.iter().enumerate() {
        let ty = p.parsed_type(language);
        let mut av = AbstractVal::entry_param(ty);
        av.param_tag = Some(idx);
        av.str_val = StringTemplate::Unknown {
            alphabet: DualAlphabet::TOP,
            provenance: Provenance::EntryParam,
            excluded: BTreeSet::new(),
            passed_opaque_call: false,
            param_idx: Some(idx),
        };
        env.vars.insert(p.name.clone(), av);
    }
    let mut dummy_findings = Vec::new();
    let mut return_vals: Vec<AbstractVal> = Vec::new();
    let empty_witnesses = BTreeMap::new();
    let mut file_fns: BTreeMap<String, &HirFn> = BTreeMap::new();
    for hf in &gf.hir.functions {
        file_fns.insert(hf.name.clone(), hf);
    }
    let mut ctx = AnalyzeContext {
        language,
        graph_file: gf,
        macros: sctx.macros,
        headers: sctx.headers,
        summaries: sctx.existing,
        findings: &mut dummy_findings,
        return_vals: Some(&mut return_vals),
        emit_findings: false,
        strict_oom: false,
        in_top_level: false,
        in_repr_or_str: false,
        fn_name: &f.name,
        fmt_witnesses: &empty_witnesses,
        file_fns: &file_fns,
        external_imports: sctx.external_imports,
        import_map: sctx.import_map,
        contracts: sctx.contracts,
        expr_depth: 0,
    };
    exec_stmts(&f.body, &mut env, &mut ctx);

    // Record OOP receiver-field summaries (`$this->data = $input`, `return $this->data`,
    // and `$this->data = opaque($this->data)` for PHP/Java/C#/Python OOP getter/sanitizer tracking).
    for (k, v) in &env.vars {
        if let Some((recv, field)) = k.split_once('.')
            && is_receiver_ident(recv.trim_start_matches('$'))
        {
            if let Some(ptag) = v.param_tag {
                sum.ctor_param_to_field.insert(ptag, field.to_string());
            } else if f.is_constructor
                && !v.str_val.passed_opaque_call()
                && (v.str_val.provenance().is_external()
                    || v.map_entries
                        .values()
                        .any(|mv| mv.str_val.provenance().is_external()))
            {
                sum.ctor_field_vals.insert(field.to_string(), v.clone());
            }
            if v.str_val.passed_opaque_call() {
                sum.opaque_mutates_fields.insert(field.to_string());
            }
        }
    }
    collect_opaque_receiver_field_mutations(&f.body, &mut sum.opaque_mutates_fields);
    if let Some((ret_field, ret_key)) = detect_simple_receiver_field_return(&f.body) {
        sum.returns_field = Some(ret_field);
        sum.returns_field_key = ret_key;
    } else if language == "cpp"
        && let Some(ref cn) = sum.class_name
        && let Some(order) = sctx.existing.structs.field_order.get(cn)
        && let Some(ret_field) = detect_cpp_implicit_this_field_return(&f.body, order)
    {
        sum.returns_field = Some(ret_field);
    }

    // Record C++ reference-parameter out-values (`_43` flow variant: `goodG2BSource(int &data)` / `badSource(int &data)`).
    for &pidx in &sum.mutates_ref_params {
        if let Some(pname) = param_names.get(pidx)
            && let Some(val) = env.vars.get(pname)
        {
            let mut out_v = val.clone();
            out_v.param_tag = None;
            out_v.heap_escaped = true;
            sum.ref_out_vals.insert(pidx, out_v);
        }
    }

    if !return_vals.is_empty() {
        let mut joined = return_vals[0].clone();
        for rv in &return_vals[1..] {
            joined = joined.join(rv);
        }
        // Never certify a function's return value as guaranteed `Typestate::Null` if
        // (a) the function end is still reachable (implicit tail return / fallthrough), OR
        // (b) the function contains branching (`If`/`Switch`/`Loop`/`Try`) where non-Null paths
        //     could exit without hitting a lowered `HirStmt::Return`.
        if joined.typestate == crate::domain::Typestate::Null
            && (env.reachable || stmts_have_branch(&f.body))
        {
            joined.typestate = crate::domain::Typestate::Unknown;
        }
        // Go `(T, error)` caller-side tracking is bound strictly at the caller's tuple bind,
        // never leaked from an internal variable returned by the callee.
        joined.go_err_maybe_nil_ptr = false;
        // When computing string return summaries, ignore `Typestate::Null` early-exit paths
        // (e.g., `if x is None: return None; return escape(x)`) so Null returns don't strip `PostExt`!
        let non_null_strs: Vec<&StringTemplate> = return_vals
            .iter()
            .filter(|rv| rv.typestate != crate::domain::Typestate::Null)
            .map(|rv| &rv.str_val)
            .collect();
        if !non_null_strs.is_empty() && non_null_strs.len() < return_vals.len() {
            let mut str_acc = non_null_strs[0].clone();
            for s in &non_null_strs[1..] {
                str_acc = str_acc.join(s);
            }
            joined.str_val = str_acc;
        }
        // Respect declared non-nullable return type annotation in typed-nullable languages
        // (e.g. Python `def f(...) -> SecurityBase:`, TypeScript `(): User`).
        if matches!(
            language,
            "python" | "typescript" | "kotlin" | "swift" | "csharp"
        ) && let Some(ret_ty) = f.parsed_return_type(language)
            && !ret_ty.is_nullable
        {
            joined.hir_type = Some(ret_ty);
            joined.checked_nonnull = true;
        }
        if f.params.is_empty()
            && !env.reachable
            && let Some(n) = joined.num.as_exact()
        {
            sum.return_const_bool = Some(n != 0);
        }
        if let Some(idx) = joined.param_tag
            && idx < f.params.len()
            && !joined.parse_witness
            && !joined.is_heap_alloc
            && joined.num.as_exact().is_none()
            && !joined.str_val.passed_opaque_call()
            && return_vals.iter().all(|rv| rv.param_tag == Some(idx))
        {
            sum.returns_param_idx = Some(idx);
        }
        joined.param_tag = None;
        if let Some(endo) = sum.output_endo {
            joined.str_val = joined.str_val.apply_endomorphism(endo);
        }
        sum.return_val = Some(joined);
    } else if matches!(
        language,
        "python" | "typescript" | "kotlin" | "swift" | "csharp"
    ) && let Some(ret_ty) = f.parsed_return_type(language)
        && !ret_ty.is_nullable
    {
        let mut rv = AbstractVal::unknown();
        rv.hir_type = Some(ret_ty);
        rv.checked_nonnull = true;
        sum.return_val = Some(rv);
    }

    sum
}

fn stmts_have_branch(stmts: &[HirStmt]) -> bool {
    stmts.iter().any(|st| match st {
        HirStmt::If { .. }
        | HirStmt::Switch { .. }
        | HirStmt::Loop { .. }
        | HirStmt::Try { .. } => true,
        HirStmt::Block { stmts: inner, .. }
        | HirStmt::ScopedResource { body: inner, .. }
        | HirStmt::Defer { body: inner, .. } => stmts_have_branch(inner),
        _ => false,
    })
}

fn eval_simple_const_expr(expr: &HirExpr, macros: &MacroTable) -> Option<AbstractVal> {
    match expr {
        HirExpr::Lit { value, .. } => Some(eval_literal(value)),
        HirExpr::Unary {
            op: ironoak_hir::UnaryOp::Neg,
            operand,
            ..
        } => {
            let v = eval_simple_const_expr(operand, macros)?;
            v.num.as_exact().map(|n| AbstractVal::exact_int(-n))
        }
        HirExpr::Ident { name, .. } => {
            if let Some(crate::preproc::MacroVal::Int {
                val,
                is_unsigned,
                is_64bit,
            }) = macros.lookup(name)
            {
                let mut a = AbstractVal::exact_int(val);
                a.is_unsigned = is_unsigned;
                a.is_64bit = is_64bit;
                return Some(a);
            }
            None
        }
        _ => None,
    }
}

fn stmts_param_is_inert(stmts: &[HirStmt], pname: &str) -> bool {
    for st in stmts {
        let ok = match st {
            HirStmt::VarDecl { init, .. } => init
                .as_ref()
                .is_none_or(|e| expr_param_is_inert(e, pname, false)),
            HirStmt::Assign { target, value, .. } => {
                let lhs_ok = match target {
                    HirTarget::Ident(n) => n != pname,
                    HirTarget::Field { base, .. } => expr_param_is_inert(base, pname, false),
                    HirTarget::Index { base, index } => {
                        expr_param_is_inert(base, pname, false)
                            && expr_param_is_inert(index, pname, false)
                    }
                    _ => true,
                };
                lhs_ok && expr_param_is_inert(value, pname, true)
            }
            HirStmt::Expr { expr, .. } => expr_param_is_inert(expr, pname, false),
            HirStmt::Return { value, .. } => value
                .as_ref()
                .is_none_or(|e| expr_param_is_inert(e, pname, true)),
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                expr_param_is_inert(cond, pname, false)
                    && stmts_param_is_inert(then_body, pname)
                    && stmts_param_is_inert(else_body, pname)
            }
            HirStmt::Loop {
                init,
                cond,
                update,
                body,
                ..
            } => {
                init.as_deref()
                    .is_none_or(|s| stmts_param_is_inert(std::slice::from_ref(s), pname))
                    && cond
                        .as_ref()
                        .is_none_or(|e| expr_param_is_inert(e, pname, false))
                    && update
                        .as_deref()
                        .is_none_or(|s| stmts_param_is_inert(std::slice::from_ref(s), pname))
                    && stmts_param_is_inert(body, pname)
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                expr_param_is_inert(scrutinee, pname, false)
                    && arms.iter().all(|a| stmts_param_is_inert(&a.body, pname))
                    && stmts_param_is_inert(default, pname)
            }
            HirStmt::Block { stmts: b, .. }
            | HirStmt::ScopedResource { body: b, .. }
            | HirStmt::Defer { body: b, .. } => stmts_param_is_inert(b, pname),
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                stmts_param_is_inert(body, pname)
                    && catches.iter().all(|c| stmts_param_is_inert(&c.body, pname))
                    && stmts_param_is_inert(finally, pname)
            }
            HirStmt::Label { stmt: Some(s), .. } => {
                stmts_param_is_inert(std::slice::from_ref(s.as_ref()), pname)
            }
            _ => true,
        };
        if !ok {
            return false;
        }
    }
    true
}

fn expr_param_is_inert(expr: &HirExpr, pname: &str, escaping_ctx: bool) -> bool {
    match expr {
        HirExpr::Ident { name, .. } => !(escaping_ctx && name == pname),
        HirExpr::Delete { expr: inner, .. } => !expr_mentions_ident(inner, pname),
        HirExpr::AddressOf { expr: inner, .. } => !expr_mentions_ident(inner, pname),
        HirExpr::Call { callee, args, .. } => {
            expr_param_is_inert(callee, pname, false)
                && args
                    .iter()
                    .all(|a| expr_param_is_inert(&a.value, pname, true))
        }
        HirExpr::Cast { expr: inner, .. } => expr_param_is_inert(inner, pname, escaping_ctx),
        HirExpr::Deref { expr: inner, .. } => expr_param_is_inert(inner, pname, false),
        HirExpr::Field { base, .. } => expr_param_is_inert(base, pname, false),
        HirExpr::Index { base, index, .. } => {
            expr_param_is_inert(base, pname, false) && expr_param_is_inert(index, pname, false)
        }
        HirExpr::Binary { left, right, .. } => {
            expr_param_is_inert(left, pname, false) && expr_param_is_inert(right, pname, false)
        }
        HirExpr::Unary { operand, .. } => expr_param_is_inert(operand, pname, false),
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            expr_param_is_inert(cond, pname, false)
                && expr_param_is_inert(then_expr, pname, escaping_ctx)
                && expr_param_is_inert(else_expr, pname, escaping_ctx)
        }
        HirExpr::AssignExpr { value, .. } => expr_param_is_inert(value, pname, true),
        HirExpr::Comma { exprs, .. } => exprs
            .iter()
            .all(|e| expr_param_is_inert(e, pname, escaping_ctx)),
        _ => true,
    }
}

fn stmt_list_unconditionally_frees(stmts: &[HirStmt], pname: &str) -> bool {
    for st in stmts {
        match st {
            HirStmt::Expr { expr, .. } => {
                if expr_frees_var(expr, pname) {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. } => {
                if stmt_list_unconditionally_frees(inner, pname) {
                    return true;
                }
            }
            HirStmt::Return { .. } => return false,
            _ => {}
        }
    }
    false
}

fn expr_frees_var(expr: &HirExpr, pname: &str) -> bool {
    match expr {
        HirExpr::Call { callee, args, .. } => {
            if let HirExpr::Ident { name, .. } = callee.as_ref()
                && is_c_free(name)
                && args.len() == 1
                && let HirExpr::Ident { name: arg_n, .. } = &args[0].value
                && arg_n == pname
            {
                return true;
            }
            false
        }
        HirExpr::Delete { expr: inner, .. } => {
            matches!(inner.as_ref(), HirExpr::Ident { name, .. } if name == pname)
        }
        _ => false,
    }
}

fn stmt_list_always_exits(stmts: &[HirStmt], language: &str) -> bool {
    for st in stmts {
        if let HirStmt::Expr {
            expr: HirExpr::Call { callee, args, .. },
            ..
        } = st
        {
            match callee.as_ref() {
                HirExpr::Ident { name, .. }
                    if is_c_noreturn(name) || (language == "go" && is_go_panic_kw(name)) =>
                {
                    return true;
                }
                HirExpr::Field { base, field, .. }
                    if language == "go"
                        && matches!(base.as_ref(), HirExpr::Ident { .. })
                        && args.len() == 1
                        && is_c_noreturn(&field.to_ascii_lowercase()) =>
                {
                    return true;
                }
                _ => {}
            }
        }
    }
    false
}

/// Parses a Go 2-value return signature `(T1, T2)` into `(first_is_ptr, second_is_error)`.
fn parse_go_tuple_return_ty(return_ty: Option<&str>) -> Option<(bool, bool)> {
    let raw = return_ty?.trim();
    let inner = raw.strip_prefix('(')?.strip_suffix(')')?.trim();
    let (p0, p1) = inner.split_once(',')?;
    let t0 = p0.split_whitespace().last().unwrap_or("").trim();
    let t1 = p1.split_whitespace().last().unwrap_or("").trim();
    let first_is_ptr = t0.starts_with('*');
    let second_is_error = is_go_error_ty(t1);
    Some((first_is_ptr, second_is_error))
}

/// Detects whether a Go function has a reachable `return nil, <non-nil-err>` statement.
fn detect_go_nil_with_err_return(stmts: &[HirStmt], source: &str) -> bool {
    let is_nil_expr = |e: &HirExpr| -> bool {
        matches!(
            e,
            HirExpr::Lit {
                value: HirLiteral::Null,
                ..
            }
        ) || matches!(e, HirExpr::Ident { name, .. } if is_null_ident(name))
    };
    let pair_is_nil_err = |items: &[HirExpr]| -> bool {
        items.len() == 2 && is_nil_expr(&items[0]) && !is_nil_expr(&items[1])
    };
    for st in stmts {
        match st {
            HirStmt::Return {
                value: Some(HirExpr::List { elements, .. }),
                ..
            } if pair_is_nil_err(elements) => return true,
            HirStmt::Return {
                value: Some(HirExpr::Comma { exprs, .. }),
                ..
            } if pair_is_nil_err(exprs) => return true,
            HirStmt::Return {
                value: Some(v),
                span,
            } if is_nil_expr(v) => {
                if let Some(raw) = source.get(span.start as usize..span.end as usize)
                    && let Some((_, second)) = raw.split_once(',')
                {
                    let second = second.trim().trim_end_matches(';').trim();
                    if !second.is_empty() && !is_null_ident(second) {
                        return true;
                    }
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if detect_go_nil_with_err_return(then_body, source)
                    || detect_go_nil_with_err_return(else_body, source)
                {
                    return true;
                }
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
                if detect_go_nil_with_err_return(body, source) {
                    return true;
                }
            }
            HirStmt::Switch { arms, default, .. }
                if arms
                    .iter()
                    .any(|a| detect_go_nil_with_err_return(&a.body, source))
                    || detect_go_nil_with_err_return(default, source) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// Infers compositional bi-abduction parameter preconditions `P_req` on top-level statements
/// BEFORE any conditional guard on that parameter.
fn infer_param_preconds(stmts: &[HirStmt], params: &[String]) -> Vec<ParamPrecond> {
    let mut out = Vec::with_capacity(params.len());
    for (idx, pname) in params.iter().enumerate() {
        let mut req_nonnull = false;
        let mut req_nonzero = false;
        for st in stmts {
            // Stop at any conditional guard that mentions `pname`.
            if let HirStmt::If { cond, .. } = st
                && expr_mentions_ident(cond, pname)
            {
                break;
            }
            if stmt_unconditionally_derefs_param(st, pname) {
                req_nonnull = true;
            }
            if stmt_unconditionally_divides_by_param(st, pname) {
                req_nonzero = true;
            }
            if matches!(st, HirStmt::Return { .. } | HirStmt::Throw { .. }) {
                break;
            }
        }
        out.push(ParamPrecond {
            param_idx: idx,
            requires_nonnull: req_nonnull,
            requires_nonzero: req_nonzero,
        });
    }
    out
}

fn expr_mentions_ident(expr: &HirExpr, target: &str) -> bool {
    match expr {
        HirExpr::Ident { name, .. } => name == target,
        HirExpr::Field { base, .. }
        | HirExpr::Deref { expr: base, .. }
        | HirExpr::AddressOf { expr: base, .. }
        | HirExpr::Unary { operand: base, .. }
        | HirExpr::Cast { expr: base, .. } => expr_mentions_ident(base, target),
        HirExpr::Index { base, index, .. } => {
            expr_mentions_ident(base, target) || expr_mentions_ident(index, target)
        }
        HirExpr::Binary { left, right, .. } => {
            expr_mentions_ident(left, target) || expr_mentions_ident(right, target)
        }
        HirExpr::Call { callee, args, .. } => {
            expr_mentions_ident(callee, target)
                || args.iter().any(|a| expr_mentions_ident(&a.value, target))
        }
        _ => false,
    }
}

fn stmt_unconditionally_derefs_param(st: &HirStmt, pname: &str) -> bool {
    match st {
        HirStmt::Assign { target, value, .. } => {
            let lhs = match target {
                HirTarget::Field { base, .. } => {
                    matches!(base.as_ref(), HirExpr::Ident { name, .. } if name == pname)
                }
                HirTarget::Index { base, .. } => {
                    matches!(base.as_ref(), HirExpr::Ident { name, .. } if name == pname)
                }
                HirTarget::Ident(n) => n.strip_prefix('*').map(str::trim) == Some(pname),
                _ => false,
            };
            lhs || expr_unconditionally_derefs_param(value, pname)
        }
        HirStmt::VarDecl { init: Some(e), .. }
        | HirStmt::Expr { expr: e, .. }
        | HirStmt::Return { value: Some(e), .. } => expr_unconditionally_derefs_param(e, pname),
        _ => false,
    }
}

fn expr_unconditionally_derefs_param(expr: &HirExpr, pname: &str) -> bool {
    match expr {
        HirExpr::Deref { expr: inner, .. } => {
            matches!(inner.as_ref(), HirExpr::Ident { name, .. } if name == pname)
                || expr_unconditionally_derefs_param(inner, pname)
        }
        HirExpr::Field {
            base,
            optional: false,
            ..
        } => {
            matches!(base.as_ref(), HirExpr::Ident { name, .. } if name == pname)
                || expr_unconditionally_derefs_param(base, pname)
        }
        HirExpr::Index {
            base,
            index,
            optional: false,
            ..
        } => {
            matches!(base.as_ref(), HirExpr::Ident { name, .. } if name == pname)
                || expr_unconditionally_derefs_param(base, pname)
                || expr_unconditionally_derefs_param(index, pname)
        }
        HirExpr::Binary {
            op: BinOp::And | BinOp::Or,
            left,
            ..
        } => expr_unconditionally_derefs_param(left, pname),
        HirExpr::Binary { left, right, .. } => {
            expr_unconditionally_derefs_param(left, pname)
                || expr_unconditionally_derefs_param(right, pname)
        }
        HirExpr::Unary { operand, .. } | HirExpr::Cast { expr: operand, .. } => {
            expr_unconditionally_derefs_param(operand, pname)
        }
        HirExpr::Call { callee, args, .. } => {
            expr_unconditionally_derefs_param(callee, pname)
                || args
                    .iter()
                    .any(|a| expr_unconditionally_derefs_param(&a.value, pname))
        }
        _ => false,
    }
}

fn stmt_unconditionally_divides_by_param(st: &HirStmt, pname: &str) -> bool {
    match st {
        HirStmt::VarDecl { init: Some(e), .. }
        | HirStmt::Assign { value: e, .. }
        | HirStmt::Expr { expr: e, .. }
        | HirStmt::Return { value: Some(e), .. } => expr_unconditionally_divides_by_param(e, pname),
        _ => false,
    }
}

fn expr_unconditionally_divides_by_param(expr: &HirExpr, pname: &str) -> bool {
    match expr {
        HirExpr::Binary {
            op: BinOp::Div | BinOp::Mod,
            left,
            right,
            ..
        } => {
            matches!(right.as_ref(), HirExpr::Ident { name, .. } if name == pname)
                || expr_unconditionally_divides_by_param(left, pname)
                || expr_unconditionally_divides_by_param(right, pname)
        }
        HirExpr::Binary {
            op: BinOp::And | BinOp::Or,
            left,
            ..
        } => expr_unconditionally_divides_by_param(left, pname),
        HirExpr::Binary { left, right, .. } => {
            expr_unconditionally_divides_by_param(left, pname)
                || expr_unconditionally_divides_by_param(right, pname)
        }
        HirExpr::Unary { operand, .. } | HirExpr::Cast { expr: operand, .. } => {
            expr_unconditionally_divides_by_param(operand, pname)
        }
        HirExpr::Call { args, .. } => args
            .iter()
            .any(|a| expr_unconditionally_divides_by_param(&a.value, pname)),
        _ => false,
    }
}

fn collect_param_wrappers(stmts: &[HirStmt], param_name: &str, out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            HirStmt::VarDecl { init: Some(e), .. }
            | HirStmt::Assign { value: e, .. }
            | HirStmt::Expr { expr: e, .. }
            | HirStmt::Return { value: Some(e), .. } => {
                collect_expr_param_wrappers(e, param_name, out);
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_param_wrappers(then_body, param_name, out);
                collect_param_wrappers(else_body, param_name, out);
            }
            HirStmt::Block { stmts: b, .. } => collect_param_wrappers(b, param_name, out),
            _ => {}
        }
    }
}

fn collect_expr_param_wrappers(expr: &HirExpr, param_name: &str, out: &mut BTreeSet<String>) {
    match expr {
        HirExpr::Call { callee, args, .. } => {
            let cname = match callee.as_ref() {
                HirExpr::Ident { name, .. } => Some(name.as_str()),
                HirExpr::Field { field, .. } => Some(field.as_str()),
                _ => None,
            };
            if let Some(cn) = cname
                && args
                    .iter()
                    .any(|a| expr_mentions_ident(&a.value, param_name))
            {
                out.insert(cn.to_string());
            }
            for a in args {
                collect_expr_param_wrappers(&a.value, param_name, out);
            }
        }
        HirExpr::Binary { left, right, .. } => {
            collect_expr_param_wrappers(left, param_name, out);
            collect_expr_param_wrappers(right, param_name, out);
        }
        _ => {}
    }
}

fn detect_deref_swap(stmts: &[HirStmt], params: &[String], source: &str) -> Option<(usize, usize)> {
    let mut temp_from_param: BTreeMap<String, usize> = BTreeMap::new();
    let mut assigned_from_deref: Vec<(usize, usize)> = Vec::new();
    let mut assigned_from_temp: Vec<(usize, String)> = Vec::new();

    for st in stmts {
        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(tname),
                init: Some(HirExpr::Deref { expr, .. }),
                ..
            } => {
                if let HirExpr::Ident { name, .. } = expr.as_ref()
                    && let Some(idx) = params.iter().position(|p| p == name)
                {
                    temp_from_param.insert(tname.clone(), idx);
                }
            }
            HirStmt::Assign {
                target: HirTarget::Ident(tname),
                op: AssignOp::Assign,
                value: HirExpr::Deref { expr, .. },
                ..
            } => {
                if let HirExpr::Ident { name, .. } = expr.as_ref()
                    && let Some(idx) = params.iter().position(|p| p == name)
                {
                    temp_from_param.insert(tname.clone(), idx);
                }
            }
            HirStmt::Assign {
                target,
                op: AssignOp::Assign,
                value,
                span,
            } => {
                if let Some(lhs_p) = target_deref_param(target, *span, params, source) {
                    if let HirExpr::Deref { expr, .. } = value
                        && let HirExpr::Ident { name, .. } = expr.as_ref()
                        && let Some(rhs_p) = params.iter().position(|p| p == name)
                    {
                        assigned_from_deref.push((lhs_p, rhs_p));
                    } else if let HirExpr::Ident { name, .. } = value {
                        assigned_from_temp.push((lhs_p, name.clone()));
                    }
                }
            }
            HirStmt::Expr {
                expr:
                    HirExpr::AssignExpr {
                        target,
                        op: AssignOp::Assign,
                        value,
                        span,
                    },
                ..
            } => {
                if let Some(lhs_p) = target_deref_param(target, *span, params, source) {
                    if let HirExpr::Deref { expr, .. } = value.as_ref()
                        && let HirExpr::Ident { name, .. } = expr.as_ref()
                        && let Some(rhs_p) = params.iter().position(|p| p == name)
                    {
                        assigned_from_deref.push((lhs_p, rhs_p));
                    } else if let HirExpr::Ident { name, .. } = value.as_ref() {
                        assigned_from_temp.push((lhs_p, name.clone()));
                    }
                }
            }
            _ => {}
        }
    }

    for (i, j) in &assigned_from_deref {
        if i == j {
            continue;
        }
        for (dst, tname) in &assigned_from_temp {
            if *dst == *j && temp_from_param.get(tname) == Some(i) {
                return Some((*i, *j));
            }
        }
    }
    None
}

fn target_deref_param(
    target: &HirTarget,
    span: ironoak_hir::Span,
    params: &[String],
    source: &str,
) -> Option<usize> {
    match target {
        HirTarget::Ident(name) => {
            let stripped = name.strip_prefix('*')?;
            params.iter().position(|p| p == stripped.trim())
        }
        HirTarget::Wildcard => {
            let raw = source.get(span.start as usize..span.end as usize)?;
            let lhs = raw.split('=').next()?.trim();
            let stripped = lhs.strip_prefix('*')?.trim();
            params.iter().position(|p| p == stripped)
        }
        HirTarget::Index { base, index } => {
            if let (
                HirExpr::Ident { name, .. },
                HirExpr::Lit {
                    value: HirLiteral::Int(0),
                    ..
                },
            ) = (base.as_ref(), index.as_ref())
            {
                params.iter().position(|p| p == name)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn detect_param_null_cond_return(
    sctx: &SummarizeFileCtx<'_>,
    stmts: &[HirStmt],
    params: &[String],
) -> Option<CondReturnKind> {
    if stmts.len() < 2 {
        return None;
    }
    let HirStmt::If {
        cond,
        then_body,
        else_body,
        ..
    } = &stmts[0]
    else {
        return None;
    };
    let (param_idx, is_nonnull_then) = match cond {
        HirExpr::Binary {
            op: BinOp::Ne,
            left,
            right,
            ..
        } => {
            if matches!(
                right.as_ref(),
                HirExpr::Lit {
                    value: HirLiteral::Null,
                    ..
                }
            ) || matches!(right.as_ref(), HirExpr::Ident { name, .. } if is_null_ident(name))
            {
                if let HirExpr::Ident { name, .. } = left.as_ref() {
                    (params.iter().position(|p| p == name)?, true)
                } else {
                    return None;
                }
            } else {
                return None;
            }
        }
        HirExpr::Binary {
            op: BinOp::Eq,
            left,
            right,
            ..
        } if matches!(
            right.as_ref(),
            HirExpr::Lit {
                value: HirLiteral::Null,
                ..
            }
        ) || matches!(right.as_ref(), HirExpr::Ident { name, .. } if is_null_ident(name)) =>
        {
            if let HirExpr::Ident { name, .. } = left.as_ref() {
                (params.iter().position(|p| p == name)?, false)
            } else {
                return None;
            }
        }
        _ => return None,
    };

    let then_ret = extract_single_return(then_body)?;
    let else_ret = if !else_body.is_empty() {
        extract_single_return(else_body)?
    } else {
        extract_single_return(&stmts[1..])?
    };

    let mut env = Env::new_reachable();
    let mut dummy = Vec::new();
    let empty_witnesses = BTreeMap::new();
    let empty_fns = BTreeMap::new();
    let mut ctx = AnalyzeContext {
        language: sctx.gf.language,
        graph_file: sctx.gf,
        macros: sctx.macros,
        headers: sctx.headers,
        summaries: sctx.existing,
        findings: &mut dummy,
        return_vals: None,
        emit_findings: false,
        strict_oom: false,
        in_top_level: false,
        in_repr_or_str: false,
        fn_name: "",
        fmt_witnesses: &empty_witnesses,
        file_fns: &empty_fns,
        external_imports: sctx.external_imports,
        import_map: sctx.import_map,
        contracts: sctx.contracts,
        expr_depth: 0,
    };
    let v_then = eval_expr(then_ret, &mut env, &mut ctx);
    let v_else = eval_expr(else_ret, &mut env, &mut ctx);
    let (non_null_val, null_val) = if is_nonnull_then {
        (v_then, v_else)
    } else {
        (v_else, v_then)
    };
    Some(CondReturnKind::ParamNonNull {
        param_idx,
        non_null_val: Box::new(non_null_val),
        null_val: Box::new(null_val),
    })
}

fn extract_single_return(stmts: &[HirStmt]) -> Option<&HirExpr> {
    for st in stmts {
        if let HirStmt::Return { value: Some(e), .. } = st {
            return Some(e);
        }
    }
    None
}

fn detect_char_filter_loop(stmts: &[HirStmt], param0: &str) -> Option<CharSet> {
    let mut local_char_lists: BTreeMap<String, CharSet> = BTreeMap::new();
    let mut acc_var: Option<String> = None;
    let mut loop_body: Option<(String, &[HirStmt])> = None;
    let mut returns_acc = false;

    for st in stmts {
        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(name),
                init: Some(init),
                ..
            }
            | HirStmt::Assign {
                target: HirTarget::Ident(name),
                op: AssignOp::Assign,
                value: init,
                ..
            } => {
                if let HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } = init
                    && s.is_empty()
                {
                    acc_var = Some(name.clone());
                } else if let HirExpr::List { elements, .. } = init {
                    let mut cs = CharSet::EMPTY;
                    let mut all_lits = !elements.is_empty();
                    for el in elements {
                        if let HirExpr::Lit {
                            value: HirLiteral::Str(s),
                            ..
                        } = el
                        {
                            cs = cs.union(CharSet::from_literal(s));
                        } else {
                            all_lits = false;
                        }
                    }
                    if all_lits {
                        local_char_lists.insert(name.clone(), cs);
                    }
                }
            }
            HirStmt::Loop {
                iter_var: Some(HirTarget::Ident(iv)),
                iter_expr: Some(HirExpr::Ident { name: src, .. }),
                body,
                ..
            } if src == param0 => {
                loop_body = Some((iv.clone(), body.as_slice()));
            }
            HirStmt::Return {
                value: Some(HirExpr::Ident { name, .. }),
                ..
            } if acc_var.as_deref() == Some(name.as_str()) => {
                returns_acc = true;
            }
            _ => {}
        }
    }

    let (acc, (iv, body)) = (acc_var?, loop_body?);
    if !returns_acc {
        return None;
    }

    let mut total_cs = CharSet::EMPTY;
    if !collect_accum_charset(
        body,
        &acc,
        &iv,
        CharSet::ALL,
        &local_char_lists,
        &mut total_cs,
    ) {
        return None;
    }
    Some(total_cs)
}

fn collect_accum_charset(
    stmts: &[HirStmt],
    acc: &str,
    iv: &str,
    iv_allowed: CharSet,
    local_lists: &BTreeMap<String, CharSet>,
    out_cs: &mut CharSet,
) -> bool {
    for st in stmts {
        match st {
            HirStmt::Assign {
                target: HirTarget::Ident(t),
                op: AssignOp::AddAssign | AssignOp::ConcatAssign,
                value,
                ..
            } if t == acc => match value {
                HirExpr::Ident { name, .. } if name == iv => {
                    *out_cs = out_cs.union(iv_allowed);
                }
                HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } => {
                    *out_cs = out_cs.union(CharSet::from_literal(s));
                }
                HirExpr::Template { parts, .. } => {
                    for p in parts {
                        match p {
                            ironoak_hir::HirTemplatePart::Literal(s) => {
                                *out_cs = out_cs.union(CharSet::from_literal(s));
                            }
                            ironoak_hir::HirTemplatePart::Expr(_) => {
                                *out_cs = out_cs.union(CharSet::ALNUM);
                            }
                        }
                    }
                }
                _ => return false,
            },
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let then_cs = narrow_iv_guard(cond, iv, local_lists).unwrap_or(iv_allowed);
                if !collect_accum_charset(then_body, acc, iv, then_cs, local_lists, out_cs) {
                    return false;
                }
                if !collect_accum_charset(else_body, acc, iv, iv_allowed, local_lists, out_cs) {
                    return false;
                }
            }
            HirStmt::Block { stmts: inner, .. }
                if !collect_accum_charset(inner, acc, iv, iv_allowed, local_lists, out_cs) =>
            {
                return false;
            }
            _ => {}
        }
    }
    true
}

fn narrow_iv_guard(
    cond: &HirExpr,
    iv: &str,
    local_lists: &BTreeMap<String, CharSet>,
) -> Option<CharSet> {
    match cond {
        HirExpr::Binary {
            op: BinOp::Or,
            left,
            right,
            ..
        } => {
            let a = narrow_iv_guard(left, iv, local_lists)?;
            let b = narrow_iv_guard(right, iv, local_lists)?;
            Some(a.union(b))
        }
        HirExpr::Binary {
            op: BinOp::In,
            left,
            right,
            ..
        } => {
            if let HirExpr::Ident { name, .. } = left.as_ref()
                && name == iv
                && let HirExpr::Ident {
                    name: list_name, ..
                } = right.as_ref()
                && let Some(cs) = local_lists.get(list_name)
            {
                return Some(*cs);
            }
            None
        }
        _ => None,
    }
}

fn collect_opaque_receiver_field_mutations(stmts: &[HirStmt], out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            HirStmt::Assign {
                target: HirTarget::Field { base, field },
                value:
                    HirExpr::Call {
                        args,
                        is_new: false,
                        ..
                    },
                ..
            } => {
                if !args.is_empty()
                    && let HirExpr::Ident { name, .. } = base.as_ref()
                    && is_receiver_ident(name.trim_start_matches('$'))
                {
                    out.insert(field.clone());
                }
            }
            HirStmt::Expr {
                expr:
                    HirExpr::AssignExpr {
                        target: HirTarget::Field { base, field },
                        value,
                        ..
                    },
                ..
            } => {
                if matches!(value.as_ref(), HirExpr::Call { args, is_new: false, .. } if !args.is_empty())
                    && let HirExpr::Ident { name, .. } = base.as_ref()
                    && is_receiver_ident(name.trim_start_matches('$'))
                {
                    out.insert(field.clone());
                }
            }
            HirStmt::Block { stmts: inner, .. } => {
                collect_opaque_receiver_field_mutations(inner, out);
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_opaque_receiver_field_mutations(then_body, out);
                collect_opaque_receiver_field_mutations(else_body, out);
            }
            _ => {}
        }
    }
}

fn detect_simple_receiver_field_return(stmts: &[HirStmt]) -> Option<(String, Option<String>)> {
    for st in stmts {
        match st {
            HirStmt::Return {
                value: Some(HirExpr::Field { base, field, .. }),
                ..
            } => {
                if let HirExpr::Ident { name, .. } = base.as_ref()
                    && is_receiver_ident(name.trim_start_matches('$'))
                {
                    return Some((field.clone(), None));
                }
            }
            HirStmt::Return {
                value: Some(HirExpr::Index { base, index, .. }),
                ..
            } => {
                if let HirExpr::Field {
                    base: recv, field, ..
                } = base.as_ref()
                    && let HirExpr::Ident { name, .. } = recv.as_ref()
                    && is_receiver_ident(name.trim_start_matches('$'))
                {
                    let key_opt = match index.as_ref() {
                        HirExpr::Lit {
                            value: ironoak_hir::HirLiteral::Str(s),
                            ..
                        } => Some(s.clone()),
                        HirExpr::Lit {
                            value: ironoak_hir::HirLiteral::Int(n),
                            ..
                        } => Some(n.to_string()),
                        _ => None,
                    };
                    if key_opt.is_some() {
                        return Some((field.clone(), key_opt));
                    }
                }
            }
            HirStmt::Block { stmts: inner, .. } => {
                if let Some(f) = detect_simple_receiver_field_return(inner) {
                    return Some(f);
                }
            }
            _ => {}
        }
    }
    None
}

fn recover_cpp_method_name(source: &str, span: ironoak_hir::Span) -> Option<String> {
    let start = (span.start as usize).min(source.len());
    let end = (span.end as usize).min(source.len());
    let mut seg = source.get(start..end).unwrap_or("");
    if !seg.contains('(') {
        let lb = start.saturating_sub(96);
        seg = source.get(lb..end)?;
    }
    let brace = seg.find('{').unwrap_or(seg.len());
    let header = &seg[..brace];
    let lp = header.find('(')?;
    let before = header[..lp].trim();
    let tok = before
        .rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .find(|t| !t.is_empty())?;
    (tok.bytes()
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_'))
    .then(|| tok.to_string())
}

fn detect_cpp_implicit_this_field_return(stmts: &[HirStmt], fields: &[String]) -> Option<String> {
    for st in stmts {
        match st {
            HirStmt::Return {
                value: Some(HirExpr::Ident { name, .. }),
                ..
            } if fields.iter().any(|f| f == name) => {
                return Some(name.clone());
            }
            HirStmt::Block { stmts: inner, .. } => {
                if let Some(f) = detect_cpp_implicit_this_field_return(inner, fields) {
                    return Some(f);
                }
            }
            _ => {}
        }
    }
    None
}

fn split_c_field_decl(decl: &str) -> Option<(String, String)> {
    let (before_br, arr_suffix) = if let Some(lb) = decl.find('[') {
        (&decl[..lb], &decl[lb..])
    } else {
        (decl, "")
    };
    let before_br = before_br.trim();
    let name_start = before_br
        .char_indices()
        .rfind(|&(_, c)| !(c.is_ascii_alphanumeric() || c == '_'))
        .map(|(i, c)| i + c.len_utf8())
        .unwrap_or(0);
    let fname = before_br[name_start..].trim();
    if fname.is_empty() {
        return None;
    }
    let base_ty = before_br[..name_start].trim();
    if base_ty.is_empty() {
        return None;
    }
    Some((format!("{base_ty}{arr_suffix}"), fname.to_string()))
}

pub(crate) fn effective_workers(requested: usize, items: usize) -> usize {
    let avail = if requested > 0 {
        requested
    } else {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
    };
    avail.min(items).max(1)
}

pub(crate) fn run_parallel<T: Send>(
    n: usize,
    workers: usize,
    f: impl Fn(usize) -> T + Sync,
) -> Vec<T> {
    if n == 0 {
        return Vec::new();
    }
    if workers <= 1 || n <= 2 {
        return (0..n).map(f).collect();
    }
    let chunk_sz = n.div_ceil(workers);
    let mut results: Vec<Vec<(usize, T)>> = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for w in 0..workers {
            let start = w * chunk_sz;
            if start >= n {
                break;
            }
            let end = (start + chunk_sz).min(n);
            let f_ref = &f;
            handles.push(s.spawn(move || {
                let mut local = Vec::with_capacity(end - start);
                for i in start..end {
                    local.push((i, f_ref(i)));
                }
                local
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().unwrap_or_default())
            .collect()
    });
    let mut flat: Vec<(usize, T)> = results.drain(..).flatten().collect();
    flat.sort_by_key(|(idx, _)| *idx);
    flat.into_iter().map(|(_, v)| v).collect()
}

/// Extracts the full declared ISO C/C++ return type (including pointer `*` declarator stars)
/// preceding `f.name` in the function header, stripping leading `static`/`extern` qualifiers.
fn extract_c_fn_ret_ty(source: &str, f: &HirFn) -> Option<String> {
    if f.name.is_empty() {
        return None;
    }
    let raw = source.get(f.span.start as usize..f.span.end as usize)?;
    let hdr = raw.split('{').next()?;
    let lp = hdr.find('(')?;
    let before_lp = hdr[..lp].trim_end();
    let before_name = before_lp.strip_suffix(f.name.as_str())?.trim();
    if before_name.is_empty() {
        return None;
    }
    let cleaned: Vec<&str> = before_name
        .split_whitespace()
        .filter(|tok| !maple_core::axioms::is_c_static_or_extern_kw(tok))
        .collect();
    if cleaned.is_empty() {
        None
    } else {
        Some(cleaned.join(" "))
    }
}

fn c_type_is_unsigned(raw: &str, parsed: &HirType) -> bool {
    !parsed.is_pointer()
        && (parsed.is_signed_int() == Some(false)
            || raw
                .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .any(is_unsigned_type_tok))
}

fn is_explicit_null_tok_or_lit(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Null,
            ..
        } => true,
        HirExpr::Ident { name, .. } => is_null_ident(name),
        HirExpr::Cast { expr: inner, .. } => is_explicit_null_tok_or_lit(inner),
        _ => false,
    }
}

fn unwrap_direct_call_name(mut expr: &HirExpr) -> Option<&str> {
    loop {
        match expr {
            HirExpr::Cast { expr: inner, .. } => expr = inner,
            HirExpr::AssignExpr { value, .. } => expr = value,
            HirExpr::Call {
                callee,
                is_new: false,
                ..
            } => {
                if let HirExpr::Ident { name, .. } = callee.as_ref() {
                    return Some(name.as_str());
                }
                return None;
            }
            _ => return None,
        }
    }
}

#[derive(Default)]
struct ReturnDomainVotes {
    ptr_votes: BTreeMap<String, usize>,
    scalar_int_votes: BTreeMap<String, usize>,
    unsigned_votes: BTreeMap<String, usize>,
    signed_votes: BTreeMap<String, usize>,
}

fn collect_return_domain_expr(expr: &HirExpr, votes: &mut ReturnDomainVotes) {
    match expr {
        HirExpr::Binary {
            op: BinOp::Eq | BinOp::Ne,
            left,
            right,
            ..
        } => {
            if is_explicit_null_tok_or_lit(right)
                && let Some(fname) = unwrap_direct_call_name(left)
            {
                *votes.ptr_votes.entry(fname.to_string()).or_insert(0) += 1;
            } else if is_explicit_null_tok_or_lit(left)
                && let Some(fname) = unwrap_direct_call_name(right)
            {
                *votes.ptr_votes.entry(fname.to_string()).or_insert(0) += 1;
            }
            collect_return_domain_expr(left, votes);
            collect_return_domain_expr(right, votes);
        }
        HirExpr::Binary { left, right, .. } => {
            collect_return_domain_expr(left, votes);
            collect_return_domain_expr(right, votes);
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. }
        | HirExpr::AddressOf { expr: operand, .. } => collect_return_domain_expr(operand, votes),
        HirExpr::Field { base, .. } => collect_return_domain_expr(base, votes),
        HirExpr::Index { base, index, .. } => {
            collect_return_domain_expr(base, votes);
            collect_return_domain_expr(index, votes);
        }
        HirExpr::Call { callee, args, .. } => {
            collect_return_domain_expr(callee, votes);
            for a in args {
                collect_return_domain_expr(&a.value, votes);
            }
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_return_domain_expr(cond, votes);
            collect_return_domain_expr(then_expr, votes);
            collect_return_domain_expr(else_expr, votes);
        }
        HirExpr::AssignExpr { value, .. } => collect_return_domain_expr(value, votes),
        HirExpr::Comma { exprs, .. }
        | HirExpr::List {
            elements: exprs, ..
        } => {
            for e in exprs {
                collect_return_domain_expr(e, votes);
            }
        }
        _ => {}
    }
}

fn collect_return_domain_stmts(
    language: &str,
    stmts: &[HirStmt],
    var_types: &mut BTreeMap<String, (bool, bool, bool)>,
    votes: &mut ReturnDomainVotes,
) {
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(v),
                ty,
                init,
                ..
            } => {
                if let Some(ty_str) = ty {
                    let parsed = parse_type(language, ty_str);
                    let is_ptr = parsed.pointer_depth > 0;
                    let is_uns = c_type_is_unsigned(ty_str, &parsed);
                    let is_sint = !is_ptr
                        && parsed.is_primitive_scalar()
                        && !matches!(parsed.kind, ironoak_hir::HirTypeKind::Void);
                    var_types.insert(v.clone(), (is_ptr, is_uns, is_sint));
                    if let Some(init_e) = init
                        && let Some(fname) = unwrap_direct_call_name(init_e)
                    {
                        if is_ptr {
                            *votes.ptr_votes.entry(fname.to_string()).or_insert(0) += 1;
                        } else if is_uns {
                            *votes.unsigned_votes.entry(fname.to_string()).or_insert(0) += 1;
                            *votes.scalar_int_votes.entry(fname.to_string()).or_insert(0) += 1;
                        } else if is_sint {
                            *votes.signed_votes.entry(fname.to_string()).or_insert(0) += 1;
                            *votes.scalar_int_votes.entry(fname.to_string()).or_insert(0) += 1;
                        }
                    }
                }
                if let Some(init_e) = init {
                    collect_return_domain_expr(init_e, votes);
                }
            }
            HirStmt::Assign {
                target: HirTarget::Ident(v),
                op: AssignOp::Assign,
                value,
                ..
            } => {
                if let Some(&(is_ptr, is_uns, is_sint)) = var_types.get(v)
                    && let Some(fname) = unwrap_direct_call_name(value)
                {
                    if is_ptr {
                        *votes.ptr_votes.entry(fname.to_string()).or_insert(0) += 1;
                    } else if is_uns {
                        *votes.unsigned_votes.entry(fname.to_string()).or_insert(0) += 1;
                        *votes.scalar_int_votes.entry(fname.to_string()).or_insert(0) += 1;
                    } else if is_sint {
                        *votes.signed_votes.entry(fname.to_string()).or_insert(0) += 1;
                        *votes.scalar_int_votes.entry(fname.to_string()).or_insert(0) += 1;
                    }
                }
                collect_return_domain_expr(value, votes);
            }
            HirStmt::Assign { value, .. }
            | HirStmt::Expr { expr: value, .. }
            | HirStmt::Return {
                value: Some(value), ..
            } => collect_return_domain_expr(value, votes),
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_return_domain_expr(cond, votes);
                collect_return_domain_stmts(language, then_body, var_types, votes);
                collect_return_domain_stmts(language, else_body, var_types, votes);
            }
            HirStmt::Loop {
                init,
                cond,
                update,
                body,
                ..
            } => {
                if let Some(s) = init.as_deref() {
                    collect_return_domain_stmts(
                        language,
                        std::slice::from_ref(s),
                        var_types,
                        votes,
                    );
                }
                if let Some(c) = cond {
                    collect_return_domain_expr(c, votes);
                }
                if let Some(s) = update.as_deref() {
                    collect_return_domain_stmts(
                        language,
                        std::slice::from_ref(s),
                        var_types,
                        votes,
                    );
                }
                collect_return_domain_stmts(language, body, var_types, votes);
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                collect_return_domain_expr(scrutinee, votes);
                for a in arms {
                    collect_return_domain_stmts(language, &a.body, var_types, votes);
                }
                collect_return_domain_stmts(language, default, var_types, votes);
            }
            HirStmt::Block { stmts: inner, .. } => {
                collect_return_domain_stmts(language, inner, var_types, votes);
            }
            HirStmt::Label {
                stmt: Some(inner), ..
            } => {
                collect_return_domain_stmts(
                    language,
                    std::slice::from_ref(inner.as_ref()),
                    var_types,
                    votes,
                );
            }
            _ => {}
        }
    }
}

fn infer_workspace_c_return_domains(graph: &CodeGraph) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut votes = ReturnDomainVotes::default();
    for gf in &graph.files {
        if !matches!(gf.language, "c" | "cpp") {
            continue;
        }
        for f in &gf.hir.functions {
            if !f.name.is_empty()
                && let Some(ret_ty) =
                    extract_c_fn_ret_ty(&gf.source, f).or_else(|| f.return_ty.clone())
            {
                let parsed = parse_type(gf.language, &ret_ty);
                if parsed.pointer_depth > 0 {
                    *votes.ptr_votes.entry(f.name.clone()).or_insert(0) += 2;
                } else if c_type_is_unsigned(&ret_ty, &parsed) {
                    *votes.unsigned_votes.entry(f.name.clone()).or_insert(0) += 2;
                    *votes.scalar_int_votes.entry(f.name.clone()).or_insert(0) += 2;
                } else if parsed.is_primitive_scalar()
                    && !matches!(parsed.kind, ironoak_hir::HirTypeKind::Void)
                {
                    *votes.signed_votes.entry(f.name.clone()).or_insert(0) += 2;
                    *votes.scalar_int_votes.entry(f.name.clone()).or_insert(0) += 2;
                }
            }
            let mut var_types = BTreeMap::new();
            for p in &f.params {
                if let Some(ty_str) = p.ty.as_deref() {
                    let parsed = parse_type(gf.language, ty_str);
                    let is_ptr = parsed.pointer_depth > 0;
                    let is_uns = c_type_is_unsigned(ty_str, &parsed);
                    let is_sint = !is_ptr
                        && parsed.is_primitive_scalar()
                        && !matches!(parsed.kind, ironoak_hir::HirTypeKind::Void);
                    var_types.insert(p.name.clone(), (is_ptr, is_uns, is_sint));
                }
            }
            collect_return_domain_stmts(gf.language, &f.body, &mut var_types, &mut votes);
        }
        for cls in &gf.hir.classes {
            for m in &cls.methods {
                let mut var_types = BTreeMap::new();
                collect_return_domain_stmts(gf.language, &m.body, &mut var_types, &mut votes);
            }
        }
    }

    let mut fn_returns_pointer = BTreeSet::new();
    for (fname, &p_cnt) in &votes.ptr_votes {
        let s_cnt = votes.scalar_int_votes.get(fname).copied().unwrap_or(0);
        if p_cnt >= 2 && p_cnt > s_cnt {
            fn_returns_pointer.insert(fname.clone());
        }
    }

    let mut fn_returns_unsigned = BTreeSet::new();
    for (fname, &u_cnt) in &votes.unsigned_votes {
        let s_cnt = votes.signed_votes.get(fname).copied().unwrap_or(0);
        let p_cnt = votes.ptr_votes.get(fname).copied().unwrap_or(0);
        if u_cnt >= 2 && u_cnt > s_cnt && u_cnt > p_cnt {
            fn_returns_unsigned.insert(fname.clone());
        }
    }

    (fn_returns_pointer, fn_returns_unsigned)
}

#[cfg(test)]
mod tests {
    use super::*;
    use maple_core::{ScanConfig, build_from_memory};

    #[test]
    fn infers_pointer_and_unsigned_return_domains_without_eq_zero() {
        let corpus = vec![
            (
                "a.c".to_string(),
                "c",
                r#"
                unsigned int get_len(void) { return 4; }
                void f1(char *buf) {
                    if (fgets(buf, 10, stdin) == NULL) return;
                    char *p = fopen("x", "r");
                    if (p == NULL) return;
                    int r = strcmp(buf, "a");
                    if (r == 0) return;
                }
                "#
                .to_string(),
            ),
            (
                "b.c".to_string(),
                "c",
                r#"
                void f2(char *buf) {
                    if (fgets(buf, 10, stdin) != NULL) return;
                    if (fopen("y", "r") != NULL) return;
                    if (strcmp(buf, "b") == 0) return;
                }
                "#
                .to_string(),
            ),
        ];
        let graph = build_from_memory(corpus, &ScanConfig::default());
        let ws = build_workspace_summary(&graph, 1);
        assert_eq!(ws.fn_returns_pointer.len(), 2);
        assert_eq!(ws.fn_returns_unsigned.len(), 1);
        assert!(!ws.resource_graph.acquire_family.is_empty() || ws.resource_graph.votes.is_empty());
    }
}
