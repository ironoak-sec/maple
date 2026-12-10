//! Phase B Step 1 — Compact Bi-Abductive Symbolic Summary Extraction.
//!
//! Extracts compact, sound, composable function and file summaries ([`VmFileSummary`] /
//! [`VmFuncSummary`]) directly from [`ironoak_hir::HirFile`] for whole-repository
//! inter-procedural composition across 200K+ files without retaining any HIR AST trees.
//!
//! Three strictly bounded passes per non-empty function:
//! 1. **Guard-Aware Single-Pass Abstract Symbolic Walk**: extracts [`RetEffect`],
//!    dominating-guard-checked [`ParamEffect`]s (`Frees`, `UncheckedDeref`, `UncheckedDiv`,
//!    `UncheckedIndex`, `UncheckedLocalBufIndex`, `MutatesOut`), and sequential outgoing
//!    [`VmCallSite`]s with post-call local use tracking (`post_deref_locals`,
//!    `post_div_locals`, `post_local_free_locals`, `post_local_sinks`).
//! 2. **Bi-Abduced Parameter Sink Templates**: for functions containing a sink call,
//!    runs a single step-bounded concrete MVM world (`MAX_SUM_STEPS`) with sentinel
//!    parameters `__MAPLE_PARAM_i__` to extract exact `(prefix, suffix)` sink templates
//!    and prove whether the function locally sanitizes `p_i` via Differential Noninterference.
//! 3. **Behavioral String Transfer Table**: for non-void, non-sink functions returning
//!    a parameter-dependent concrete string, evaluates concrete outputs on `"mapleok"`
//!    and canonical adversarial probes across 8 grammar families to capture the exact
//!    runtime semantics of any handwritten custom sanitizer/formatter/validator.

use std::collections::{HashMap, HashSet};

use ironoak_hir::{
    AssignOp, BinOp, HirArg, HirExpr, HirFile, HirFn, HirLiteral, HirStmt, HirTarget,
    HirTemplatePart, Span, UnaryOp,
};

use crate::oracle::{SinkGrammar, check_noninterference};
use crate::stdlib::{
    is_external_source_call, is_source_ident_or_base, lookup_sink_spec, numeric_parse_target,
};
use crate::value::{AllocKind, CVal, Concrete, NumType, SymId};
use crate::vm::{
    FileIndex, HostContextLookup, canonical_expr_key, elem_bytes_from_type,
    eval_well_known_static_field, exact_primitive_sizeof, extract_callee_info,
    extract_sizeof_factor, is_route_handler, is_source_field, parse_stack_array_decl,
    run_summary_probe_world,
};

// Strict resource & memory budgets (must stay <0.05ms/fn across 200K+ files).
const MAX_SUM_STEPS: usize = 256;
const MAX_SUM_EXPR_DEPTH: usize = 32;
const MAX_SINK_PROBE_PARAMS: usize = 6;
const MAX_TRANSFER_PROBE_PARAMS: usize = 4;
const MAX_TRANSFER_BODY_STMTS: usize = 64;
const MAX_SUMMARY_STR_LEN: usize = 256;
const MAX_CALLS_PER_FN: usize = 64;
const MAX_FUNCS_PER_FILE: usize = 512;

/// Canonical adversarial probes for [`ParamStrTransfer`] across major injection grammars.
const STR_TRANSFER_PROBES: &[(SinkGrammar, &str)] = &[
    (SinkGrammar::Sql, "' OR '1'='1"),
    (SinkGrammar::Html, "<svg/onload=alert(1)>"),
    (SinkGrammar::Shell, "; id"),
    (SinkGrammar::FilePath, "../../etc/passwd"),
    (SinkGrammar::XPath, "' or '1'='1"),
    (SinkGrammar::Ldap, "*)(uid=*))"),
    (SinkGrammar::UrlRedirect, "https://evil.example/"),
    (SinkGrammar::HttpHeader, "ok\r\nSet-Cookie: a=b"),
];

// =============================================================================
// Public Data Model
// =============================================================================

/// File-level bundle of bi-abductive function summaries + imports for whole-repo IPC.
#[derive(Clone, Debug, Default)]
pub struct VmFileSummary {
    pub file_id: u32,
    pub path: String,
    pub language: &'static str,
    /// Imported module paths / symbols (normalized, e.g. from `hir.imports`).
    pub imports: Vec<VmImport>,
    /// Bi-abductive summaries for every non-empty function/method in this file.
    pub functions: Vec<VmFuncSummary>,
}

/// Normalized import / include / use directive.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VmImport {
    pub module: String,
    pub names: Vec<String>,
    pub alias: Option<String>,
}

/// Abstract return-value postcondition of a function `f(p_0, ..., p_{k-1})`.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub enum RetEffect {
    #[default]
    Unknown,
    /// Always returns concrete integer `val`.
    ConstInt(i128),
    /// Always returns concrete string `s`.
    ConstStr(String),
    /// May return `NULL` / `None` / `null` (on a feasible path!).
    MayBeNull,
    /// Returns a freshly allocated heap/stack memory region of known capacity (`Some(cap)` or `ParamCap(p_idx)`).
    AllocHeap {
        cap: Option<i128>,
        param_cap: Option<u8>,
        elem_bytes: i128,
    },
    /// Returns an untrusted external source value (e.g. `$_GET`, `getenv`, `getParameter`, `fgets`, `recv`).
    TaintedSource,
    /// Returns a tainted integer (e.g. `atoi(getenv(...))` or `rand()`/`fscanf` integer input).
    TaintedInt,
    /// Directly forwards parameter `p_idx` (optionally wrapped with `prefix`/`suffix` or transformed).
    ParamForward(u8),
}

/// Abstract effect of a function on an out-parameter or mutable pointer parameter `p_idx`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OutParamEffect {
    WritesNull,
    WritesZero,
    WritesConstInt(i128),
    WritesTainted,
    WritesCleanConst,
    AllocatesHeap { cap: Option<i128> },
}

/// Bi-abduced memory/ownership precondition or effect on parameter `p_idx`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ParamEffect {
    /// Frees parameter `p_idx` (unconditionally or on a feasible path without guard against double-free).
    Frees {
        param: u8,
        kind: AllocKind,
        span: (u32, u32),
    },
    /// Dereferences parameter `p_idx` WITHOUT a dominating `p_idx != NULL` guard!
    /// (CRITICAL SOUNDNESS: if `f` checks `if (p != NULL) *p = 1;`, do NOT emit `UncheckedDeref`!)
    UncheckedDeref { param: u8, span: (u32, u32) },
    /// Divides/modulos by parameter `p_idx` WITHOUT a dominating `p_idx != 0` guard!
    UncheckedDiv { param: u8, span: (u32, u32) },
    /// Indexes parameter `p_idx` at constant offset `index` WITHOUT a dominating bounds check!
    UncheckedIndex {
        param: u8,
        index: i128,
        is_write: bool,
        span: (u32, u32),
    },
    /// Parameter `p_idx` is used as index into a local fixed-capacity buffer of size `buf_cap`
    /// without a dominating bounds check (`0 <= p_idx < buf_cap`).
    UncheckedLocalBufIndex {
        param: u8,
        buf_cap: i128,
        is_write: bool,
        span: (u32, u32),
    },
    /// Mutates parameter `p_idx` (pointer/out-param/buffer).
    MutatesOut {
        param: u8,
        effect: OutParamEffect,
        span: (u32, u32),
    },
}

/// Bi-abduced injection sink summary: parameter `p_idx` reaches sink grammar `grammar`
/// inside template `prefix + <p_idx> + suffix` (or with local sanitization already applied).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamSinkSummary {
    pub param: u8,
    pub grammar: SinkGrammar,
    /// Concrete surrounding template extracted via sentinel substitution (`prefix + SENTINEL + suffix`).
    pub prefix: String,
    pub suffix: String,
    /// True if `f` itself already neutralizes adversarial probes for `grammar` on `p_idx`
    /// (proved by running `f` on benign + adversarial probes inside Pass 1!).
    pub locally_sanitized: bool,
    pub span: (u32, u32),
}

/// Behavioral string-transfer summary for a cross-file sanitizer / formatter / wrapper `f(p_idx)`:
/// records exact concrete outputs of `f` on `"mapleok"` and canonical adversarial probes
/// when `f` transforms `p_idx` into its return value!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamStrTransfer {
    pub param: u8,
    /// Concrete output on `"mapleok"`.
    pub benign_out: String,
    /// Concrete `(grammar, attack_probe_output)` for each grammar's primary adversarial probe.
    /// Allows O(1) cross-file Differential Noninterference verification of ANY custom sanitizer!
    pub probe_outputs: Vec<(SinkGrammar, String)>,
}

/// Abstract representation of one argument expression passed at an outgoing call site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CallArgVal {
    Unknown,
    Null,
    ConstInt(i128),
    ConstStr(String),
    TaintedStr,
    TaintedInt,
    /// A local variable holding a freshly allocated region of known kind & capacity.
    LocalAlloc {
        alloc_id: u32,
        kind: AllocKind,
        cap: i128,
        elem_bytes: i128,
    },
    /// Forwards caller's own parameter `p_idx` (enables transitive N-hop composition!).
    CallerParam(u8),
    /// Result of an earlier call site `prior_call_idx` in this same function!
    /// (Enables `p = alloc_buf(10); free_buf(p);` and `x = badSource(); badSink(x);`!)
    PriorCallResult(u16),
    /// Result of transforming a tainted value through an earlier call site `prior_call_idx`
    /// (enables `clean = Sanitizer.escape(tainted); repo.query(clean);`!).
    PriorCallOnTainted {
        call_idx: u16,
        arg_pos: u8,
    },
    /// Address-of (`&local_var`) or mutable buffer variable `local_id` passed by pointer/ref
    /// so cross-file out-param mutations (`badSource(&data)`) link into later calls (`badSink(data)`)!
    LocalVarRef(u32),
}

/// One outgoing call site inside a function, with sequence order and post-call local observations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VmCallSite {
    pub call_idx: u16,
    /// Raw full callee expression (e.g. `repo.findUser`, `Sanitizer.escapeId`, `badSink`).
    pub callee_full: String,
    /// Method / leaf function name (e.g. `findUser`, `escapeId`, `badSink`).
    pub callee_method: String,
    /// Receiver variable type / class name if known (e.g. from `var r = new Repo()` or parameter type!).
    pub receiver_type: Option<String>,
    pub args: Vec<CallArgVal>,
    /// Local variable ID (if any) corresponding to each argument position `j`, matching
    /// `assigned_local` and `post_*_locals` for exact cross-file pointer/alias tracking.
    pub arg_locals: Vec<Option<u32>>,
    /// Local variable ID receiving the return value (if assigned `x = foo(...)`), for chaining!
    pub assigned_local: Option<u32>,
    /// Local variable IDs that are dereferenced AFTER this call site without reassignment/null-check!
    /// (Enables cross-file `p = alloc(); release(p); *p = 1;` UAF AND `p = get_null(); *p = 1;` NULL deref!)
    pub post_deref_locals: Vec<(u32, (u32, u32))>,
    /// Local variable IDs that are divided by AFTER this call site without reassignment/zero-check!
    pub post_div_locals: Vec<(u32, (u32, u32))>,
    /// Local variable IDs that are freed locally AFTER this call site (`p = alloc(); release(p); free(p);` double-free!).
    pub post_local_free_locals: Vec<(u32, AllocKind, (u32, u32))>,
    /// Local variable IDs that flow into a local sink AFTER this call site (`x = badSource(); system(x);`!).
    #[allow(clippy::type_complexity)]
    pub post_local_sinks: Vec<(u32, SinkGrammar, String, String, (u32, u32))>,
    pub span: (u32, u32),
}

/// Complete bi-abductive summary for one function/method/top-level unit.
#[derive(Clone, Debug, Default)]
pub struct VmFuncSummary {
    pub file_id: u32,
    pub language: &'static str,
    pub name: String,
    pub class_name: Option<String>,
    pub qualified_name: String,
    pub is_method: bool,
    pub is_test: bool,
    pub is_entrypoint: bool,
    pub num_params: u8,
    pub span: (u32, u32),
    pub ret_effect: RetEffect,
    /// Exact `call_idx` in `calls` whose return value is returned by this function
    /// (e.g. `return foo(...);` or `x = foo(...); return x;`), enabling sound N-hop
    /// return-value and sanitizer-transfer propagation without guessing.
    pub returned_call: Option<u16>,
    pub param_effects: Vec<ParamEffect>,
    pub param_sinks: Vec<ParamSinkSummary>,
    pub str_transfers: Vec<ParamStrTransfer>,
    pub calls: Vec<VmCallSite>,
}

// =============================================================================
// Public Entry Point
// =============================================================================

/// Extracts compact bi-abductive symbolic summaries for all non-empty functions,
/// methods, and top-level statements in `hir`.
pub fn extract_file_summary(
    file_id: u32,
    path: &str,
    hir: &HirFile,
    source: &str,
    host_lookup: Option<HostContextLookup<'_>>,
) -> VmFileSummary {
    let imports = extract_imports(hir);
    let has_any_unit = !hir.top_stmts.is_empty()
        || hir.functions.iter().any(|f| !f.body.is_empty())
        || hir
            .classes
            .iter()
            .any(|c| c.methods.iter().any(|m| !m.body.is_empty()));

    if !has_any_unit {
        return VmFileSummary {
            file_id,
            path: path.to_string(),
            language: hir.language,
            imports,
            functions: Vec::new(),
        };
    }

    let index = FileIndex::build(hir, source);
    let file_has_sink = file_contains_sink_call(hir, &index);
    let mut functions = Vec::new();

    for func in &hir.functions {
        if func.body.is_empty() || functions.len() >= MAX_FUNCS_PER_FILE {
            continue;
        }
        functions.push(summarize_fn(
            file_id,
            &index,
            source,
            host_lookup,
            func,
            func.class_name.as_deref(),
            &HashMap::new(),
            file_has_sink,
        ));
    }

    for cls in &hir.classes {
        let mut field_types: HashMap<String, String> = HashMap::new();
        for fld in &cls.fields {
            if let Some(ty) = fld.ty.as_deref().and_then(normalize_type_name) {
                field_types.insert(fld.name.clone(), ty);
            }
        }
        for method in &cls.methods {
            if method.body.is_empty() || functions.len() >= MAX_FUNCS_PER_FILE {
                continue;
            }
            let cname = method.class_name.as_deref().or(Some(cls.name.as_str()));
            functions.push(summarize_fn(
                file_id,
                &index,
                source,
                host_lookup,
                method,
                cname,
                &field_types,
                file_has_sink,
            ));
        }
    }

    if !hir.top_stmts.is_empty() && functions.len() < MAX_FUNCS_PER_FILE {
        functions.push(summarize_top_stmts(file_id, &index, source, &hir.top_stmts));
    }

    VmFileSummary {
        file_id,
        path: path.to_string(),
        language: hir.language,
        imports,
        functions,
    }
}

fn extract_imports(hir: &HirFile) -> Vec<VmImport> {
    hir.imports
        .iter()
        .filter_map(|imp| {
            let module = imp.module.trim().to_string();
            let mut names = Vec::with_capacity(imp.names.len());
            let mut alias = None;
            for (n, a) in &imp.names {
                let nt = n.trim();
                if !nt.is_empty() {
                    names.push(nt.to_string());
                }
                if alias.is_none() && a.is_some() {
                    alias = a.clone();
                }
            }
            if module.is_empty() && names.is_empty() {
                return None;
            }
            Some(VmImport {
                module,
                names,
                alias,
            })
        })
        .collect()
}

// =============================================================================
// Internal Abstract State (Pass 1)
// =============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum TemplateSource {
    Param(u8),
    Local(u32),
    Tainted,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum AbsVal {
    Unknown,
    Null,
    ConstInt(i128),
    ConstStr(String),
    TaintedStr,
    TaintedInt,
    Param(u8),
    /// Linear byte-size expression `param * elem_bytes` (e.g. `n * sizeof(int)`).
    ParamScaled {
        param: u8,
        elem_bytes: i128,
    },
    LocalAlloc {
        alloc_id: u32,
        kind: AllocKind,
        cap: Option<i128>,
        param_cap: Option<u8>,
        elem_bytes: i128,
    },
    StrTemplate {
        source: TemplateSource,
        prefix: String,
        suffix: String,
    },
    PriorCall {
        call_idx: u16,
        tainted_arg_pos: Option<u8>,
    },
    AddrOf {
        local_id: u32,
        var_name: String,
    },
}

impl AbsVal {
    fn is_tainted(&self) -> bool {
        matches!(
            self,
            Self::TaintedStr
                | Self::TaintedInt
                | Self::StrTemplate {
                    source: TemplateSource::Tainted,
                    ..
                }
        )
    }

    fn as_param(&self) -> Option<u8> {
        match *self {
            Self::Param(p) => Some(p),
            _ => None,
        }
    }
}

/// Dominating path-guard facts for strictly sound precondition bi-abduction.
#[derive(Clone, Debug, Default)]
struct GuardSet {
    non_null_vars: HashSet<String>,
    non_null_params: u64,
    non_zero_vars: HashSet<String>,
    non_zero_params: u64,
    non_neg_vars: HashSet<String>,
    non_neg_params: u64,
    /// Strict exclusive upper bound (`var < ub`).
    upper_bound_vars: HashMap<String, i128>,
    upper_bound_params: HashMap<u8, i128>,
    /// Variable/param has been checked against some upper bound (`i < n`, `i < len`, etc.).
    any_upper_bound_vars: HashSet<String>,
    any_upper_bound_params: u64,
    /// Largest strict lower bound observed on any length-like variable/param (`n > k` -> `k`).
    max_len_guard: Option<i128>,
}

impl GuardSet {
    #[inline]
    fn param_bit(p: u8) -> u64 {
        if p < 64 { 1u64 << p } else { 0 }
    }

    fn mark_non_null(&mut self, var: &str, param: Option<u8>) {
        self.non_null_vars.insert(var.to_string());
        if let Some(p) = param {
            self.non_null_params |= Self::param_bit(p);
        }
    }

    fn mark_non_zero(&mut self, var: &str, param: Option<u8>) {
        self.non_zero_vars.insert(var.to_string());
        if let Some(p) = param {
            self.non_zero_params |= Self::param_bit(p);
        }
    }

    fn mark_non_neg(&mut self, var: &str, param: Option<u8>) {
        self.non_neg_vars.insert(var.to_string());
        if let Some(p) = param {
            self.non_neg_params |= Self::param_bit(p);
        }
    }

    fn mark_upper_bound(&mut self, var: &str, param: Option<u8>, exclusive_ub: i128) {
        self.upper_bound_vars
            .entry(var.to_string())
            .and_modify(|cur| {
                if exclusive_ub < *cur {
                    *cur = exclusive_ub;
                }
            })
            .or_insert(exclusive_ub);
        self.any_upper_bound_vars.insert(var.to_string());
        if let Some(p) = param {
            self.upper_bound_params
                .entry(p)
                .and_modify(|cur| {
                    if exclusive_ub < *cur {
                        *cur = exclusive_ub;
                    }
                })
                .or_insert(exclusive_ub);
            self.any_upper_bound_params |= Self::param_bit(p);
        }
    }

    fn mark_any_upper_bound(&mut self, var: &str, param: Option<u8>) {
        self.any_upper_bound_vars.insert(var.to_string());
        if let Some(p) = param {
            self.any_upper_bound_params |= Self::param_bit(p);
        }
    }

    fn record_len_lower_bound(&mut self, strict_gt: i128) {
        self.max_len_guard = Some(match self.max_len_guard {
            Some(prev) => prev.max(strict_gt),
            None => strict_gt,
        });
    }

    fn is_non_null(&self, var: Option<&str>, param: Option<u8>) -> bool {
        if let Some(v) = var
            && self.non_null_vars.contains(v)
        {
            return true;
        }
        if let Some(p) = param
            && (self.non_null_params & Self::param_bit(p)) != 0
        {
            return true;
        }
        false
    }

    fn is_non_zero(&self, var: Option<&str>, param: Option<u8>) -> bool {
        if let Some(v) = var
            && self.non_zero_vars.contains(v)
        {
            return true;
        }
        if let Some(p) = param
            && (self.non_zero_params & Self::param_bit(p)) != 0
        {
            return true;
        }
        false
    }

    fn is_non_neg(&self, var: Option<&str>, param: Option<u8>) -> bool {
        if let Some(v) = var
            && self.non_neg_vars.contains(v)
        {
            return true;
        }
        if let Some(p) = param
            && (self.non_neg_params & Self::param_bit(p)) != 0
        {
            return true;
        }
        false
    }

    fn has_upper_bound_le(&self, var: Option<&str>, param: Option<u8>, cap: i128) -> bool {
        if let Some(v) = var
            && let Some(&ub) = self.upper_bound_vars.get(v)
            && ub <= cap
        {
            return true;
        }
        if let Some(p) = param
            && let Some(&ub) = self.upper_bound_params.get(&p)
            && ub <= cap
        {
            return true;
        }
        false
    }

    fn is_const_index_guarded(&self, index: i128) -> bool {
        if index < 0 {
            return false;
        }
        self.max_len_guard.is_some_and(|lb| lb >= index)
    }

    fn invalidate_var(&mut self, var: &str, param: Option<u8>) {
        self.non_null_vars.remove(var);
        self.non_zero_vars.remove(var);
        self.non_neg_vars.remove(var);
        self.upper_bound_vars.remove(var);
        self.any_upper_bound_vars.remove(var);
        if let Some(p) = param {
            let mask = !Self::param_bit(p);
            self.non_null_params &= mask;
            self.non_zero_params &= mask;
            self.non_neg_params &= mask;
            self.upper_bound_params.remove(&p);
            self.any_upper_bound_params &= mask;
        }
    }

    /// Soundly retains only guards present in BOTH `self` and `other`.
    fn intersect(&self, other: &Self) -> Self {
        let mut upper_bound_vars = HashMap::new();
        for (k, &v1) in &self.upper_bound_vars {
            if let Some(&v2) = other.upper_bound_vars.get(k) {
                upper_bound_vars.insert(k.clone(), v1.max(v2));
            }
        }
        let mut upper_bound_params = HashMap::new();
        for (&k, &v1) in &self.upper_bound_params {
            if let Some(&v2) = other.upper_bound_params.get(&k) {
                upper_bound_params.insert(k, v1.max(v2));
            }
        }
        let max_len_guard = match (self.max_len_guard, other.max_len_guard) {
            (Some(a), Some(b)) => Some(a.min(b)),
            _ => None,
        };
        Self {
            non_null_vars: self
                .non_null_vars
                .intersection(&other.non_null_vars)
                .cloned()
                .collect(),
            non_null_params: self.non_null_params & other.non_null_params,
            non_zero_vars: self
                .non_zero_vars
                .intersection(&other.non_zero_vars)
                .cloned()
                .collect(),
            non_zero_params: self.non_zero_params & other.non_zero_params,
            non_neg_vars: self
                .non_neg_vars
                .intersection(&other.non_neg_vars)
                .cloned()
                .collect(),
            non_neg_params: self.non_neg_params & other.non_neg_params,
            upper_bound_vars,
            upper_bound_params,
            any_upper_bound_vars: self
                .any_upper_bound_vars
                .intersection(&other.any_upper_bound_vars)
                .cloned()
                .collect(),
            any_upper_bound_params: self.any_upper_bound_params & other.any_upper_bound_params,
            max_len_guard,
        }
    }
}

struct SummaryWalker<'a> {
    index: &'a FileIndex<'a>,
    source: &'a str,
    class_name: Option<String>,
    field_types: &'a HashMap<String, String>,
    /// Original parameter name -> logical param index `0..num_params`.
    param_names: HashMap<String, u8>,
    /// Parameter raw type annotations (to detect pointer/ref/out parameters).
    param_raw_tys: HashMap<u8, String>,
    /// Variable name -> current abstract value.
    env: HashMap<String, AbsVal>,
    /// Variable name -> deterministic local variable ID (`1, 2, ...`).
    local_ids: HashMap<String, u32>,
    /// Variable name -> origin local variable ID (follows `q = p` aliases).
    local_origin: HashMap<String, u32>,
    /// Variable name -> known receiver class/struct type name.
    var_types: HashMap<String, String>,
    /// Local variable IDs that were passed by `&var` (address-of) to an earlier call.
    out_ref_locals: HashSet<u32>,
    /// Active post-call watches: `local_id -> Vec<call_idx>` for locals not yet reassigned.
    active_watches: HashMap<u32, Vec<u16>>,
    guards: GuardSet,
    next_local_id: u32,
    next_alloc_id: u32,
    steps: usize,
    expr_depth: usize,
    saw_sink_call: bool,
    saw_internal_call: bool,
    returns: Vec<RetEffect>,
    returned_calls: Vec<u16>,
    param_effects: Vec<ParamEffect>,
    calls: Vec<VmCallSite>,
}

impl<'a> SummaryWalker<'a> {
    fn new(
        index: &'a FileIndex<'a>,
        source: &'a str,
        class_name: Option<String>,
        field_types: &'a HashMap<String, String>,
        func: Option<&HirFn>,
        param_offset: usize,
    ) -> Self {
        let mut walker = Self {
            index,
            source,
            class_name,
            field_types,
            param_names: HashMap::new(),
            param_raw_tys: HashMap::new(),
            env: HashMap::new(),
            local_ids: HashMap::new(),
            local_origin: HashMap::new(),
            var_types: HashMap::new(),
            out_ref_locals: HashSet::new(),
            active_watches: HashMap::new(),
            guards: GuardSet::default(),
            next_local_id: 1,
            next_alloc_id: 1,
            steps: 0,
            expr_depth: 0,
            saw_sink_call: false,
            saw_internal_call: false,
            returns: Vec::new(),
            returned_calls: Vec::new(),
            param_effects: Vec::new(),
            calls: Vec::new(),
        };

        if let Some(f) = func {
            for (idx, p) in f.params.iter().skip(param_offset).enumerate() {
                if idx > u8::MAX as usize {
                    break;
                }
                let pidx = idx as u8;
                walker.param_names.insert(p.name.clone(), pidx);
                walker.env.insert(p.name.clone(), AbsVal::Param(pidx));
                let lid = walker.intern_local(&p.name);
                walker.local_origin.insert(p.name.clone(), lid);
                if let Some(raw_ty) = &p.ty {
                    walker.param_raw_tys.insert(pidx, raw_ty.clone());
                    if let Some(norm) = normalize_type_name(raw_ty) {
                        walker.var_types.insert(p.name.clone(), norm);
                    }
                    if let Some(nt) = NumType::parse(raw_ty, index.lang)
                        && !nt.is_signed()
                    {
                        walker.guards.mark_non_neg(&p.name, Some(pidx));
                    }
                }
            }
        }

        walker
    }

    #[inline]
    fn tick(&mut self) -> bool {
        self.steps = self.steps.saturating_add(1);
        self.steps <= MAX_SUM_STEPS
    }

    fn intern_local(&mut self, name: &str) -> u32 {
        if let Some(&id) = self.local_ids.get(name) {
            return id;
        }
        let id = self.next_local_id;
        self.next_local_id = self.next_local_id.saturating_add(1);
        self.local_ids.insert(name.to_string(), id);
        id
    }

    fn alloc_id(&mut self) -> u32 {
        let id = self.next_alloc_id;
        self.next_alloc_id = self.next_alloc_id.saturating_add(1);
        id
    }

    fn watch_local_for_call(&mut self, local_id: u32, call_idx: u16) {
        let entry = self.active_watches.entry(local_id).or_default();
        if !entry.contains(&call_idx) {
            entry.push(call_idx);
        }
    }

    fn stop_watching_local(&mut self, local_id: u32) {
        self.active_watches.remove(&local_id);
        self.out_ref_locals.remove(&local_id);
    }

    fn expr_local_id(&self, expr: &HirExpr) -> Option<u32> {
        match expr {
            HirExpr::Ident { name, .. } => self
                .local_origin
                .get(name)
                .copied()
                .or_else(|| self.local_ids.get(name).copied()),
            HirExpr::Cast { expr, .. } => self.expr_local_id(expr),
            _ => None,
        }
    }

    fn expr_var_name<'b>(&self, expr: &'b HirExpr) -> Option<&'b str> {
        match expr {
            HirExpr::Ident { name, .. } => Some(name.as_str()),
            HirExpr::Cast { expr, .. } => self.expr_var_name(expr),
            _ => None,
        }
    }

    fn push_param_effect(&mut self, eff: ParamEffect) {
        if !self.param_effects.contains(&eff) {
            self.param_effects.push(eff);
        }
    }

    fn record_post_deref(&mut self, local_id: u32, span: Span) {
        let sp = (span.start, span.end);
        let Some(call_indices) = self.active_watches.get(&local_id).cloned() else {
            return;
        };
        for cid in call_indices {
            if let Some(cs) = self.calls.get_mut(cid as usize)
                && !cs.post_deref_locals.contains(&(local_id, sp))
            {
                cs.post_deref_locals.push((local_id, sp));
            }
        }
    }

    fn record_post_div(&mut self, local_id: u32, span: Span) {
        let sp = (span.start, span.end);
        let Some(call_indices) = self.active_watches.get(&local_id).cloned() else {
            return;
        };
        for cid in call_indices {
            if let Some(cs) = self.calls.get_mut(cid as usize)
                && !cs.post_div_locals.contains(&(local_id, sp))
            {
                cs.post_div_locals.push((local_id, sp));
            }
        }
    }

    fn record_post_free(&mut self, local_id: u32, kind: AllocKind, span: Span) {
        let sp = (span.start, span.end);
        let Some(call_indices) = self.active_watches.get(&local_id).cloned() else {
            return;
        };
        for cid in call_indices {
            if let Some(cs) = self.calls.get_mut(cid as usize)
                && !cs.post_local_free_locals.contains(&(local_id, kind, sp))
            {
                cs.post_local_free_locals.push((local_id, kind, sp));
            }
        }
    }

    fn record_post_sink(
        &mut self,
        local_id: u32,
        grammar: SinkGrammar,
        prefix: &str,
        suffix: &str,
        span: Span,
    ) {
        let sp = (span.start, span.end);
        let Some(call_indices) = self.active_watches.get(&local_id).cloned() else {
            return;
        };
        let pref = truncate_utf8(prefix, MAX_SUMMARY_STR_LEN);
        let suff = truncate_utf8(suffix, MAX_SUMMARY_STR_LEN);
        for cid in call_indices {
            if let Some(cs) = self.calls.get_mut(cid as usize)
                && !cs
                    .post_local_sinks
                    .iter()
                    .any(|(l, g, _, _, s)| *l == local_id && *g == grammar && *s == sp)
            {
                cs.post_local_sinks
                    .push((local_id, grammar, pref.clone(), suff.clone(), sp));
            }
        }
    }

    fn walk_stmts(&mut self, stmts: &[HirStmt]) {
        for stmt in stmts {
            if !self.tick() {
                break;
            }
            self.walk_stmt(stmt);
        }
    }

    fn walk_stmt(&mut self, stmt: &HirStmt) {
        match stmt {
            HirStmt::VarDecl {
                target,
                ty,
                init,
                span,
                ..
            } => {
                let target_lid = match target {
                    HirTarget::Ident(name) => Some(self.intern_local(name)),
                    _ => None,
                };
                if let (HirTarget::Ident(name), Some(raw_ty)) = (target, ty.as_deref())
                    && let Some(norm) = normalize_type_name(raw_ty)
                {
                    self.var_types.insert(name.clone(), norm);
                }

                let decl_arr_cap = ty
                    .as_deref()
                    .and_then(|t| parse_stack_array_decl(t, self.index));

                let val = if let Some(expr) = init {
                    let v = self.eval_expr_with_assign(expr, target_lid);
                    if let HirTarget::Ident(name) = target {
                        self.propagate_expr_type_to_var(name, expr);
                        if let Some(orig) = self.expr_local_id(expr) {
                            self.local_origin.insert(name.clone(), orig);
                        } else if let Some(lid) = target_lid {
                            self.local_origin.insert(name.clone(), lid);
                        }
                    }
                    if let Some(cap) = decl_arr_cap {
                        let eb = ty
                            .as_deref()
                            .map(|t| elem_bytes_from_type(t, self.index.lang))
                            .unwrap_or(1);
                        let aid = self.alloc_id();
                        AbsVal::LocalAlloc {
                            alloc_id: aid,
                            kind: AllocKind::Stack,
                            cap: Some(cap),
                            param_cap: None,
                            elem_bytes: eb,
                        }
                    } else {
                        v
                    }
                } else if let Some(cap) = decl_arr_cap {
                    let eb = ty
                        .as_deref()
                        .map(|t| elem_bytes_from_type(t, self.index.lang))
                        .unwrap_or(1);
                    let aid = self.alloc_id();
                    if let (HirTarget::Ident(name), Some(lid)) = (target, target_lid) {
                        self.local_origin.insert(name.clone(), lid);
                    }
                    AbsVal::LocalAlloc {
                        alloc_id: aid,
                        kind: AllocKind::Stack,
                        cap: Some(cap),
                        param_cap: None,
                        elem_bytes: eb,
                    }
                } else {
                    if let (HirTarget::Ident(name), Some(lid)) = (target, target_lid) {
                        self.local_origin.insert(name.clone(), lid);
                    }
                    AbsVal::Unknown
                };

                self.bind_target(target, val, *span);
            }

            HirStmt::Assign {
                target,
                op,
                value,
                span,
            } => {
                self.handle_assign(target, *op, value, *span);
            }

            HirStmt::Expr { expr, .. } => {
                let _ = self.eval_expr(expr);
            }

            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                // Evaluate condition expressions first (may contain calls, derefs, divs).
                let _ = self.eval_expr(cond);

                if let Some(const_b) = eval_const_bool(cond, &self.env) {
                    if const_b {
                        self.walk_stmts(then_body);
                    } else {
                        self.walk_stmts(else_body);
                    }
                    return;
                }

                let saved_env = self.env.clone();
                let saved_guards = self.guards.clone();
                let saved_watches = self.active_watches.clone();
                let saved_origin = self.local_origin.clone();

                // Walk `then` branch under `cond == true`.
                extract_cond_guards(cond, true, &saved_env, &mut self.guards, 0);
                self.walk_stmts(then_body);
                let then_env = self.env.clone();
                let then_guards = self.guards.clone();
                let then_watches = self.active_watches.clone();
                let then_exits = stmt_list_always_exits(then_body);

                // Walk `else` branch under `cond == false`.
                self.env = saved_env.clone();
                self.guards = saved_guards.clone();
                self.active_watches = saved_watches.clone();
                self.local_origin = saved_origin.clone();
                extract_cond_guards(cond, false, &saved_env, &mut self.guards, 0);
                self.walk_stmts(else_body);
                let else_env = self.env.clone();
                let else_guards = self.guards.clone();
                let else_watches = self.active_watches.clone();
                let else_exits = stmt_list_always_exits(else_body);

                // Merge post-`if` state respecting dominating early exits!
                if then_exits && !else_exits {
                    // `else` path (or fallthrough with `!cond`) dominates the remainder!
                    self.env = else_env;
                    self.guards = else_guards;
                    self.active_watches = else_watches;
                } else if else_exits && !then_exits {
                    // `then` path (`cond == true`) dominates the remainder!
                    self.env = then_env;
                    self.guards = then_guards;
                    self.active_watches = then_watches;
                } else {
                    self.env = merge_envs(&then_env, &else_env);
                    self.guards = then_guards.intersect(&else_guards);
                    self.active_watches = merge_watches(&then_watches, &else_watches);
                }
            }

            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                let _ = self.eval_expr(scrutinee);
                let saved_env = self.env.clone();
                let saved_guards = self.guards.clone();
                let saved_watches = self.active_watches.clone();
                let mut merged_watches = saved_watches.clone();

                for arm in arms {
                    if !self.tick() {
                        break;
                    }
                    self.env = saved_env.clone();
                    self.guards = saved_guards.clone();
                    self.active_watches = saved_watches.clone();
                    self.walk_stmts(&arm.body);
                    merged_watches = merge_watches(&merged_watches, &self.active_watches);
                }
                if !default.is_empty() {
                    self.env = saved_env.clone();
                    self.guards = saved_guards.clone();
                    self.active_watches = saved_watches.clone();
                    self.walk_stmts(default);
                    merged_watches = merge_watches(&merged_watches, &self.active_watches);
                }
                self.env = saved_env;
                self.guards = saved_guards;
                self.active_watches = merged_watches;
            }

            HirStmt::Loop {
                init,
                cond,
                update,
                iter_expr,
                body,
                ..
            } => {
                if let Some(init_s) = init {
                    self.walk_stmt(init_s);
                }
                if let Some(ie) = iter_expr {
                    let _ = self.eval_expr(ie);
                }
                let pre_guards = self.guards.clone();
                let pre_env = self.env.clone();
                if let Some(c) = cond {
                    let _ = self.eval_expr(c);
                    extract_cond_guards(c, true, &pre_env, &mut self.guards, 0);
                }
                self.walk_stmts(body);
                if let Some(upd) = update {
                    self.walk_stmt(upd);
                }
                self.guards = pre_guards;
            }

            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                self.walk_stmts(body);
                for c in catches {
                    if !self.tick() {
                        break;
                    }
                    self.walk_stmts(&c.body);
                }
                self.walk_stmts(finally);
            }

            HirStmt::Return { value, .. } => {
                let eff = if let Some(expr) = value {
                    let v = self.eval_expr(expr);
                    match &v {
                        AbsVal::PriorCall { call_idx, .. } => {
                            self.returned_calls.push(*call_idx);
                        }
                        AbsVal::StrTemplate {
                            source: TemplateSource::Local(lid),
                            ..
                        } => {
                            if let Some(cids) = self.active_watches.get(lid)
                                && let Some(&last_cid) = cids.last()
                            {
                                self.returned_calls.push(last_cid);
                            }
                        }
                        _ => {}
                    }
                    abs_val_to_ret_effect(&v)
                } else {
                    RetEffect::Unknown
                };
                self.returns.push(eff);
            }

            HirStmt::Throw { value, .. } => {
                if let Some(expr) = value {
                    let _ = self.eval_expr(expr);
                }
            }

            HirStmt::Block { stmts, .. } => {
                self.walk_stmts(stmts);
            }

            HirStmt::Break { .. } | HirStmt::Continue { .. } | HirStmt::LocalFn(_) => {}
        }
    }

    fn handle_assign(&mut self, target: &HirTarget, op: AssignOp, value: &HirExpr, span: Span) {
        match target {
            HirTarget::Ident(name) => {
                // In `ironoak-hir`, `*p = rhs` lowers to `Assign { target: Ident("p"), .. }`.
                // Distinguish dereference-write (`*p = rhs`) from variable reassignment (`p = rhs`)
                // using the exact source slice at `span`!
                if op == AssignOp::Assign && is_deref_assign_in_source(self.source, span) {
                    let rhs = self.eval_expr(value);
                    let cur = self.env.get(name).cloned().unwrap_or(AbsVal::Unknown);
                    if let Some(pidx) = cur.as_param() {
                        if !self.guards.is_non_null(Some(name.as_str()), Some(pidx)) {
                            self.push_param_effect(ParamEffect::UncheckedDeref {
                                param: pidx,
                                span: (span.start, span.end),
                            });
                        }
                        if let Some(out_eff) = abs_val_to_out_param_effect(&rhs) {
                            self.push_param_effect(ParamEffect::MutatesOut {
                                param: pidx,
                                effect: out_eff,
                                span: (span.start, span.end),
                            });
                        }
                    } else if let Some(lid) = self
                        .local_origin
                        .get(name)
                        .copied()
                        .or_else(|| self.local_ids.get(name).copied())
                        && !self.guards.is_non_null(Some(name.as_str()), None)
                    {
                        self.record_post_deref(lid, span);
                    }
                    return;
                }

                // Regular variable assignment `name = value` (or compound `name op= value`).
                let lid = self.intern_local(name);
                let rhs = if op == AssignOp::Assign {
                    self.eval_expr_with_assign(value, Some(lid))
                } else {
                    let r = self.eval_expr(value);
                    if matches!(op, AssignOp::DivAssign | AssignOp::ModAssign) {
                        self.check_divisor(value, &r, span);
                    }
                    r
                };

                // Check for out/ref parameter direct assignment (`out x = ...` / `&$x = ...`).
                if op == AssignOp::Assign
                    && let Some(&pidx) = self.param_names.get(name)
                    && self.is_ref_or_out_param(pidx)
                    && let Some(out_eff) = abs_val_to_out_param_effect(&rhs)
                {
                    self.push_param_effect(ParamEffect::MutatesOut {
                        param: pidx,
                        effect: out_eff,
                        span: (span.start, span.end),
                    });
                }

                // Reassignment invalidates dominating guards and earlier post-call watches on `name`.
                let old_param = self.env.get(name).and_then(AbsVal::as_param);
                self.guards.invalidate_var(name, old_param);
                if op == AssignOp::Assign && !matches!(rhs, AbsVal::PriorCall { .. }) {
                    self.stop_watching_local(lid);
                }

                let new_val = if op == AssignOp::Assign {
                    self.propagate_expr_type_to_var(name, value);
                    if let Some(orig) = self.expr_local_id(value) {
                        self.local_origin.insert(name.clone(), orig);
                    } else {
                        self.local_origin.insert(name.clone(), lid);
                    }
                    rhs
                } else {
                    let cur = self.env.get(name).cloned().unwrap_or(AbsVal::Unknown);
                    let bin_op = match op {
                        AssignOp::AddAssign => BinOp::Add,
                        AssignOp::SubAssign => BinOp::Sub,
                        AssignOp::MulAssign => BinOp::Mul,
                        AssignOp::DivAssign => BinOp::Div,
                        AssignOp::ModAssign => BinOp::Mod,
                        AssignOp::ConcatAssign => BinOp::Concat,
                        _ => BinOp::Add,
                    };
                    self.combine_binary(bin_op, &cur, None, &rhs, None)
                };
                self.env.insert(name.clone(), new_val);
            }

            HirTarget::Field { base, .. } => {
                let bv = self.eval_expr(base);
                let _ = self.eval_expr(value);
                if self.is_field_deref(base, &bv, span) {
                    self.check_deref_value(base, &bv, span);
                }
            }

            HirTarget::Index { base, index } => {
                let bv = self.eval_expr(base);
                let iv = self.eval_expr(index);
                let _ = self.eval_expr(value);
                self.check_index_access(base, &bv, index, &iv, true, span);
            }

            HirTarget::Destructure(items) => {
                let _ = self.eval_expr(value);
                for item in items {
                    if let HirTarget::Ident(n) = item {
                        let lid = self.intern_local(n);
                        self.stop_watching_local(lid);
                        self.env.insert(n.clone(), AbsVal::Unknown);
                    }
                }
            }

            HirTarget::Wildcard => {
                let _ = self.eval_expr(value);
            }
        }
    }

    fn bind_target(&mut self, target: &HirTarget, val: AbsVal, _span: Span) {
        match target {
            HirTarget::Ident(name) => {
                let _ = self.intern_local(name);
                self.env.insert(name.clone(), val);
            }
            HirTarget::Destructure(items) => {
                for item in items {
                    self.bind_target(item, AbsVal::Unknown, _span);
                }
            }
            _ => {}
        }
    }

    fn eval_expr(&mut self, expr: &HirExpr) -> AbsVal {
        self.eval_expr_with_assign(expr, None)
    }

    fn eval_expr_with_assign(&mut self, expr: &HirExpr, assign_to_local: Option<u32>) -> AbsVal {
        if self.expr_depth >= MAX_SUM_EXPR_DEPTH || !self.tick() {
            return AbsVal::Unknown;
        }
        self.expr_depth += 1;
        let res = self.eval_expr_inner(expr, assign_to_local);
        self.expr_depth -= 1;
        res
    }

    fn eval_expr_inner(&mut self, expr: &HirExpr, assign_to_local: Option<u32>) -> AbsVal {
        match expr {
            HirExpr::Lit { value, .. } => match value {
                HirLiteral::Int(n) => AbsVal::ConstInt(i128::from(*n)),
                HirLiteral::Null => AbsVal::Null,
                HirLiteral::Str(s) => AbsVal::ConstStr(truncate_utf8(s, MAX_SUMMARY_STR_LEN)),
                HirLiteral::Bool(b) => AbsVal::ConstInt(i128::from(*b)),
                HirLiteral::Float(_) | HirLiteral::Regex { .. } => AbsVal::Unknown,
            },

            HirExpr::Ident { name, .. } => {
                let resolved = self.index.resolve_define(name);
                if matches!(resolved, "NULL" | "nullptr" | "None" | "null" | "nil") {
                    return AbsVal::Null;
                }
                if is_source_ident_or_base(self.index.lang, resolved) {
                    return AbsVal::TaintedStr;
                }
                if let Some(v) = self.env.get(resolved) {
                    return v.clone();
                }
                if let Some(cv) = self.index.immutable_globals.get(resolved) {
                    return cval_to_abs(cv);
                }
                AbsVal::Unknown
            }

            HirExpr::Cast { expr: inner, .. } => self.eval_expr_with_assign(inner, assign_to_local),

            HirExpr::Unary { op, operand, .. } => {
                let v = self.eval_expr(operand);
                match op {
                    UnaryOp::Neg => match v {
                        AbsVal::ConstInt(n) => n
                            .checked_neg()
                            .map(AbsVal::ConstInt)
                            .unwrap_or(AbsVal::Unknown),
                        _ => AbsVal::Unknown,
                    },
                    UnaryOp::Plus => v,
                    UnaryOp::Not | UnaryOp::BitNot => AbsVal::Unknown,
                }
            }

            HirExpr::Binary {
                op,
                left,
                right,
                span,
            } => {
                if *op == BinOp::And {
                    let _ = self.eval_expr(left);
                    let saved_guards = self.guards.clone();
                    extract_cond_guards(left, true, &self.env, &mut self.guards, 0);
                    let _ = self.eval_expr(right);
                    self.guards = saved_guards;
                    return AbsVal::Unknown;
                }
                if *op == BinOp::Or {
                    let _ = self.eval_expr(left);
                    let saved_guards = self.guards.clone();
                    extract_cond_guards(left, false, &self.env, &mut self.guards, 0);
                    let _ = self.eval_expr(right);
                    self.guards = saved_guards;
                    return AbsVal::Unknown;
                }
                let lv = self.eval_expr(left);
                let rv = self.eval_expr(right);
                if matches!(op, BinOp::Div | BinOp::Mod) {
                    self.check_divisor(right, &rv, *span);
                }
                let l_lid = self.expr_local_id(left);
                let r_lid = self.expr_local_id(right);
                self.combine_binary(*op, &lv, l_lid, &rv, r_lid)
            }

            HirExpr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => {
                let _ = self.eval_expr(cond);
                if let Some(const_b) = eval_const_bool(cond, &self.env) {
                    return if const_b {
                        self.eval_expr_with_assign(then_expr, assign_to_local)
                    } else {
                        self.eval_expr_with_assign(else_expr, assign_to_local)
                    };
                }
                let saved_guards = self.guards.clone();
                extract_cond_guards(cond, true, &self.env, &mut self.guards, 0);
                let tv = self.eval_expr_with_assign(then_expr, assign_to_local);
                self.guards = saved_guards.clone();
                extract_cond_guards(cond, false, &self.env, &mut self.guards, 0);
                let ev = self.eval_expr_with_assign(else_expr, assign_to_local);
                self.guards = saved_guards;
                merge_abs_vals(&tv, &ev)
            }

            HirExpr::Deref { expr: inner, span } => {
                let iv = self.eval_expr(inner);
                self.check_deref_value(inner, &iv, *span);
                AbsVal::Unknown
            }

            HirExpr::AddressOf { expr: inner, .. } => {
                if let HirExpr::Ident { name, .. } = inner.as_ref() {
                    let lid = self.intern_local(name);
                    AbsVal::AddrOf {
                        local_id: lid,
                        var_name: name.clone(),
                    }
                } else {
                    let _ = self.eval_expr(inner);
                    AbsVal::Unknown
                }
            }

            HirExpr::Field {
                base,
                field,
                optional,
                span,
            } => {
                if let HirExpr::Ident { name: bname, .. } = base.as_ref() {
                    if let Some(cv) = eval_well_known_static_field(bname, field) {
                        return cval_to_abs(&cv);
                    }
                    let qualified = format!("{bname}.{field}");
                    if is_source_ident_or_base(self.index.lang, &qualified)
                        || is_source_field(bname, field)
                    {
                        return AbsVal::TaintedStr;
                    }
                }
                let bv = self.eval_expr(base);
                if !optional && self.is_field_deref(base, &bv, *span) {
                    self.check_deref_value(base, &bv, *span);
                }
                if bv.is_tainted() || is_source_field("", field) {
                    return AbsVal::TaintedStr;
                }
                AbsVal::Unknown
            }

            HirExpr::Index {
                base, index, span, ..
            } => {
                if let HirExpr::Ident { name, .. } = base.as_ref()
                    && is_source_ident_or_base(self.index.lang, name)
                {
                    return AbsVal::TaintedStr;
                }
                let bv = self.eval_expr(base);
                let iv = self.eval_expr(index);
                self.check_index_access(base, &bv, index, &iv, false, *span);
                if bv.is_tainted() {
                    return AbsVal::TaintedStr;
                }
                AbsVal::Unknown
            }

            HirExpr::Template { parts, .. } => {
                let mut cur = AbsVal::ConstStr(String::new());
                for part in parts {
                    match part {
                        HirTemplatePart::Literal(lit) => {
                            let rhs = AbsVal::ConstStr(truncate_utf8(lit, MAX_SUMMARY_STR_LEN));
                            cur = self.combine_binary(BinOp::Concat, &cur, None, &rhs, None);
                        }
                        HirTemplatePart::Expr(e) => {
                            let ev = self.eval_expr(e);
                            let e_lid = self.expr_local_id(e);
                            cur = self.combine_binary(BinOp::Concat, &cur, None, &ev, e_lid);
                        }
                    }
                }
                cur
            }

            HirExpr::Call {
                callee,
                args,
                is_new,
                span,
                ..
            } => self.eval_call_expr(callee, args, *is_new, *span, assign_to_local),

            HirExpr::List { elements, .. } => {
                for e in elements {
                    let _ = self.eval_expr(e);
                }
                AbsVal::Unknown
            }

            HirExpr::Map { entries, .. } => {
                for (k, v) in entries {
                    if let Some(ke) = k {
                        let _ = self.eval_expr(ke);
                    }
                    let _ = self.eval_expr(v);
                }
                AbsVal::Unknown
            }

            HirExpr::AssignExpr {
                target,
                op,
                value,
                span,
            } => {
                self.handle_assign(target, *op, value, *span);
                if let HirTarget::Ident(name) = target {
                    self.env.get(name).cloned().unwrap_or(AbsVal::Unknown)
                } else {
                    AbsVal::Unknown
                }
            }

            HirExpr::Closure { .. } | HirExpr::Raw { .. } => AbsVal::Unknown,
        }
    }

    fn eval_call_expr(
        &mut self,
        callee: &HirExpr,
        args: &[HirArg],
        is_new: bool,
        span: Span,
        assign_to_local: Option<u32>,
    ) -> AbsVal {
        // Unwrap `new ClassName()` when HIR lowers `(new ClassName)()` as Call(Call(is_new=true)).
        let (eff_callee, eff_is_new) = match callee {
            HirExpr::Call {
                callee: inner,
                is_new: true,
                ..
            } => (inner.as_ref(), true),
            _ => (callee, is_new),
        };
        let (raw_full, raw_method, recv_expr) = extract_callee_info(eff_callee);
        let resolved_method = self.index.resolve_define(&raw_method).to_string();
        let resolved_full = if resolved_method != raw_method && !raw_full.contains('.') {
            resolved_method.clone()
        } else {
            raw_full
        };
        let mlow = resolved_method.to_ascii_lowercase();

        // 0. `sizeof(T)`
        if mlow == "sizeof" {
            if let Some(a0) = args.first() {
                let key = canonical_expr_key(&a0.value);
                if let Some(sz) = exact_primitive_sizeof(&key, self.index.lang) {
                    return AbsVal::ConstInt(sz);
                }
            }
            return AbsVal::Unknown;
        }

        // 0b. Assertions establish dominating guards (`assert(p != NULL)`).
        if matches!(mlow.as_str(), "assert" | "require" | "debug_assert") {
            if let Some(a0) = args.first() {
                let _ = self.eval_expr(&a0.value);
                extract_cond_guards(&a0.value, true, &self.env, &mut self.guards, 0);
            }
            return AbsVal::Unknown;
        }

        // 1. Allocations (`malloc`, `calloc`, `realloc`, `alloca`, `new`)
        if eff_is_new
            || matches!(
                mlow.as_str(),
                "malloc" | "calloc" | "alloca" | "_alloca" | "realloc"
            )
        {
            return self.eval_alloc_call(&resolved_full, &mlow, args, eff_is_new);
        }

        // 2. Deallocations (`free`, `delete`, `delete[]`)
        if matches!(mlow.as_str(), "free" | "delete" | "delete[]") {
            let kind = match mlow.as_str() {
                "free" => AllocKind::Malloc,
                "delete" => AllocKind::NewScalar,
                _ => AllocKind::NewArray,
            };
            if let Some(a0) = args.first() {
                let v = self.eval_expr(&a0.value);
                if let Some(pidx) = v.as_param() {
                    self.push_param_effect(ParamEffect::Frees {
                        param: pidx,
                        kind,
                        span: (span.start, span.end),
                    });
                } else if let Some(lid) = self.expr_local_id(&a0.value) {
                    self.record_post_free(lid, kind, span);
                }
            }
            return AbsVal::Null;
        }

        // Evaluate receiver and arguments once.
        let recv_val = recv_expr.map(|r| self.eval_expr(r));
        let arg_vals: Vec<AbsVal> = args.iter().map(|a| self.eval_expr(&a.value)).collect();

        // 3. Sink boundary (`lookup_sink_spec`)
        if let Some(sink_spec) = lookup_sink_spec(
            self.index.lang,
            &resolved_full,
            &resolved_method,
            args.len(),
        ) {
            self.saw_sink_call = true;
            let is_param_bound = sink_spec.allow_param_bind_second_arg
                && arg_vals.len() >= 2
                && arg_vals.first().is_some_and(|a0| !a0.is_tainted());
            if !is_param_bound && let Some(sarg) = arg_vals.get(sink_spec.arg_index) {
                match sarg {
                    AbsVal::StrTemplate {
                        source: TemplateSource::Local(lid),
                        prefix,
                        suffix,
                    } => {
                        self.record_post_sink(*lid, sink_spec.grammar, prefix, suffix, span);
                    }
                    AbsVal::PriorCall { .. } => {
                        if let Some(arg_expr) = args.get(sink_spec.arg_index)
                            && let Some(lid) = self.expr_local_id(&arg_expr.value)
                        {
                            self.record_post_sink(lid, sink_spec.grammar, "", "", span);
                        }
                    }
                    _ => {
                        if let Some(arg_expr) = args.get(sink_spec.arg_index)
                            && let Some(lid) = self.expr_local_id(&arg_expr.value)
                            && self.active_watches.contains_key(&lid)
                        {
                            self.record_post_sink(lid, sink_spec.grammar, "", "", span);
                        }
                    }
                }
            }
            if is_external_source_call(self.index.lang, &resolved_full, &resolved_method).is_some()
            {
                return AbsVal::TaintedStr;
            }
            return AbsVal::Unknown;
        }

        // 4. External input producers (`getenv`, `$_GET`, `getParameter`, `fgets`, `recv`, etc.)
        if let Some(src_kind) =
            is_external_source_call(self.index.lang, &resolved_full, &resolved_method)
        {
            if src_kind == "c-io-input" || matches!(mlow.as_str(), "fgets" | "fgetws" | "gets") {
                let buf_arg_idx = match mlow.as_str() {
                    "fgets" | "fgetws" | "gets" => Some(0),
                    "recv" | "recvfrom" | "read" => Some(1),
                    "scanf" | "wscanf" => Some(1),
                    "fscanf" | "sscanf" | "fwscanf" => Some(2),
                    _ => None,
                };
                if let Some(idx) = buf_arg_idx
                    && let Some(arg) = arg_vals.get(idx)
                {
                    if let Some(pidx) = arg.as_param() {
                        self.push_param_effect(ParamEffect::MutatesOut {
                            param: pidx,
                            effect: OutParamEffect::WritesTainted,
                            span: (span.start, span.end),
                        });
                    } else if let AbsVal::AddrOf { var_name, .. } = arg {
                        self.env.insert(var_name.clone(), AbsVal::TaintedInt);
                    }
                }
            }
            if matches!(mlow.as_str(), "rand" | "random" | "nextint") {
                return AbsVal::TaintedInt;
            }
            return AbsVal::TaintedStr;
        }

        // 5. Numeric parsers (`atoi`, `Integer.parseInt`, `intval`, etc.)
        if numeric_parse_target(&resolved_full, &resolved_method).is_some() {
            if let Some(a0) = arg_vals.first() {
                if a0.is_tainted() {
                    return AbsVal::TaintedInt;
                }
                if let AbsVal::ConstStr(s) = a0
                    && let Ok(n) = s.trim().parse::<i128>()
                {
                    return AbsVal::ConstInt(n);
                }
            }
            return AbsVal::Unknown;
        }

        // 6. C buffer write / formatting primitives (`strcpy`, `strcat`, `memcpy`, `sprintf`, `snprintf`)
        if matches!(
            mlow.as_str(),
            "strcpy"
                | "strncpy"
                | "strcat"
                | "strncat"
                | "memcpy"
                | "memmove"
                | "wcscpy"
                | "wcsncpy"
                | "wcscat"
        ) {
            if let (Some(dst), Some(src)) = (arg_vals.first(), arg_vals.get(1))
                && let Some(pidx) = dst.as_param()
            {
                let eff = if src.is_tainted() {
                    Some(OutParamEffect::WritesTainted)
                } else if matches!(src, AbsVal::ConstStr(_)) {
                    Some(OutParamEffect::WritesCleanConst)
                } else {
                    None
                };
                if let Some(effect) = eff {
                    self.push_param_effect(ParamEffect::MutatesOut {
                        param: pidx,
                        effect,
                        span: (span.start, span.end),
                    });
                }
            }
            return AbsVal::Unknown;
        }

        if matches!(mlow.as_str(), "sprintf" | "snprintf" | "format") {
            // Track `sprintf(fmt, x)` (PHP) / `format(fmt, x)` template propagation for post-call sinks!
            if mlow == "sprintf"
                && matches!(self.index.lang, "php" | "php_only")
                && let Some(AbsVal::ConstStr(fmt)) = arg_vals.first()
                && let Some(arg1) = arg_vals.get(1)
                && let Some((pref, suff)) = split_first_fmt_spec(fmt)
            {
                if let Some(pidx) = arg1.as_param() {
                    return AbsVal::StrTemplate {
                        source: TemplateSource::Param(pidx),
                        prefix: truncate_utf8(pref, MAX_SUMMARY_STR_LEN),
                        suffix: truncate_utf8(suff, MAX_SUMMARY_STR_LEN),
                    };
                }
                if let Some(lid) = args.get(1).and_then(|a| self.expr_local_id(&a.value))
                    && matches!(arg1, AbsVal::PriorCall { .. })
                {
                    return AbsVal::StrTemplate {
                        source: TemplateSource::Local(lid),
                        prefix: truncate_utf8(pref, MAX_SUMMARY_STR_LEN),
                        suffix: truncate_utf8(suff, MAX_SUMMARY_STR_LEN),
                    };
                }
                if arg1.is_tainted() {
                    return AbsVal::StrTemplate {
                        source: TemplateSource::Tainted,
                        prefix: truncate_utf8(pref, MAX_SUMMARY_STR_LEN),
                        suffix: truncate_utf8(suff, MAX_SUMMARY_STR_LEN),
                    };
                }
            }
            return AbsVal::Unknown;
        }

        // 7. Skip remaining well-known stdlib/builtin helpers (not cross-file user calls).
        if is_stdlib_or_builtin_call(&resolved_full, &mlow, recv_expr.is_some()) {
            // Propagate taint conservatively through string formatting methods like `str.trim()`
            if recv_val.as_ref().is_some_and(AbsVal::is_tainted)
                || arg_vals.iter().any(AbsVal::is_tainted)
            {
                return AbsVal::TaintedStr;
            }
            return AbsVal::Unknown;
        }

        // 8. Record outgoing user/cross-file call site!
        if resolved_method.is_empty() || self.calls.len() >= MAX_CALLS_PER_FN {
            return AbsVal::Unknown;
        }
        let call_idx = self.calls.len() as u16;
        let receiver_type = self.resolve_receiver_type(recv_expr);

        // Track if this call targets another function/method defined in this same file.
        if !self.saw_internal_call && self.index.has_local_callable(&mlow) {
            self.saw_internal_call = true;
        }

        let mut call_args = Vec::with_capacity(args.len());
        let mut arg_locals = Vec::with_capacity(args.len());
        let mut arg_watched_locals: Vec<u32> = Vec::new();
        let mut first_tainted_arg: Option<u8> = None;

        for (i, (arg_ast, abs_v)) in args.iter().zip(arg_vals.iter()).enumerate() {
            let arg_lid = self.expr_local_id(&arg_ast.value).or(match abs_v {
                AbsVal::AddrOf { local_id, .. } => Some(*local_id),
                _ => None,
            });
            if let Some(lid) = arg_lid {
                arg_watched_locals.push(lid);
            }
            if let AbsVal::AddrOf { local_id, .. } = abs_v {
                self.out_ref_locals.insert(*local_id);
            }
            if first_tainted_arg.is_none() && abs_v.is_tainted() && i <= u8::MAX as usize {
                first_tainted_arg = Some(i as u8);
            }
            arg_locals.push(arg_lid);
            call_args.push(self.abs_val_to_call_arg(abs_v, arg_lid));
        }

        self.calls.push(VmCallSite {
            call_idx,
            callee_full: resolved_full,
            callee_method: resolved_method,
            receiver_type,
            args: call_args,
            arg_locals,
            assigned_local: assign_to_local,
            post_deref_locals: Vec::new(),
            post_div_locals: Vec::new(),
            post_local_free_locals: Vec::new(),
            post_local_sinks: Vec::new(),
            span: (span.start, span.end),
        });

        if let Some(lid) = assign_to_local {
            self.watch_local_for_call(lid, call_idx);
        }
        for lid in arg_watched_locals {
            self.watch_local_for_call(lid, call_idx);
        }

        AbsVal::PriorCall {
            call_idx,
            tainted_arg_pos: first_tainted_arg,
        }
    }

    fn eval_alloc_call(&mut self, full: &str, mlow: &str, args: &[HirArg], is_new: bool) -> AbsVal {
        let arg_vals: Vec<AbsVal> = args.iter().map(|a| self.eval_expr(&a.value)).collect();
        let aid = self.alloc_id();

        match mlow {
            "malloc" => {
                let eb_hint = args
                    .first()
                    .and_then(|a| extract_sizeof_factor(&a.value, self.index.lang))
                    .unwrap_or(1)
                    .max(1);
                let (cap, param_cap, elem_bytes) = match arg_vals.first() {
                    Some(AbsVal::ConstInt(bytes)) => {
                        let c = if eb_hint > 1 {
                            bytes.checked_div(eb_hint)
                        } else {
                            Some(*bytes)
                        };
                        (c, None, eb_hint)
                    }
                    Some(AbsVal::ParamScaled { param, elem_bytes }) => {
                        (None, Some(*param), (*elem_bytes).max(1))
                    }
                    Some(AbsVal::Param(p)) => (None, Some(*p), eb_hint),
                    _ => (None, None, eb_hint),
                };
                AbsVal::LocalAlloc {
                    alloc_id: aid,
                    kind: AllocKind::Malloc,
                    cap,
                    param_cap,
                    elem_bytes,
                }
            }
            "calloc" => {
                let elem_bytes = match arg_vals.get(1) {
                    Some(AbsVal::ConstInt(eb)) if *eb > 0 => *eb,
                    _ => args
                        .get(1)
                        .and_then(|a| extract_sizeof_factor(&a.value, self.index.lang))
                        .unwrap_or(1)
                        .max(1),
                };
                let (cap, param_cap) = match arg_vals.first() {
                    Some(AbsVal::ConstInt(n)) => (Some(*n), None),
                    Some(AbsVal::Param(p)) => (None, Some(*p)),
                    _ => (None, None),
                };
                AbsVal::LocalAlloc {
                    alloc_id: aid,
                    kind: AllocKind::Malloc,
                    cap,
                    param_cap,
                    elem_bytes,
                }
            }
            "realloc" => {
                let eb_hint = args
                    .get(1)
                    .and_then(|a| extract_sizeof_factor(&a.value, self.index.lang))
                    .unwrap_or(1)
                    .max(1);
                let (cap, param_cap, elem_bytes) = match arg_vals.get(1) {
                    Some(AbsVal::ConstInt(bytes)) => {
                        let c = if eb_hint > 1 {
                            bytes.checked_div(eb_hint)
                        } else {
                            Some(*bytes)
                        };
                        (c, None, eb_hint)
                    }
                    Some(AbsVal::ParamScaled { param, elem_bytes }) => {
                        (None, Some(*param), (*elem_bytes).max(1))
                    }
                    Some(AbsVal::Param(p)) => (None, Some(*p), eb_hint),
                    _ => (None, None, eb_hint),
                };
                AbsVal::LocalAlloc {
                    alloc_id: aid,
                    kind: AllocKind::Malloc,
                    cap,
                    param_cap,
                    elem_bytes,
                }
            }
            "alloca" | "_alloca" => {
                let eb_hint = args
                    .first()
                    .and_then(|a| extract_sizeof_factor(&a.value, self.index.lang))
                    .unwrap_or(1)
                    .max(1);
                let (cap, param_cap, elem_bytes) = match arg_vals.first() {
                    Some(AbsVal::ConstInt(bytes)) => {
                        let c = if eb_hint > 1 {
                            bytes.checked_div(eb_hint)
                        } else {
                            Some(*bytes)
                        };
                        (c, None, eb_hint)
                    }
                    Some(AbsVal::ParamScaled { param, elem_bytes }) => {
                        (None, Some(*param), (*elem_bytes).max(1))
                    }
                    Some(AbsVal::Param(p)) => (None, Some(*p), eb_hint),
                    _ => (None, None, eb_hint),
                };
                AbsVal::LocalAlloc {
                    alloc_id: aid,
                    kind: AllocKind::Alloca,
                    cap,
                    param_cap,
                    elem_bytes,
                }
            }
            _ => {
                // `new T[N]` or `new ClassName(...)`
                let is_arr = full.contains('[') || (is_new && !arg_vals.is_empty());
                let kind = if matches!(self.index.lang, "java" | "csharp") {
                    AllocKind::Managed
                } else if is_arr {
                    AllocKind::NewArray
                } else {
                    AllocKind::NewScalar
                };
                let (cap, param_cap) = match arg_vals.first() {
                    Some(AbsVal::ConstInt(n)) => (Some(*n), None),
                    Some(AbsVal::Param(p)) => (None, Some(*p)),
                    _ => (Some(1), None),
                };
                let elem_bytes = elem_bytes_from_type(full, self.index.lang).max(1);
                AbsVal::LocalAlloc {
                    alloc_id: aid,
                    kind,
                    cap,
                    param_cap,
                    elem_bytes,
                }
            }
        }
    }

    fn combine_binary(
        &self,
        op: BinOp,
        lv: &AbsVal,
        l_lid: Option<u32>,
        rv: &AbsVal,
        r_lid: Option<u32>,
    ) -> AbsVal {
        match op {
            BinOp::Add | BinOp::Concat => {
                if op == BinOp::Add
                    && let (AbsVal::ConstInt(a), AbsVal::ConstInt(b)) = (lv, rv)
                {
                    return a
                        .checked_add(*b)
                        .map(AbsVal::ConstInt)
                        .unwrap_or(AbsVal::Unknown);
                }
                match (lv, rv) {
                    (AbsVal::ConstStr(a), AbsVal::ConstStr(b)) => {
                        AbsVal::ConstStr(concat_bounded(a, b))
                    }
                    (AbsVal::ConstStr(pref), AbsVal::Param(p)) => AbsVal::StrTemplate {
                        source: TemplateSource::Param(*p),
                        prefix: pref.clone(),
                        suffix: String::new(),
                    },
                    (AbsVal::Param(p), AbsVal::ConstStr(suff)) => AbsVal::StrTemplate {
                        source: TemplateSource::Param(*p),
                        prefix: String::new(),
                        suffix: suff.clone(),
                    },
                    (
                        AbsVal::StrTemplate {
                            source,
                            prefix,
                            suffix,
                        },
                        AbsVal::ConstStr(more),
                    ) => AbsVal::StrTemplate {
                        source: source.clone(),
                        prefix: prefix.clone(),
                        suffix: concat_bounded(suffix, more),
                    },
                    (
                        AbsVal::ConstStr(more),
                        AbsVal::StrTemplate {
                            source,
                            prefix,
                            suffix,
                        },
                    ) => AbsVal::StrTemplate {
                        source: source.clone(),
                        prefix: concat_bounded(more, prefix),
                        suffix: suffix.clone(),
                    },
                    (AbsVal::ConstStr(pref), AbsVal::PriorCall { .. }) if r_lid.is_some() => {
                        AbsVal::StrTemplate {
                            source: TemplateSource::Local(r_lid.unwrap()),
                            prefix: pref.clone(),
                            suffix: String::new(),
                        }
                    }
                    (AbsVal::PriorCall { .. }, AbsVal::ConstStr(suff)) if l_lid.is_some() => {
                        AbsVal::StrTemplate {
                            source: TemplateSource::Local(l_lid.unwrap()),
                            prefix: String::new(),
                            suffix: suff.clone(),
                        }
                    }
                    (AbsVal::ConstStr(pref), AbsVal::TaintedStr) => AbsVal::StrTemplate {
                        source: TemplateSource::Tainted,
                        prefix: pref.clone(),
                        suffix: String::new(),
                    },
                    (AbsVal::TaintedStr, AbsVal::ConstStr(suff)) => AbsVal::StrTemplate {
                        source: TemplateSource::Tainted,
                        prefix: String::new(),
                        suffix: suff.clone(),
                    },
                    _ => {
                        if lv.is_tainted() || rv.is_tainted() {
                            AbsVal::TaintedStr
                        } else {
                            AbsVal::Unknown
                        }
                    }
                }
            }
            BinOp::Sub => match (lv, rv) {
                (AbsVal::ConstInt(a), AbsVal::ConstInt(b)) => a
                    .checked_sub(*b)
                    .map(AbsVal::ConstInt)
                    .unwrap_or(AbsVal::Unknown),
                _ => AbsVal::Unknown,
            },
            BinOp::Mul => match (lv, rv) {
                (AbsVal::ConstInt(a), AbsVal::ConstInt(b)) => a
                    .checked_mul(*b)
                    .map(AbsVal::ConstInt)
                    .unwrap_or(AbsVal::Unknown),
                (AbsVal::Param(p), AbsVal::ConstInt(k))
                | (AbsVal::ConstInt(k), AbsVal::Param(p))
                    if *k > 0 =>
                {
                    AbsVal::ParamScaled {
                        param: *p,
                        elem_bytes: *k,
                    }
                }
                _ => AbsVal::Unknown,
            },
            BinOp::Div => match (lv, rv) {
                (AbsVal::ConstInt(a), AbsVal::ConstInt(b)) if *b != 0 => a
                    .checked_div(*b)
                    .map(AbsVal::ConstInt)
                    .unwrap_or(AbsVal::Unknown),
                _ => AbsVal::Unknown,
            },
            BinOp::Mod => match (lv, rv) {
                (AbsVal::ConstInt(a), AbsVal::ConstInt(b)) if *b != 0 => a
                    .checked_rem(*b)
                    .map(AbsVal::ConstInt)
                    .unwrap_or(AbsVal::Unknown),
                _ => AbsVal::Unknown,
            },
            _ => AbsVal::Unknown,
        }
    }

    fn check_deref_value(&mut self, expr: &HirExpr, val: &AbsVal, span: Span) {
        let var_name = self.expr_var_name(expr);
        if let Some(pidx) = val.as_param() {
            if !self.guards.is_non_null(var_name, Some(pidx)) {
                self.push_param_effect(ParamEffect::UncheckedDeref {
                    param: pidx,
                    span: (span.start, span.end),
                });
            }
        } else if let Some(lid) = self.expr_local_id(expr)
            && !self.guards.is_non_null(var_name, None)
        {
            self.record_post_deref(lid, span);
        }
    }

    fn check_divisor(&mut self, expr: &HirExpr, val: &AbsVal, span: Span) {
        let var_name = self.expr_var_name(expr);
        if let Some(pidx) = val.as_param() {
            if !self.guards.is_non_zero(var_name, Some(pidx)) {
                self.push_param_effect(ParamEffect::UncheckedDiv {
                    param: pidx,
                    span: (span.start, span.end),
                });
            }
        } else if let Some(lid) = self.expr_local_id(expr)
            && !self.guards.is_non_zero(var_name, None)
        {
            self.record_post_div(lid, span);
        }
    }

    fn check_index_access(
        &mut self,
        _base_expr: &HirExpr,
        bv: &AbsVal,
        idx_expr: &HirExpr,
        iv: &AbsVal,
        is_write: bool,
        span: Span,
    ) {
        match (bv, iv) {
            (AbsVal::Param(pidx), AbsVal::ConstInt(k)) => {
                if !self.guards.is_const_index_guarded(*k) {
                    self.push_param_effect(ParamEffect::UncheckedIndex {
                        param: *pidx,
                        index: *k,
                        is_write,
                        span: (span.start, span.end),
                    });
                }
            }
            (
                AbsVal::LocalAlloc {
                    cap: Some(buf_cap), ..
                },
                AbsVal::Param(pidx),
            ) if *buf_cap > 0 => {
                let idx_var = self.expr_var_name(idx_expr);
                let guarded = self.guards.is_non_neg(idx_var, Some(*pidx))
                    && self
                        .guards
                        .has_upper_bound_le(idx_var, Some(*pidx), *buf_cap);
                if !guarded {
                    self.push_param_effect(ParamEffect::UncheckedLocalBufIndex {
                        param: *pidx,
                        buf_cap: *buf_cap,
                        is_write,
                        span: (span.start, span.end),
                    });
                }
            }
            _ => {}
        }
    }

    fn is_field_deref(&self, base: &HirExpr, bv: &AbsVal, span: Span) -> bool {
        if matches!(self.index.lang, "c" | "cpp") {
            // Arrow `p->field` is always a pointer deref; `s.field` is only a deref if `s` has pointer type.
            if let Some(slice) = self.source.get(base.span().end as usize..span.end as usize)
                && slice.contains("->")
            {
                return true;
            }
            if let Some(pidx) = bv.as_param() {
                return self
                    .param_raw_tys
                    .get(&pidx)
                    .is_some_and(|t| t.contains('*'));
            }
            return false;
        }
        if matches!(self.index.lang, "go" | "rust") {
            if let Some(pidx) = bv.as_param() {
                return self
                    .param_raw_tys
                    .get(&pidx)
                    .is_some_and(|t| t.contains('*'));
            }
            return false;
        }
        // Nullable reference languages (Java, C#, JS, TS, Python, PHP, Kotlin, Swift, Ruby):
        // `.field` on a non-static object variable dereferences the reference.
        !matches!(base, HirExpr::Ident { name, .. } if matches!(name.as_str(), "this" | "self" | "$this" | "super" | "cls"))
    }

    fn is_ref_or_out_param(&self, pidx: u8) -> bool {
        self.param_raw_tys.get(&pidx).is_some_and(|t| {
            let low = t.to_ascii_lowercase();
            low.contains("out ")
                || low.contains("ref ")
                || low.contains('&')
                || low.starts_with("out")
        })
    }

    fn propagate_expr_type_to_var(&mut self, var_name: &str, expr: &HirExpr) {
        match expr {
            HirExpr::Call { callee, is_new, .. } => {
                let (eff_callee, eff_is_new) = match callee.as_ref() {
                    HirExpr::Call {
                        callee: inner,
                        is_new: true,
                        ..
                    } => (inner.as_ref(), true),
                    other => (other, *is_new),
                };
                let (_, method, _) = extract_callee_info(eff_callee);
                if (eff_is_new
                    || method
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_ascii_uppercase()))
                    && let Some(norm) = normalize_type_name(&method)
                {
                    self.var_types.insert(var_name.to_string(), norm);
                }
            }
            HirExpr::Ident { name: rhs_name, .. } => {
                if let Some(ty) = self.var_types.get(rhs_name).cloned() {
                    self.var_types.insert(var_name.to_string(), ty);
                }
            }
            HirExpr::Cast {
                expr: inner, ty, ..
            } => {
                if let Some(norm) = normalize_type_name(ty) {
                    self.var_types.insert(var_name.to_string(), norm);
                } else {
                    self.propagate_expr_type_to_var(var_name, inner);
                }
            }
            _ => {}
        }
    }

    fn resolve_receiver_type(&self, recv_expr: Option<&HirExpr>) -> Option<String> {
        let recv = recv_expr?;
        match recv {
            HirExpr::Ident { name, .. } => {
                if matches!(name.as_str(), "this" | "self" | "$this" | "cls") {
                    return self.class_name.clone();
                }
                if let Some(ty) = self.var_types.get(name) {
                    return Some(ty.clone());
                }
                if let Some(ty) = self.field_types.get(name) {
                    return Some(ty.clone());
                }
                // Static class receiver (e.g. `Sanitizer.escapeId(...)` / `UserRepo::find(...)`).
                if name.chars().next().is_some_and(|c| c.is_ascii_uppercase()) {
                    return normalize_type_name(name);
                }
                None
            }
            HirExpr::Field { base, field, .. } => {
                if let HirExpr::Ident { name, .. } = base.as_ref()
                    && matches!(name.as_str(), "this" | "self" | "$this")
                    && let Some(ty) = self.field_types.get(field)
                {
                    return Some(ty.clone());
                }
                None
            }
            HirExpr::Call {
                callee,
                is_new: true,
                ..
            } => {
                let (_, method, _) = extract_callee_info(callee);
                normalize_type_name(&method)
            }
            _ => None,
        }
    }

    fn abs_val_to_call_arg(&self, val: &AbsVal, arg_lid: Option<u32>) -> CallArgVal {
        match val {
            AbsVal::Null => CallArgVal::Null,
            AbsVal::ConstInt(n) => CallArgVal::ConstInt(*n),
            AbsVal::ConstStr(s) => CallArgVal::ConstStr(s.clone()),
            AbsVal::TaintedStr
            | AbsVal::StrTemplate {
                source: TemplateSource::Tainted,
                ..
            } => CallArgVal::TaintedStr,
            AbsVal::TaintedInt => CallArgVal::TaintedInt,
            AbsVal::LocalAlloc {
                alloc_id,
                kind,
                cap,
                elem_bytes,
                ..
            } => CallArgVal::LocalAlloc {
                alloc_id: *alloc_id,
                kind: *kind,
                cap: cap.unwrap_or(-1),
                elem_bytes: *elem_bytes,
            },
            AbsVal::Param(p)
            | AbsVal::ParamScaled { param: p, .. }
            | AbsVal::StrTemplate {
                source: TemplateSource::Param(p),
                ..
            } => CallArgVal::CallerParam(*p),
            AbsVal::PriorCall {
                call_idx,
                tainted_arg_pos: Some(arg_pos),
            } => CallArgVal::PriorCallOnTainted {
                call_idx: *call_idx,
                arg_pos: *arg_pos,
            },
            AbsVal::PriorCall {
                call_idx,
                tainted_arg_pos: None,
            } => CallArgVal::PriorCallResult(*call_idx),
            AbsVal::AddrOf { local_id, .. } => CallArgVal::LocalVarRef(*local_id),
            AbsVal::StrTemplate {
                source: TemplateSource::Local(lid),
                ..
            } => {
                if let Some(cids) = self.active_watches.get(lid)
                    && let Some(&last_cid) = cids.last()
                {
                    CallArgVal::PriorCallResult(last_cid)
                } else {
                    CallArgVal::LocalVarRef(*lid)
                }
            }
            AbsVal::Unknown => {
                if let Some(lid) = arg_lid
                    && self.out_ref_locals.contains(&lid)
                {
                    CallArgVal::LocalVarRef(lid)
                } else {
                    CallArgVal::Unknown
                }
            }
        }
    }
}

// =============================================================================
// Function & Top-Level Summarization (Passes 1 + 2 + 3)
// =============================================================================

#[allow(clippy::too_many_arguments)]
fn summarize_fn(
    file_id: u32,
    index: &FileIndex<'_>,
    source: &str,
    host_lookup: Option<HostContextLookup<'_>>,
    func: &HirFn,
    class_name: Option<&str>,
    field_types: &HashMap<String, String>,
    file_has_sink: bool,
) -> VmFuncSummary {
    let is_method = func.is_method || class_name.is_some();
    let param_offset = if is_method
        && func
            .params
            .first()
            .is_some_and(|p| matches!(p.name.as_str(), "self" | "cls"))
    {
        1
    } else {
        0
    };
    let logical_params = &func.params[param_offset..];
    let num_params = logical_params.len().min(u8::MAX as usize) as u8;

    let qualified_name = match class_name {
        Some(c) => format!("{c}.{}", func.name),
        None => func.name.clone(),
    };

    // Pass 1: Guard-aware single-pass abstract symbolic walk.
    let mut walker = SummaryWalker::new(
        index,
        source,
        class_name.map(str::to_string),
        field_types,
        Some(func),
        param_offset,
    );
    walker.walk_stmts(&func.body);

    let mut ret_effect = merge_ret_effects(&walker.returns);
    let returned_call = resolve_returned_call(&walker.returned_calls);
    let param_effects = walker.param_effects;
    let calls = walker.calls;

    // Pass 2: Bi-abduced parameter sink templates (only if file has a sink AND this fn has params + sink/local call!).
    let mut param_sinks = Vec::new();
    if file_has_sink && num_params > 0 && (walker.saw_sink_call || walker.saw_internal_call) {
        param_sinks = extract_param_sinks(index, host_lookup, func, param_offset, num_params);
    }

    // Pass 3: Behavioral string transfer table (only for eligible non-void, non-sink functions!).
    let mut str_transfers = Vec::new();
    if num_params > 0
        && param_sinks.is_empty()
        && func.body.len() <= MAX_TRANSFER_BODY_STMTS
        && fn_eligible_for_str_transfer(func, index.lang, &ret_effect)
    {
        let (transfers, discovered_const) =
            extract_str_transfers(index, host_lookup, func, param_offset, num_params);
        str_transfers = transfers;
        if ret_effect == RetEffect::Unknown
            && let Some(cs) = discovered_const
        {
            ret_effect = RetEffect::ConstStr(cs);
        }
    }

    VmFuncSummary {
        file_id,
        language: index.lang,
        name: func.name.clone(),
        class_name: class_name.map(str::to_string),
        qualified_name,
        is_method,
        is_test: func.is_test,
        is_entrypoint: is_fn_entrypoint(func),
        num_params,
        span: (func.span.start, func.span.end),
        ret_effect,
        returned_call,
        param_effects,
        param_sinks,
        str_transfers,
        calls,
    }
}

fn summarize_top_stmts(
    file_id: u32,
    index: &FileIndex<'_>,
    source: &str,
    stmts: &[HirStmt],
) -> VmFuncSummary {
    let empty_fields = HashMap::new();
    let mut walker = SummaryWalker::new(index, source, None, &empty_fields, None, 0);
    walker.walk_stmts(stmts);

    let start = stmts.first().map(|s| s.span().start).unwrap_or(0);
    let end = stmts.last().map(|s| s.span().end).unwrap_or(start);

    VmFuncSummary {
        file_id,
        language: index.lang,
        name: "<module>".to_string(),
        class_name: None,
        qualified_name: "<module>".to_string(),
        is_method: false,
        is_test: false,
        is_entrypoint: true,
        num_params: 0,
        span: (start, end),
        ret_effect: merge_ret_effects(&walker.returns),
        returned_call: resolve_returned_call(&walker.returned_calls),
        param_effects: walker.param_effects,
        param_sinks: Vec::new(),
        str_transfers: Vec::new(),
        calls: walker.calls,
    }
}

// =============================================================================
// Pass 2: Bi-Abduced Parameter Sink Templates
// =============================================================================

fn extract_param_sinks(
    index: &FileIndex<'_>,
    host_lookup: Option<HostContextLookup<'_>>,
    func: &HirFn,
    param_offset: usize,
    num_params: u8,
) -> Vec<ParamSinkSummary> {
    let probe_count = (num_params as usize).min(MAX_SINK_PROBE_PARAMS);
    let sentinels: Vec<String> = (0..probe_count)
        .map(|i| format!("__MAPLE_PARAM_{i}__"))
        .collect();
    let alnum_sentinels: Vec<String> = (0..probe_count).map(|i| format!("MAPLEPARAM{i}")).collect();

    let build_sentinel_args = || -> Vec<CVal> {
        let mut args = Vec::with_capacity(func.params.len());
        for _ in 0..param_offset {
            args.push(CVal::unknown());
        }
        for (i, param) in func.params.iter().skip(param_offset).enumerate() {
            if let Some(sentinel) = sentinels.get(i) {
                args.push(CVal::sym_str(
                    SymId((i + 1) as u32),
                    &param.name,
                    sentinel.clone(),
                ));
            } else {
                args.push(CVal::str_val("mapleok"));
            }
        }
        args
    };

    let mut obs = run_summary_probe_world(
        index,
        host_lookup,
        func,
        build_sentinel_args(),
        true,
        MAX_SUM_STEPS,
    );
    if obs.sink_obs.is_empty() && obs.had_unknown_branch {
        obs = run_summary_probe_world(
            index,
            host_lookup,
            func,
            build_sentinel_args(),
            false,
            MAX_SUM_STEPS,
        );
    }

    if obs.sink_obs.is_empty() {
        return Vec::new();
    }

    let mut out = Vec::new();
    let mut seen: HashSet<(u8, SinkGrammar, (u32, u32))> = HashSet::new();

    for (grammar, concrete_out, span) in &obs.sink_obs {
        for i in 0..probe_count {
            let split = concrete_out
                .split_once(sentinels[i].as_str())
                .or_else(|| concrete_out.split_once(alnum_sentinels[i].as_str()));
            let Some((raw_pref, raw_suff)) = split else {
                continue;
            };
            let key = (i as u8, *grammar, *span);
            if !seen.insert(key) {
                continue;
            }

            // Normalize any other parameter sentinels in surrounding template to `"mapleok"`.
            let mut prefix = raw_pref.to_string();
            let mut suffix = raw_suff.to_string();
            for (j, sentinel) in sentinels.iter().enumerate() {
                if j != i {
                    prefix = prefix.replace(sentinel, "mapleok");
                    suffix = suffix.replace(sentinel, "mapleok");
                }
            }
            let prefix = truncate_utf8(&prefix, MAX_SUMMARY_STR_LEN);
            let suffix = truncate_utf8(&suffix, MAX_SUMMARY_STR_LEN);

            // Prove whether `func` itself locally sanitizes `p_i` for `grammar`!
            let locally_sanitized = check_param_sink_locally_sanitized(
                index,
                host_lookup,
                func,
                param_offset,
                i,
                *grammar,
                *span,
            );

            out.push(ParamSinkSummary {
                param: i as u8,
                grammar: *grammar,
                prefix,
                suffix,
                locally_sanitized,
                span: *span,
            });
        }
    }

    out
}

fn check_param_sink_locally_sanitized(
    index: &FileIndex<'_>,
    host_lookup: Option<HostContextLookup<'_>>,
    func: &HirFn,
    param_offset: usize,
    target_param: usize,
    grammar: SinkGrammar,
    sink_span: (u32, u32),
) -> bool {
    let build_args = |probe: &str| -> Vec<CVal> {
        let mut args = Vec::with_capacity(func.params.len());
        for _ in 0..param_offset {
            args.push(CVal::unknown());
        }
        for idx in 0..func.params.len().saturating_sub(param_offset) {
            if idx == target_param {
                args.push(CVal::sym_str(
                    SymId(1),
                    &func.params[param_offset + idx].name,
                    probe,
                ));
            } else {
                args.push(CVal::str_val("mapleok"));
            }
        }
        args
    };

    let benign_res = run_summary_probe_world(
        index,
        host_lookup,
        func,
        build_args("mapleok"),
        true,
        MAX_SUM_STEPS,
    );
    let benign_out = benign_res
        .sink_obs
        .iter()
        .find(|(g, _, sp)| *g == grammar && *sp == sink_span)
        .or_else(|| benign_res.sink_obs.iter().find(|(g, _, _)| *g == grammar))
        .map(|(_, s, _)| s.clone());

    let Some(benign_str) = benign_out else {
        // Benign run did not reach the sink; stay conservative (not proven locally sanitized).
        return false;
    };

    for &(_, attack_probe) in grammar.adversarial_probes() {
        let atk_res = run_summary_probe_world(
            index,
            host_lookup,
            func,
            build_args(attack_probe),
            true,
            MAX_SUM_STEPS,
        );
        if let Some((_, atk_str, _)) = atk_res
            .sink_obs
            .iter()
            .find(|(g, _, sp)| *g == grammar && *sp == sink_span)
            .or_else(|| atk_res.sink_obs.iter().find(|(g, _, _)| *g == grammar))
            && check_noninterference(grammar, &benign_str, atk_str).is_some()
        {
            return false;
        }
    }

    true
}

// =============================================================================
// Pass 3: Behavioral String Transfer Table
// =============================================================================

fn fn_eligible_for_str_transfer(func: &HirFn, lang: &str, ret_effect: &RetEffect) -> bool {
    if matches!(
        ret_effect,
        RetEffect::AllocHeap { .. }
            | RetEffect::TaintedSource
            | RetEffect::TaintedInt
            | RetEffect::ConstInt(_)
    ) {
        return false;
    }
    if let Some(rty) = func.return_ty.as_deref() {
        let low = rty.trim().to_ascii_lowercase();
        if matches!(
            low.as_str(),
            "void" | "none" | "()" | "unit" | "bool" | "boolean"
        ) {
            return false;
        }
        if NumType::parse(rty, lang).is_some() {
            return false;
        }
    }
    body_has_value_return(&func.body)
}

fn body_has_value_return(stmts: &[HirStmt]) -> bool {
    for stmt in stmts {
        match stmt {
            HirStmt::Return { value: Some(_), .. } => return true,
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if body_has_value_return(then_body) || body_has_value_return(else_body) {
                    return true;
                }
            }
            HirStmt::Switch { arms, default, .. } => {
                if arms.iter().any(|a| body_has_value_return(&a.body))
                    || body_has_value_return(default)
                {
                    return true;
                }
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
                if body_has_value_return(body) {
                    return true;
                }
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } if body_has_value_return(body)
                || catches.iter().any(|c| body_has_value_return(&c.body))
                || body_has_value_return(finally) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn is_trivial_identity_return(func: &HirFn, param_name: &str) -> bool {
    func.body.len() == 1
        && matches!(
            &func.body[0],
            HirStmt::Return {
                value: Some(HirExpr::Ident { name, .. }),
                ..
            } if name == param_name
        )
}

fn extract_str_transfers(
    index: &FileIndex<'_>,
    host_lookup: Option<HostContextLookup<'_>>,
    func: &HirFn,
    param_offset: usize,
    num_params: u8,
) -> (Vec<ParamStrTransfer>, Option<String>) {
    let probe_count = (num_params as usize).min(MAX_TRANSFER_PROBE_PARAMS);
    let mut transfers = Vec::new();
    let mut discovered_const: Option<String> = None;

    for i in 0..probe_count {
        let param = &func.params[param_offset + i];
        if let Some(ty) = param.ty.as_deref()
            && NumType::parse(ty, index.lang).is_some()
        {
            continue;
        }
        if is_trivial_identity_return(func, &param.name)
            || !stmts_mention_ident(&func.body, &param.name, 0)
        {
            continue;
        }

        let build_args = |probe: &str| -> Vec<CVal> {
            let mut args = Vec::with_capacity(func.params.len());
            for _ in 0..param_offset {
                args.push(CVal::unknown());
            }
            for idx in 0..func.params.len().saturating_sub(param_offset) {
                if idx == i {
                    args.push(CVal::sym_str(
                        SymId(1),
                        &func.params[param_offset + idx].name,
                        probe,
                    ));
                } else {
                    args.push(CVal::str_val("mapleok"));
                }
            }
            args
        };

        // Run 1: benign input `"mapleok"`.
        let r1 = run_summary_probe_world(
            index,
            host_lookup,
            func,
            build_args("mapleok"),
            true,
            MAX_SUM_STEPS,
        );
        let Concrete::Str(benign_out) = r1.ret.concrete else {
            continue;
        };
        let benign_out = truncate_utf8(&benign_out, MAX_SUMMARY_STR_LEN);

        // Run 2: distinct benign input `"mapleok2"` to prove return depends on `p_i`.
        let r2 = run_summary_probe_world(
            index,
            host_lookup,
            func,
            build_args("mapleok2"),
            true,
            MAX_SUM_STEPS,
        );
        let Concrete::Str(out2) = r2.ret.concrete else {
            continue;
        };
        let out2 = truncate_utf8(&out2, MAX_SUMMARY_STR_LEN);

        if out2 == benign_out {
            if !r1.had_unknown_branch && !r2.had_unknown_branch && discovered_const.is_none() {
                discovered_const = Some(benign_out);
            }
            continue;
        }
        // If `"mapleok"` mapped to `""` (e.g. digits-only sanitizer `preg_replace('/[^0-9]/', '', $s)`),
        // use the concrete output on `"mapleok2"` (a genuine benign alphanumeric input) so unquoted
        // numeric sink templates compare two well-formed benign vs attack tokens.
        let effective_benign = if benign_out.is_empty() && !out2.is_empty() {
            out2
        } else {
            benign_out
        };

        // Return concretely depends on `p_i` -> evaluate the 8 canonical adversarial probes!
        let mut probe_outputs = Vec::with_capacity(STR_TRANSFER_PROBES.len());
        for &(grammar, probe) in STR_TRANSFER_PROBES {
            let rp = run_summary_probe_world(
                index,
                host_lookup,
                func,
                build_args(probe),
                true,
                MAX_SUM_STEPS,
            );
            let out_str = match rp.ret.concrete {
                Concrete::Str(s) => truncate_utf8(&s, MAX_SUMMARY_STR_LEN),
                Concrete::Int { val, .. } => val.to_string(),
                Concrete::Float { val, .. } => val.to_string(),
                Concrete::Null | Concrete::Bool(false) => String::new(),
                Concrete::Bool(true) => "true".to_string(),
                _ if rp.threw => String::new(),
                // Sound fallback: unmodeled execution preserves the raw probe!
                _ => probe.to_string(),
            };
            probe_outputs.push((grammar, out_str));
        }

        transfers.push(ParamStrTransfer {
            param: i as u8,
            benign_out: effective_benign,
            probe_outputs,
        });
    }

    (transfers, discovered_const)
}

// =============================================================================
// Pure Helper Functions
// =============================================================================

fn is_fn_entrypoint(func: &HirFn) -> bool {
    is_route_handler(func)
        || matches!(
            func.name.as_str(),
            "main"
                | "Main"
                | "doGet"
                | "doPost"
                | "doPut"
                | "doDelete"
                | "service"
                | "ProcessRequest"
                | "ServeHTTP"
                | "Page_Load"
        )
}

fn truncate_utf8(s: &str, max_bytes: usize) -> String {
    if s.len() <= max_bytes {
        return s.to_string();
    }
    let mut end = max_bytes;
    while end > 0 && !s.is_char_boundary(end) {
        end -= 1;
    }
    s[..end].to_string()
}

fn concat_bounded(a: &str, b: &str) -> String {
    if a.len().saturating_add(b.len()) <= MAX_SUMMARY_STR_LEN {
        let mut out = String::with_capacity(a.len() + b.len());
        out.push_str(a);
        out.push_str(b);
        return out;
    }
    let mut out = truncate_utf8(a, MAX_SUMMARY_STR_LEN);
    let rem = MAX_SUMMARY_STR_LEN.saturating_sub(out.len());
    if rem > 0 {
        out.push_str(&truncate_utf8(b, rem));
    }
    out
}

fn is_deref_assign_in_source(source: &str, span: Span) -> bool {
    let Some(slice) = source.get(span.start as usize..span.end as usize) else {
        return false;
    };
    let lhs = slice.split('=').next().unwrap_or("").trim_start();
    lhs.starts_with('*') || lhs.starts_with("(*")
}

fn normalize_type_name(raw: &str) -> Option<String> {
    let mut s = raw.trim();
    for q in [
        "const ",
        "static ",
        "volatile ",
        "final ",
        "readonly ",
        "public ",
        "private ",
        "protected ",
        "mut ",
        "ref ",
        "out ",
        "in ",
        "struct ",
        "class ",
        "enum ",
        "extern ",
    ] {
        while let Some(rest) = s.strip_prefix(q) {
            s = rest.trim();
        }
    }
    // Strip generics `<...>` and array suffixes `[...]`.
    if let Some((head, _)) = s.split_once('<') {
        s = head.trim();
    }
    if let Some((head, _)) = s.split_once('[') {
        s = head.trim();
    }
    let s = s.trim_matches(|c: char| matches!(c, '*' | '&' | '?' | '!' | ' '));
    // Take leaf identifier after namespace separators.
    let leaf = s.rsplit(['.', ':', '\\', '/']).next().unwrap_or(s).trim();
    if leaf.is_empty() {
        return None;
    }
    let low = leaf.to_ascii_lowercase();
    if matches!(
        low.as_str(),
        "void"
            | "int"
            | "integer"
            | "long"
            | "short"
            | "byte"
            | "sbyte"
            | "char"
            | "wchar_t"
            | "float"
            | "double"
            | "decimal"
            | "bool"
            | "boolean"
            | "string"
            | "str"
            | "size_t"
            | "ssize_t"
            | "usize"
            | "isize"
            | "i8"
            | "u8"
            | "i16"
            | "u16"
            | "i32"
            | "u32"
            | "i64"
            | "u64"
            | "f32"
            | "f64"
            | "uint"
            | "ulong"
            | "ushort"
            | "unsigned"
            | "signed"
            | "auto"
            | "var"
            | "let"
            | "const"
            | "any"
            | "object"
            | "dict"
            | "list"
            | "vec"
            | "map"
            | "set"
    ) {
        return None;
    }
    Some(leaf.to_string())
}

fn cval_to_abs(cv: &CVal) -> AbsVal {
    match &cv.concrete {
        Concrete::Null => AbsVal::Null,
        Concrete::Int { val, .. } => {
            if cv.tainted {
                AbsVal::TaintedInt
            } else {
                AbsVal::ConstInt(*val)
            }
        }
        Concrete::Bool(b) => AbsVal::ConstInt(i128::from(*b)),
        Concrete::Str(s) => {
            if cv.tainted {
                AbsVal::TaintedStr
            } else {
                AbsVal::ConstStr(truncate_utf8(s, MAX_SUMMARY_STR_LEN))
            }
        }
        _ => AbsVal::Unknown,
    }
}

fn abs_val_to_ret_effect(v: &AbsVal) -> RetEffect {
    match v {
        AbsVal::Null => RetEffect::MayBeNull,
        AbsVal::ConstInt(k) => RetEffect::ConstInt(*k),
        AbsVal::ConstStr(s) => RetEffect::ConstStr(s.clone()),
        AbsVal::TaintedStr
        | AbsVal::StrTemplate {
            source: TemplateSource::Tainted,
            ..
        } => RetEffect::TaintedSource,
        AbsVal::TaintedInt => RetEffect::TaintedInt,
        AbsVal::Param(i)
        | AbsVal::StrTemplate {
            source: TemplateSource::Param(i),
            ..
        } => RetEffect::ParamForward(*i),
        AbsVal::LocalAlloc {
            kind,
            cap,
            param_cap,
            elem_bytes,
            ..
        } if kind.is_heap_manual() || *kind == AllocKind::Managed => RetEffect::AllocHeap {
            cap: *cap,
            param_cap: *param_cap,
            elem_bytes: *elem_bytes,
        },
        _ => RetEffect::Unknown,
    }
}

fn abs_val_to_out_param_effect(v: &AbsVal) -> Option<OutParamEffect> {
    match v {
        AbsVal::Null => Some(OutParamEffect::WritesNull),
        AbsVal::ConstInt(0) => Some(OutParamEffect::WritesZero),
        AbsVal::ConstInt(k) => Some(OutParamEffect::WritesConstInt(*k)),
        AbsVal::TaintedStr
        | AbsVal::TaintedInt
        | AbsVal::StrTemplate {
            source: TemplateSource::Tainted,
            ..
        } => Some(OutParamEffect::WritesTainted),
        AbsVal::ConstStr(_) => Some(OutParamEffect::WritesCleanConst),
        AbsVal::LocalAlloc { kind, cap, .. }
            if kind.is_heap_manual() || *kind == AllocKind::Managed =>
        {
            Some(OutParamEffect::AllocatesHeap { cap: *cap })
        }
        _ => None,
    }
}

fn resolve_returned_call(returned_calls: &[u16]) -> Option<u16> {
    let &first = returned_calls.first()?;
    if returned_calls.iter().all(|&c| c == first) {
        Some(first)
    } else {
        None
    }
}

fn merge_ret_effects(rets: &[RetEffect]) -> RetEffect {
    if rets.is_empty() {
        return RetEffect::Unknown;
    }
    if rets.iter().all(|r| r == &rets[0]) {
        return rets[0].clone();
    }
    if rets.iter().any(|r| matches!(r, RetEffect::TaintedSource)) {
        return RetEffect::TaintedSource;
    }
    if rets.iter().any(|r| matches!(r, RetEffect::TaintedInt)) {
        return RetEffect::TaintedInt;
    }
    if rets.iter().any(|r| matches!(r, RetEffect::MayBeNull)) {
        return RetEffect::MayBeNull;
    }
    // If all returns are `AllocHeap`, preserve common allocation shape.
    if rets
        .iter()
        .all(|r| matches!(r, RetEffect::AllocHeap { .. }))
        && let RetEffect::AllocHeap {
            cap,
            param_cap,
            elem_bytes,
        } = &rets[0]
    {
        let same_cap = rets.iter().all(|r| match r {
            RetEffect::AllocHeap { cap: c, .. } => c == cap,
            _ => false,
        });
        let same_pcap = rets.iter().all(|r| match r {
            RetEffect::AllocHeap { param_cap: pc, .. } => pc == param_cap,
            _ => false,
        });
        return RetEffect::AllocHeap {
            cap: if same_cap { *cap } else { None },
            param_cap: if same_pcap { *param_cap } else { None },
            elem_bytes: *elem_bytes,
        };
    }
    RetEffect::Unknown
}

fn merge_abs_vals(a: &AbsVal, b: &AbsVal) -> AbsVal {
    if a == b {
        return a.clone();
    }
    if a.is_tainted() || b.is_tainted() {
        return if matches!(a, AbsVal::TaintedInt) || matches!(b, AbsVal::TaintedInt) {
            AbsVal::TaintedInt
        } else {
            AbsVal::TaintedStr
        };
    }
    AbsVal::Unknown
}

fn merge_envs(a: &HashMap<String, AbsVal>, b: &HashMap<String, AbsVal>) -> HashMap<String, AbsVal> {
    let mut out = HashMap::with_capacity(a.len().max(b.len()));
    for (k, va) in a {
        if let Some(vb) = b.get(k) {
            out.insert(k.clone(), merge_abs_vals(va, vb));
        } else {
            out.insert(k.clone(), AbsVal::Unknown);
        }
    }
    for k in b.keys() {
        if !out.contains_key(k) {
            out.insert(k.clone(), AbsVal::Unknown);
        }
    }
    out
}

fn merge_watches(a: &HashMap<u32, Vec<u16>>, b: &HashMap<u32, Vec<u16>>) -> HashMap<u32, Vec<u16>> {
    let mut out = a.clone();
    for (&lid, cids) in b {
        let entry = out.entry(lid).or_default();
        for &cid in cids {
            if !entry.contains(&cid) {
                entry.push(cid);
            }
        }
    }
    out
}

fn eval_const_int(expr: &HirExpr, env: &HashMap<String, AbsVal>) -> Option<i128> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Int(n),
            ..
        } => Some(i128::from(*n)),
        HirExpr::Lit {
            value: HirLiteral::Bool(b),
            ..
        } => Some(i128::from(*b)),
        HirExpr::Unary {
            op: UnaryOp::Neg,
            operand,
            ..
        } => eval_const_int(operand, env)?.checked_neg(),
        HirExpr::Unary {
            op: UnaryOp::Plus,
            operand,
            ..
        } => eval_const_int(operand, env),
        HirExpr::Ident { name, .. } => match env.get(name) {
            Some(AbsVal::ConstInt(k)) => Some(*k),
            _ => None,
        },
        HirExpr::Cast { expr: inner, .. } => eval_const_int(inner, env),
        HirExpr::Binary {
            op, left, right, ..
        } => {
            let l = eval_const_int(left, env)?;
            let r = eval_const_int(right, env)?;
            match op {
                BinOp::Add => l.checked_add(r),
                BinOp::Sub => l.checked_sub(r),
                BinOp::Mul => l.checked_mul(r),
                BinOp::Div if r != 0 => l.checked_div(r),
                BinOp::Mod if r != 0 => l.checked_rem(r),
                _ => None,
            }
        }
        _ => None,
    }
}

fn eval_const_bool(expr: &HirExpr, env: &HashMap<String, AbsVal>) -> Option<bool> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Bool(b),
            ..
        } => Some(*b),
        HirExpr::Lit {
            value: HirLiteral::Int(n),
            ..
        } => Some(*n != 0),
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => Some(!eval_const_bool(operand, env)?),
        HirExpr::Binary {
            op, left, right, ..
        } => {
            let l = eval_const_int(left, env)?;
            let r = eval_const_int(right, env)?;
            match op {
                BinOp::Eq => Some(l == r),
                BinOp::Ne => Some(l != r),
                BinOp::Lt => Some(l < r),
                BinOp::Le => Some(l <= r),
                BinOp::Gt => Some(l > r),
                BinOp::Ge => Some(l >= r),
                _ => None,
            }
        }
        _ => None,
    }
}

fn is_null_expr(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Null,
            ..
        } => true,
        HirExpr::Ident { name, .. } => {
            matches!(
                name.as_str(),
                "NULL" | "nullptr" | "None" | "null" | "nil" | "undefined"
            )
        }
        HirExpr::Cast { expr: inner, .. } => is_null_expr(inner),
        _ => false,
    }
}

/// Extracts dominating guard facts when `cond` evaluates to `truth`.
fn extract_cond_guards(
    cond: &HirExpr,
    truth: bool,
    env: &HashMap<String, AbsVal>,
    guards: &mut GuardSet,
    depth: usize,
) {
    if depth > 16 {
        return;
    }
    match cond {
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => extract_cond_guards(operand, !truth, env, guards, depth + 1),

        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } => {
            if truth {
                extract_cond_guards(left, true, env, guards, depth + 1);
                extract_cond_guards(right, true, env, guards, depth + 1);
            }
        }

        HirExpr::Binary {
            op: BinOp::Or,
            left,
            right,
            ..
        } => {
            if !truth {
                extract_cond_guards(left, false, env, guards, depth + 1);
                extract_cond_guards(right, false, env, guards, depth + 1);
            }
        }

        HirExpr::Ident { name, .. } => {
            if truth {
                let param = env.get(name).and_then(AbsVal::as_param);
                guards.mark_non_null(name, param);
                guards.mark_non_zero(name, param);
            }
        }

        HirExpr::Binary {
            op, left, right, ..
        } => {
            let eff_op = if truth {
                *op
            } else {
                match op {
                    BinOp::Eq => BinOp::Ne,
                    BinOp::Ne => BinOp::Eq,
                    BinOp::Is => BinOp::IsNot,
                    BinOp::IsNot => BinOp::Is,
                    BinOp::Lt => BinOp::Ge,
                    BinOp::Le => BinOp::Gt,
                    BinOp::Gt => BinOp::Le,
                    BinOp::Ge => BinOp::Lt,
                    _ => return,
                }
            };

            // Null comparisons (`p != NULL`, `NULL != p`, `p is not None`).
            if matches!(eff_op, BinOp::Ne | BinOp::IsNot) {
                if is_null_expr(right)
                    && let HirExpr::Ident { name, .. } = left.as_ref()
                {
                    let param = env.get(name).and_then(AbsVal::as_param);
                    guards.mark_non_null(name, param);
                    return;
                }
                if is_null_expr(left)
                    && let HirExpr::Ident { name, .. } = right.as_ref()
                {
                    let param = env.get(name).and_then(AbsVal::as_param);
                    guards.mark_non_null(name, param);
                    return;
                }
            }

            // Integer / bounds comparisons (`var <op> const` or `const <op> var`).
            let normalized = if let HirExpr::Ident { name, .. } = left.as_ref()
                && let Some(k) = eval_const_int(right, env)
            {
                Some((name.as_str(), eff_op, k))
            } else if let HirExpr::Ident { name, .. } = right.as_ref()
                && let Some(k) = eval_const_int(left, env)
            {
                let flipped = match eff_op {
                    BinOp::Lt => BinOp::Gt,
                    BinOp::Le => BinOp::Ge,
                    BinOp::Gt => BinOp::Lt,
                    BinOp::Ge => BinOp::Le,
                    other => other,
                };
                Some((name.as_str(), flipped, k))
            } else {
                None
            };

            if let Some((var, norm_op, k)) = normalized {
                let param = env.get(var).and_then(AbsVal::as_param);
                match norm_op {
                    BinOp::Ne => {
                        if k == 0 {
                            guards.mark_non_zero(var, param);
                            guards.mark_non_null(var, param);
                        }
                    }
                    BinOp::Gt => {
                        if k >= 0 {
                            guards.mark_non_zero(var, param);
                            guards.mark_non_neg(var, param);
                            guards.record_len_lower_bound(k);
                        } else if k == -1 {
                            guards.mark_non_neg(var, param);
                        }
                    }
                    BinOp::Ge => {
                        if k >= 1 {
                            guards.mark_non_zero(var, param);
                            guards.mark_non_neg(var, param);
                            if let Some(prev) = k.checked_sub(1) {
                                guards.record_len_lower_bound(prev);
                            }
                        } else if k == 0 {
                            guards.mark_non_neg(var, param);
                        }
                    }
                    BinOp::Lt => {
                        if k <= 0 {
                            guards.mark_non_zero(var, param);
                        } else {
                            guards.mark_upper_bound(var, param, k);
                        }
                    }
                    BinOp::Le => {
                        if k <= -1 {
                            guards.mark_non_zero(var, param);
                        } else if let Some(k1) = k.checked_add(1) {
                            guards.mark_upper_bound(var, param, k1);
                        }
                    }
                    BinOp::Eq => {
                        if k != 0 {
                            guards.mark_non_zero(var, param);
                            guards.mark_non_null(var, param);
                        }
                        if k >= 0 {
                            guards.mark_non_neg(var, param);
                            if let Some(k1) = k.checked_add(1) {
                                guards.mark_upper_bound(var, param, k1);
                            }
                        }
                    }
                    _ => {}
                }
                return;
            }

            // Symbolic upper bound comparison (`i < n` / `i <= n` / `n > i`).
            if matches!(eff_op, BinOp::Lt | BinOp::Le)
                && let HirExpr::Ident { name, .. } = left.as_ref()
            {
                let param = env.get(name).and_then(AbsVal::as_param);
                guards.mark_any_upper_bound(name, param);
            } else if matches!(eff_op, BinOp::Gt | BinOp::Ge)
                && let HirExpr::Ident { name, .. } = right.as_ref()
            {
                let param = env.get(name).and_then(AbsVal::as_param);
                guards.mark_any_upper_bound(name, param);
            }
        }

        _ => {}
    }
}

fn stmt_list_always_exits(stmts: &[HirStmt]) -> bool {
    for stmt in stmts {
        match stmt {
            HirStmt::Return { .. }
            | HirStmt::Throw { .. }
            | HirStmt::Break { .. }
            | HirStmt::Continue { .. } => return true,
            HirStmt::Expr {
                expr: HirExpr::Call { callee, .. },
                ..
            } => {
                let (_, method, _) = extract_callee_info(callee);
                if matches!(
                    method.to_ascii_lowercase().as_str(),
                    "exit" | "_exit" | "abort" | "die" | "panic" | "fatal"
                ) {
                    return true;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if !else_body.is_empty()
                    && stmt_list_always_exits(then_body)
                    && stmt_list_always_exits(else_body)
                {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. } if stmt_list_always_exits(inner) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn split_first_fmt_spec(fmt: &str) -> Option<(&str, &str)> {
    for spec in ["%s", "%d", "%i", "%u", "%f", "{}"] {
        if let Some((p, s)) = fmt.split_once(spec) {
            return Some((p, s));
        }
    }
    None
}

fn is_stdlib_or_builtin_call(full: &str, mlow: &str, has_recv: bool) -> bool {
    let flow = full.to_ascii_lowercase();
    if flow.starts_with("console.") || flow.starts_with("math.") || flow.starts_with("json.") {
        return true;
    }
    if matches!(
        mlow,
        "preg_match"
            | "fullmatch"
            | "ismatch"
            | "regex_match"
            | "preg_replace"
            | "abs"
            | "labs"
            | "llabs"
            | "fabs"
            | "sqrt"
            | "min"
            | "max"
            | "floor"
            | "ceil"
            | "round"
            | "memset"
            | "memcmp"
            | "strcmp"
            | "strncmp"
            | "strlen"
            | "wcslen"
            | "printf"
            | "fprintf"
            | "puts"
            | "putchar"
            | "print"
            | "println"
            | "exit"
            | "_exit"
            | "abort"
            | "die"
            | "va_start"
            | "va_end"
            | "va_arg"
            | "htmlspecialchars"
            | "htmlentities"
            | "addslashes"
            | "stripslashes"
            | "urlencode"
            | "rawurlencode"
            | "urldecode"
            | "rawurldecode"
            | "base64_encode"
            | "base64_decode"
            | "escapeshellarg"
            | "escapeshellcmd"
            | "strip_tags"
            | "ldap_escape"
            | "filter_var"
            | "str_replace"
            | "str_ireplace"
            | "strtolower"
            | "strtoupper"
            | "trim"
            | "ltrim"
            | "rtrim"
            | "substr"
            | "substring"
            | "len"
            | "encodeuricomponent"
            | "decodeuricomponent"
            | "json_encode"
            | "json_decode"
            | "swprintf"
            | "typeof"
            | "isinstance"
    ) {
        return true;
    }
    if has_recv
        && matches!(
            mlow,
            "tolowercase"
                | "touppercase"
                | "replace"
                | "replaceall"
                | "startswith"
                | "endswith"
                | "strip"
                | "lstrip"
                | "rstrip"
                | "lower"
                | "upper"
                | "split"
                | "join"
                | "tostring"
                | "equals"
                | "equalsignorecase"
        )
    {
        return true;
    }
    false
}

fn file_contains_sink_call(hir: &HirFile, index: &FileIndex<'_>) -> bool {
    let mut budget = 1024usize;
    if stmts_contain_sink(&hir.top_stmts, index, &mut budget) {
        return true;
    }
    for f in &hir.functions {
        if stmts_contain_sink(&f.body, index, &mut budget) {
            return true;
        }
    }
    for c in &hir.classes {
        for m in &c.methods {
            if stmts_contain_sink(&m.body, index, &mut budget) {
                return true;
            }
        }
    }
    false
}

fn stmts_contain_sink(stmts: &[HirStmt], index: &FileIndex<'_>, budget: &mut usize) -> bool {
    for stmt in stmts {
        if *budget == 0 {
            return true; // Sound fallback: if file is huge, allow Pass 2 check.
        }
        *budget -= 1;
        match stmt {
            HirStmt::VarDecl { init: Some(e), .. }
            | HirStmt::Assign { value: e, .. }
            | HirStmt::Expr { expr: e, .. }
            | HirStmt::Return { value: Some(e), .. }
            | HirStmt::Throw { value: Some(e), .. } => {
                if expr_contains_sink(e, index, 0) {
                    return true;
                }
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_contains_sink(cond, index, 0)
                    || stmts_contain_sink(then_body, index, budget)
                    || stmts_contain_sink(else_body, index, budget)
                {
                    return true;
                }
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                if expr_contains_sink(scrutinee, index, 0)
                    || arms
                        .iter()
                        .any(|a| stmts_contain_sink(&a.body, index, budget))
                    || stmts_contain_sink(default, index, budget)
                {
                    return true;
                }
            }
            HirStmt::Loop {
                init,
                cond,
                update,
                iter_expr,
                body,
                ..
            } => {
                if init
                    .as_deref()
                    .is_some_and(|s| stmts_contain_sink(std::slice::from_ref(s), index, budget))
                    || cond
                        .as_ref()
                        .is_some_and(|c| expr_contains_sink(c, index, 0))
                    || update
                        .as_deref()
                        .is_some_and(|s| stmts_contain_sink(std::slice::from_ref(s), index, budget))
                    || iter_expr
                        .as_ref()
                        .is_some_and(|e| expr_contains_sink(e, index, 0))
                    || stmts_contain_sink(body, index, budget)
                {
                    return true;
                }
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                if stmts_contain_sink(body, index, budget)
                    || catches
                        .iter()
                        .any(|c| stmts_contain_sink(&c.body, index, budget))
                    || stmts_contain_sink(finally, index, budget)
                {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. } => {
                if stmts_contain_sink(inner, index, budget) {
                    return true;
                }
            }
            HirStmt::LocalFn(f) if stmts_contain_sink(&f.body, index, budget) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn expr_contains_sink(expr: &HirExpr, index: &FileIndex<'_>, depth: usize) -> bool {
    if depth >= MAX_SUM_EXPR_DEPTH {
        return false;
    }
    match expr {
        HirExpr::Call { callee, args, .. } => {
            let (raw_full, raw_method, recv) = extract_callee_info(callee);
            let resolved_method = index.resolve_define(&raw_method);
            let resolved_full = if resolved_method != raw_method && !raw_full.contains('.') {
                resolved_method
            } else {
                raw_full.as_str()
            };
            if lookup_sink_spec(index.lang, resolved_full, resolved_method, args.len()).is_some() {
                return true;
            }
            if recv.is_some_and(|r| expr_contains_sink(r, index, depth + 1)) {
                return true;
            }
            args.iter()
                .any(|a| expr_contains_sink(&a.value, index, depth + 1))
        }
        HirExpr::Binary { left, right, .. } => {
            expr_contains_sink(left, index, depth + 1)
                || expr_contains_sink(right, index, depth + 1)
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. }
        | HirExpr::AddressOf { expr: operand, .. }
        | HirExpr::Field { base: operand, .. } => expr_contains_sink(operand, index, depth + 1),
        HirExpr::Index {
            base, index: ix, ..
        } => expr_contains_sink(base, index, depth + 1) || expr_contains_sink(ix, index, depth + 1),
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            expr_contains_sink(cond, index, depth + 1)
                || expr_contains_sink(then_expr, index, depth + 1)
                || expr_contains_sink(else_expr, index, depth + 1)
        }
        HirExpr::AssignExpr { value, .. } => expr_contains_sink(value, index, depth + 1),
        HirExpr::Template { parts, .. } => parts.iter().any(|p| match p {
            HirTemplatePart::Expr(e) => expr_contains_sink(e, index, depth + 1),
            HirTemplatePart::Literal(_) => false,
        }),
        HirExpr::List { elements, .. } => elements
            .iter()
            .any(|e| expr_contains_sink(e, index, depth + 1)),
        HirExpr::Map { entries, .. } => entries.iter().any(|(k, v)| {
            k.as_ref()
                .is_some_and(|ke| expr_contains_sink(ke, index, depth + 1))
                || expr_contains_sink(v, index, depth + 1)
        }),
        _ => false,
    }
}

fn stmts_mention_ident(stmts: &[HirStmt], target: &str, depth: usize) -> bool {
    if depth > 16 {
        return true;
    }
    for stmt in stmts {
        match stmt {
            HirStmt::VarDecl { init: Some(e), .. }
            | HirStmt::Assign { value: e, .. }
            | HirStmt::Expr { expr: e, .. }
            | HirStmt::Return { value: Some(e), .. }
            | HirStmt::Throw { value: Some(e), .. } => {
                if expr_mentions_ident(e, target, 0) {
                    return true;
                }
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_mentions_ident(cond, target, 0)
                    || stmts_mention_ident(then_body, target, depth + 1)
                    || stmts_mention_ident(else_body, target, depth + 1)
                {
                    return true;
                }
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                if expr_mentions_ident(scrutinee, target, 0)
                    || arms
                        .iter()
                        .any(|a| stmts_mention_ident(&a.body, target, depth + 1))
                    || stmts_mention_ident(default, target, depth + 1)
                {
                    return true;
                }
            }
            HirStmt::Loop {
                cond,
                iter_expr,
                body,
                ..
            } => {
                if cond
                    .as_ref()
                    .is_some_and(|c| expr_mentions_ident(c, target, 0))
                    || iter_expr
                        .as_ref()
                        .is_some_and(|e| expr_mentions_ident(e, target, 0))
                    || stmts_mention_ident(body, target, depth + 1)
                {
                    return true;
                }
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                if stmts_mention_ident(body, target, depth + 1)
                    || catches
                        .iter()
                        .any(|c| stmts_mention_ident(&c.body, target, depth + 1))
                    || stmts_mention_ident(finally, target, depth + 1)
                {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. }
                if stmts_mention_ident(inner, target, depth + 1) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn expr_mentions_ident(expr: &HirExpr, target: &str, depth: usize) -> bool {
    if depth >= MAX_SUM_EXPR_DEPTH {
        return true;
    }
    match expr {
        HirExpr::Ident { name, .. } => name == target,
        HirExpr::Binary { left, right, .. } => {
            expr_mentions_ident(left, target, depth + 1)
                || expr_mentions_ident(right, target, depth + 1)
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. }
        | HirExpr::AddressOf { expr: operand, .. }
        | HirExpr::Field { base: operand, .. } => expr_mentions_ident(operand, target, depth + 1),
        HirExpr::Index { base, index, .. } => {
            expr_mentions_ident(base, target, depth + 1)
                || expr_mentions_ident(index, target, depth + 1)
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            expr_mentions_ident(cond, target, depth + 1)
                || expr_mentions_ident(then_expr, target, depth + 1)
                || expr_mentions_ident(else_expr, target, depth + 1)
        }
        HirExpr::Call { callee, args, .. } => {
            expr_mentions_ident(callee, target, depth + 1)
                || args
                    .iter()
                    .any(|a| expr_mentions_ident(&a.value, target, depth + 1))
        }
        HirExpr::Template { parts, .. } => parts.iter().any(|p| match p {
            HirTemplatePart::Expr(e) => expr_mentions_ident(e, target, depth + 1),
            HirTemplatePart::Literal(_) => false,
        }),
        HirExpr::List { elements, .. } => elements
            .iter()
            .any(|e| expr_mentions_ident(e, target, depth + 1)),
        HirExpr::Map { entries, .. } => entries.iter().any(|(k, v)| {
            k.as_ref()
                .is_some_and(|ke| expr_mentions_ident(ke, target, depth + 1))
                || expr_mentions_ident(v, target, depth + 1)
        }),
        HirExpr::AssignExpr { value, .. } => expr_mentions_ident(value, target, depth + 1),
        _ => false,
    }
}

// =============================================================================
// Comprehensive Unit Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use ironoak::{Language, Parser};
    use ironoak_hir::lower_to_hir;

    use super::*;

    fn summarize(lang_name: &'static str, src: &str) -> VmFileSummary {
        let lang = Language::by_name(lang_name).expect("supported ironoak language");
        let mut parser = Parser::new(lang);
        let tree = parser.parse(src).expect("parse ok");
        let hir = lower_to_hir(lang_name, &tree, src);
        extract_file_summary(1, "test_file", &hir, src, None)
    }

    fn find_fn<'a>(summary: &'a VmFileSummary, name: &str) -> &'a VmFuncSummary {
        summary
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| {
                panic!(
                    "expected function `{name}` in summary, found: {:?}",
                    summary
                        .functions
                        .iter()
                        .map(|f| f.name.as_str())
                        .collect::<Vec<_>>()
                )
            })
    }

    #[test]
    fn test_c_alloc_buf_ret_effect() {
        let src = r#"
#include <stdlib.h>
int *alloc_buf(size_t n) {
    return (int *)malloc(n * sizeof(int));
}
"#;
        let sum = summarize("c", src);
        let f = find_fn(&sum, "alloc_buf");
        assert_eq!(
            f.ret_effect,
            RetEffect::AllocHeap {
                cap: None,
                param_cap: Some(0),
                elem_bytes: 4,
            }
        );
    }

    #[test]
    fn test_c_release_buf_frees_param() {
        let src = r#"
#include <stdlib.h>
void release_buf(int *p) {
    free(p);
}
"#;
        let sum = summarize("c", src);
        let f = find_fn(&sum, "release_buf");
        assert!(
            f.param_effects.iter().any(|e| matches!(
                e,
                ParamEffect::Frees {
                    param: 0,
                    kind: AllocKind::Malloc,
                    ..
                }
            )),
            "expected Frees(param=0, Malloc), got: {:?}",
            f.param_effects
        );
    }

    #[test]
    fn test_c_deref_unchecked_vs_guarded() {
        let src = r#"
int deref_unchecked(int *p) {
    return *p;
}
int deref_guarded(int *p) {
    if (p != NULL) return *p;
    return 0;
}
int deref_early_return_guarded(int *p) {
    if (p == NULL) return 0;
    return *p;
}
"#;
        let sum = summarize("c", src);

        let f_un = find_fn(&sum, "deref_unchecked");
        assert!(
            f_un.param_effects
                .iter()
                .any(|e| matches!(e, ParamEffect::UncheckedDeref { param: 0, .. })),
            "expected UncheckedDeref for deref_unchecked, got: {:?}",
            f_un.param_effects
        );

        let f_g = find_fn(&sum, "deref_guarded");
        assert!(
            !f_g.param_effects
                .iter()
                .any(|e| matches!(e, ParamEffect::UncheckedDeref { .. })),
            "guarded `if (p != NULL) return *p` must NOT emit UncheckedDeref, got: {:?}",
            f_g.param_effects
        );

        let f_er = find_fn(&sum, "deref_early_return_guarded");
        assert!(
            !f_er
                .param_effects
                .iter()
                .any(|e| matches!(e, ParamEffect::UncheckedDeref { .. })),
            "early-return `if (p == NULL) return 0; return *p` must NOT emit UncheckedDeref, got: {:?}",
            f_er.param_effects
        );
    }

    #[test]
    fn test_c_div_unchecked_vs_guarded() {
        let src = r#"
int div_unchecked(int d) {
    return 100 / d;
}
int div_guarded(int d) {
    if (d == 0) return 0;
    return 100 / d;
}
int div_inline_guarded(int d) {
    if (d != 0) {
        return 100 / d;
    }
    return 0;
}
"#;
        let sum = summarize("c", src);

        let f_un = find_fn(&sum, "div_unchecked");
        assert!(
            f_un.param_effects
                .iter()
                .any(|e| matches!(e, ParamEffect::UncheckedDiv { param: 0, .. })),
            "expected UncheckedDiv for div_unchecked, got: {:?}",
            f_un.param_effects
        );

        let f_g = find_fn(&sum, "div_guarded");
        assert!(
            !f_g.param_effects
                .iter()
                .any(|e| matches!(e, ParamEffect::UncheckedDiv { .. })),
            "early-return `if (d == 0) return 0; return 100 / d;` must NOT emit UncheckedDiv, got: {:?}",
            f_g.param_effects
        );

        let f_ig = find_fn(&sum, "div_inline_guarded");
        assert!(
            !f_ig
                .param_effects
                .iter()
                .any(|e| matches!(e, ParamEffect::UncheckedDiv { .. })),
            "inline `if (d != 0)` must NOT emit UncheckedDiv, got: {:?}",
            f_ig.param_effects
        );
    }

    #[test]
    fn test_python_sink_wrapper_and_locally_sanitized() {
        let py_vuln = r#"
def load_user(uid):
    cursor.execute("SELECT * FROM u WHERE id = '" + uid + "'")
"#;
        let sum_v = summarize("python", py_vuln);
        let f_v = find_fn(&sum_v, "load_user");
        assert!(
            f_v.param_sinks.iter().any(|s| {
                s.param == 0
                    && s.grammar == SinkGrammar::Sql
                    && s.prefix == "SELECT * FROM u WHERE id = '"
                    && s.suffix == "'"
                    && !s.locally_sanitized
            }),
            "expected exact SQL ParamSinkSummary, got: {:?}",
            f_v.param_sinks
        );

        // Locally sanitized wrapper strips quotes and backslashes -> `locally_sanitized = true`!
        let py_safe = r#"
def load_user_safe(uid):
    clean = uid.replace("'", "").replace("\\", "")
    cursor.execute("SELECT * FROM u WHERE id = '" + clean + "'")
"#;
        let sum_s = summarize("python", py_safe);
        let f_s = find_fn(&sum_s, "load_user_safe");
        assert!(
            f_s.param_sinks
                .iter()
                .any(|s| { s.param == 0 && s.grammar == SinkGrammar::Sql && s.locally_sanitized }),
            "expected locally_sanitized = true for quote-stripping wrapper, got: {:?}",
            f_s.param_sinks
        );
    }

    #[test]
    fn test_php_custom_handwritten_sanitizer_str_transfer() {
        let php = r#"<?php
function clean_alnum($s) {
    return preg_replace('/[^a-zA-Z0-9]/', '', $s);
}
?>"#;
        let sum = summarize("php", php);
        let f = find_fn(&sum, "clean_alnum");
        assert_eq!(
            f.str_transfers.len(),
            1,
            "expected 1 ParamStrTransfer, got: {:?}",
            f.str_transfers
        );
        let tr = &f.str_transfers[0];
        assert_eq!(tr.param, 0);
        assert_eq!(tr.benign_out, "mapleok");
        assert_eq!(tr.probe_outputs.len(), 8);

        for (grammar, out) in &tr.probe_outputs {
            assert!(
                !out.contains('\'')
                    && !out.contains('<')
                    && !out.contains('>')
                    && !out.contains(';')
                    && !out.contains("..")
                    && !out.contains('\r')
                    && !out.contains('\n'),
                "custom sanitizer probe output for {grammar:?} should strip metacharacters, got: `{out}`"
            );
        }
    }

    #[test]
    fn test_c_caller_chain_uaf_post_deref_locals() {
        let src = r#"
void run() {
    int *p = alloc_buf(10);
    release_buf(p);
    *p = 1;
}
"#;
        let sum = summarize("c", src);
        let f = find_fn(&sum, "run");
        assert_eq!(f.calls.len(), 2, "expected 2 calls, got: {:?}", f.calls);

        let c0 = &f.calls[0];
        assert_eq!(c0.call_idx, 0);
        assert_eq!(c0.callee_method, "alloc_buf");
        assert_eq!(c0.args, vec![CallArgVal::ConstInt(10)]);
        let l1 = c0
            .assigned_local
            .expect("alloc_buf result must be assigned to local L1");

        let c1 = &f.calls[1];
        assert_eq!(c1.call_idx, 1);
        assert_eq!(c1.callee_method, "release_buf");
        assert_eq!(c1.args, vec![CallArgVal::PriorCallResult(0)]);
        assert!(
            c1.post_deref_locals.iter().any(|(lid, _)| *lid == l1),
            "expected post_deref_locals on release_buf to contain L1 ({l1}), got: {:?}",
            c1.post_deref_locals
        );
    }

    #[test]
    fn test_local_buf_index_bounds_guard_and_tainted_call_chain() {
        let c_src = r#"
void write_unguarded(int i) {
    int buf[10];
    buf[i] = 42;
}
void write_guarded(int i) {
    int buf[10];
    if (i >= 0 && i < 10) {
        buf[i] = 42;
    }
}
"#;
        let c_sum = summarize("c", c_src);
        let f_un = find_fn(&c_sum, "write_unguarded");
        assert!(
            f_un.param_effects.iter().any(|e| matches!(
                e,
                ParamEffect::UncheckedLocalBufIndex {
                    param: 0,
                    buf_cap: 10,
                    is_write: true,
                    ..
                }
            )),
            "expected UncheckedLocalBufIndex(param=0, cap=10), got: {:?}",
            f_un.param_effects
        );

        let f_g = find_fn(&c_sum, "write_guarded");
        assert!(
            !f_g.param_effects
                .iter()
                .any(|e| matches!(e, ParamEffect::UncheckedLocalBufIndex { .. })),
            "guarded local buffer index must NOT emit UncheckedLocalBufIndex, got: {:?}",
            f_g.param_effects
        );

        // Cross-file tainted call chain + receiver type + post_local_sinks
        let php_chain = r#"<?php
function handle() {
    $t = $_GET['id'];
    $clean = Sanitizer::escapeId($t);
    $repo = new UserRepo();
    $repo->query($clean);
}
function handle_src_to_sink() {
    $x = badSource();
    mysqli_query($conn, "SELECT * FROM u WHERE id = '" . $x . "'");
}
?>"#;
        let p_sum = summarize("php", php_chain);
        let f_h = find_fn(&p_sum, "handle");
        assert_eq!(f_h.calls.len(), 2, "got calls: {:?}", f_h.calls);
        assert_eq!(f_h.calls[0].callee_method, "escapeId");
        assert_eq!(f_h.calls[0].receiver_type.as_deref(), Some("Sanitizer"));
        assert_eq!(f_h.calls[0].args, vec![CallArgVal::TaintedStr]);
        assert_eq!(f_h.calls[1].callee_method, "query");
        assert_eq!(f_h.calls[1].receiver_type.as_deref(), Some("UserRepo"));
        assert_eq!(
            f_h.calls[1].args,
            vec![CallArgVal::PriorCallOnTainted {
                call_idx: 0,
                arg_pos: 0,
            }]
        );

        let f_s = find_fn(&p_sum, "handle_src_to_sink");
        assert_eq!(f_s.calls.len(), 1, "got calls: {:?}", f_s.calls);
        let lx = f_s.calls[0].assigned_local.expect("assigned local");
        assert!(
            f_s.calls[0]
                .post_local_sinks
                .iter()
                .any(|(lid, g, pref, suff, _)| {
                    *lid == lx
                        && *g == SinkGrammar::Sql
                        && pref == "SELECT * FROM u WHERE id = '"
                        && suff == "'"
                }),
            "expected post_local_sinks SQL template, got: {:?}",
            f_s.calls[0].post_local_sinks
        );
    }

    #[test]
    fn test_out_param_linking_and_post_free_double_free() {
        let c_src = r#"
void set_zero(int *out) {
    *out = 0;
}
void caller_out() {
    int d = 1;
    set_zero(&d);
    int r = 100 / d;
}
void caller_double_free() {
    int *p = alloc_buf(10);
    release_buf(p);
    free(p);
}
"#;
        let sum = summarize("c", c_src);

        let f_sz = find_fn(&sum, "set_zero");
        assert!(
            f_sz.param_effects.iter().any(|e| matches!(
                e,
                ParamEffect::MutatesOut {
                    param: 0,
                    effect: OutParamEffect::WritesZero,
                    ..
                }
            )),
            "expected MutatesOut(WritesZero), got: {:?}",
            f_sz.param_effects
        );

        let f_co = find_fn(&sum, "caller_out");
        assert_eq!(f_co.calls.len(), 1);
        let CallArgVal::LocalVarRef(ld) = f_co.calls[0].args[0] else {
            panic!("expected LocalVarRef arg, got: {:?}", f_co.calls[0].args);
        };
        assert!(
            f_co.calls[0]
                .post_div_locals
                .iter()
                .any(|(lid, _)| *lid == ld),
            "expected post_div_locals to contain d ({ld}), got: {:?}",
            f_co.calls[0].post_div_locals
        );

        let f_df = find_fn(&sum, "caller_double_free");
        assert_eq!(f_df.calls.len(), 2);
        let lp = f_df.calls[0].assigned_local.expect("p local");
        assert!(
            f_df.calls[1]
                .post_local_free_locals
                .iter()
                .any(|(lid, k, _)| *lid == lp && *k == AllocKind::Malloc),
            "expected post_local_free_locals on release_buf to contain p ({lp}), got: {:?}",
            f_df.calls[1].post_local_free_locals
        );
    }

    #[test]
    fn test_java_and_python_method_self_offset_and_imports() {
        let java_src = r#"
import com.app.Db;
class UserRepo {
    public void loadUser(String uid) {
        stmt.executeQuery("SELECT * FROM u WHERE id = '" + uid + "'");
    }
}
"#;
        let j_sum = summarize("java", java_src);
        assert!(
            !j_sum.imports.is_empty(),
            "expected normalized Java import, got: {:?}",
            j_sum.imports
        );
        let jf = find_fn(&j_sum, "loadUser");
        assert!(jf.is_method);
        assert_eq!(jf.class_name.as_deref(), Some("UserRepo"));
        assert_eq!(jf.qualified_name, "UserRepo.loadUser");
        assert_eq!(jf.num_params, 1);
        assert!(
            jf.param_sinks.iter().any(|s| {
                s.param == 0
                    && s.grammar == SinkGrammar::Sql
                    && s.prefix == "SELECT * FROM u WHERE id = '"
                    && s.suffix == "'"
                    && !s.locally_sanitized
            }),
            "expected Java method SQL ParamSinkSummary, got: {:?}",
            jf.param_sinks
        );

        let py_src = r#"
from db.repo import UserRepo

class UserService:
    def load_user(self, uid):
        cursor.execute("SELECT * FROM u WHERE id = '" + uid + "'")
"#;
        let p_sum = summarize("python", py_src);
        assert!(
            !p_sum.imports.is_empty(),
            "expected normalized Python import, got: {:?}",
            p_sum.imports
        );
        let pf = find_fn(&p_sum, "load_user");
        assert!(pf.is_method);
        assert_eq!(pf.class_name.as_deref(), Some("UserService"));
        assert_eq!(pf.qualified_name, "UserService.load_user");
        assert_eq!(pf.num_params, 1);
        assert!(
            pf.param_sinks.iter().any(|s| {
                s.param == 0
                    && s.grammar == SinkGrammar::Sql
                    && s.prefix == "SELECT * FROM u WHERE id = '"
                    && s.suffix == "'"
                    && !s.locally_sanitized
            }),
            "Python method `self` must be skipped so `uid` is param 0, got: {:?}",
            pf.param_sinks
        );
    }

    #[test]
    fn test_ret_effects_and_post_call_guard_and_reassign_soundness() {
        let c_src = r#"
#include <stdlib.h>
int *maybe_null(int flag) {
    if (flag) return NULL;
    return (int *)malloc(16);
}
char *get_env_input() {
    return getenv("USER_INPUT");
}
int get_tainted_int() {
    return atoi(getenv("N"));
}
int get_const_zero() {
    return 0;
}
char *forward_param(char *s) {
    return s;
}
void guarded_post_deref() {
    int *p = maybe_null(1);
    if (p != NULL) {
        *p = 1;
    }
}
void reassigned_post_deref() {
    int x = 5;
    int *p = maybe_null(1);
    p = &x;
    *p = 1;
}
void guarded_post_div() {
    int d = get_const_zero();
    if (d == 0) return;
    int r = 100 / d;
}
"#;
        let sum = summarize("c", c_src);
        assert_eq!(find_fn(&sum, "maybe_null").ret_effect, RetEffect::MayBeNull);
        assert_eq!(
            find_fn(&sum, "get_env_input").ret_effect,
            RetEffect::TaintedSource
        );
        assert_eq!(
            find_fn(&sum, "get_tainted_int").ret_effect,
            RetEffect::TaintedInt
        );
        assert_eq!(
            find_fn(&sum, "get_const_zero").ret_effect,
            RetEffect::ConstInt(0)
        );
        assert_eq!(
            find_fn(&sum, "forward_param").ret_effect,
            RetEffect::ParamForward(0)
        );

        let fg = find_fn(&sum, "guarded_post_deref");
        assert!(
            fg.calls[0].post_deref_locals.is_empty(),
            "null-checked post-call deref must NOT appear in post_deref_locals: {:?}",
            fg.calls[0].post_deref_locals
        );

        let fr = find_fn(&sum, "reassigned_post_deref");
        assert!(
            fr.calls[0].post_deref_locals.is_empty(),
            "reassigned local must NOT appear in earlier call's post_deref_locals: {:?}",
            fr.calls[0].post_deref_locals
        );

        let fd = find_fn(&sum, "guarded_post_div");
        assert!(
            fd.calls[0].post_div_locals.is_empty(),
            "zero-checked post-call div must NOT appear in post_div_locals: {:?}",
            fd.calls[0].post_div_locals
        );
    }

    #[test]
    fn test_utf8_truncation_and_overflow_safety() {
        let emoji = "🔥".repeat(200);
        let trunc = truncate_utf8(&emoji, MAX_SUMMARY_STR_LEN);
        assert!(trunc.len() <= MAX_SUMMARY_STR_LEN);
        assert!(trunc.is_char_boundary(trunc.len()));

        let php_utf8 = format!("<?php\nfunction tag($s) {{ return \"{emoji}\" . $s; }}\n?>");
        let sum = summarize("php", &php_utf8);
        let f = find_fn(&sum, "tag");
        assert_eq!(f.num_params, 1);
    }
}
