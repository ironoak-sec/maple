//! Language-agnostic HIR -> Maple Micro-IR compiler.
//!
//! Operates strictly on [`ironoak_hir::HirFile`] / [`ironoak_hir::HirStmt`] / [`ironoak_hir::HirExpr`]
//! with ZERO raw CST dependencies and ZERO third-party library `if`-trees.
//! All external API contracts are dispatched declaratively via [`crate::catalog`], all
//! regex/charset algebra via [`crate::charset`], and all template XSS proofs via
//! [`maple_verify::verify_template_xss`].

use std::collections::{HashMap, HashSet};
use std::hash::Hash;

use ironoak_hir::{
    AssignOp, BinOp, HirArg, HirClass, HirExpr, HirField, HirFile, HirFn, HirImport, HirLiteral,
    HirParam, HirStmt, HirTarget, HirTemplatePart, Span, UnaryOp,
};
use maple_abi::{
    ALL_INJECTION_HAZ, BIN_ADD, BIN_AND, BIN_DIV, BIN_EQ, BIN_GE, BIN_GT, BIN_LE, BIN_LT, BIN_MOD,
    BIN_MUL, BIN_NE, BIN_OR, BIN_SUB, BIN_XOR, BIT_CLI_ARG, BIT_FILE_INPUT, BIT_HTTP_BODY,
    BIT_HTTP_PARAM, CONST_TOP_VAL, HAZ_CMDI, HAZ_MEM_OOB, HAZ_PATH, HAZ_REDIRECT, HAZ_SSRF,
    HAZ_XSS, INT_CHECK_IN_BOUNDS, INT_CHECK_NONZERO, INT_CHECK_SIZE_LE, MAPLE_MAX_PARAMS,
    MAPLE_NO_BLOCK, MERGE_STR_CONCAT, MapleBlock, MapleCharSet128, MapleInst, OP_ARG,
    OP_BRANCH_CONST, OP_CALL_SUMMARY, OP_CHARSET_GUARD, OP_CHARSET_INTERSECT, OP_CONST_BINOP,
    OP_COPY, OP_GUARD_SANITIZE, OP_INT_CHECK, OP_KILL, OP_LOAD_KEY, OP_MERGE, OP_RETURN,
    OP_SANITIZE, OP_SINK, OP_SOURCE, OP_STORE_FIELD_SUMMARY, OP_STORE_KEY, OP_TYPESTATE,
    TS_ALLOCATED, TS_DESER_SAFE, TS_FIXED_BUF, TS_FREED, TS_MAYBE_NULL, TS_OP_CHECK, TS_OP_CLEAR,
    TS_OP_SET, TS_PTR_OFFSET, TS_URL_VALIDATED, TS_XML_UNSAFE, fnv1a_56, pack_const_int,
    pack_const_str, param_tag_bit,
};
use maple_verify::{SinkVerdict, verify_template_xss};

use crate::catalog::{
    CharsetEffect, SinkRule, TS_XML_HARDENED, TypestateAction, is_entrypoint_fn,
    is_hardcoded_secret_assignment, is_non_exec_for_zero_catalog, is_prepared_param_setter,
    is_pure_predicate_or_numeric, is_request_param, is_reversible_decoder, is_shell_binary,
    is_string_view_passthrough, is_tls_disable_kv, is_typed_scalar_safe, lookup_direct_call,
    lookup_field_sink, lookup_index_sink, lookup_sanitizer, lookup_sink, lookup_source_call,
    lookup_source_expr, lookup_template_rule, lookup_typestate,
};
use crate::charset::{
    charset_for_literal_allowlist, charset_for_php_html_escape, charset_for_regex_strip_for_lang,
    charset_for_removed_substring, compile_anchored_regex_charset_for_lang,
    hazards_cleared_by_charset, regex_newline_is_trailing_only_for_lang,
};
use crate::host_context::HtmlHostContextMap;
use crate::mnet::{CallContextFeatures, MnetProposal, propose_contract, scan_arg_shapes};

const MAX_FUNC_VARS: u16 = 4096;
const MAX_HOLES: usize = 8;
const NUMERIC_CHARSET: MapleCharSet128 = MapleCharSet128::digits().with_byte(b'-').with_byte(b'.');
/// Compiler-internal typestate bit for fluent shell command builders (`Command::new("sh")`, etc.).
const TS_SHELL_CMD: u64 = 1u64 << 49;

// -----------------------------------------------------------------------------
// Public Output IR Types
// -----------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct LoweredFile {
    pub file_id: u32,
    pub language: &'static str,
    pub path: String,
    pub imports: Vec<HirImport>,
    pub functions: Vec<LoweredFunction>,
    pub direct_findings: Vec<DirectFinding>,
    /// Sink sites `(rule_id, (start_byte, end_byte))` formally certified noninterferent
    /// (safe) by Maple-MVM live differential execution.
    pub certified_safe: Vec<(u32, (u32, u32))>,
    /// Compact bi-abductive file summary extracted by Maple-MVM for whole-repo IPC.
    pub vm_summary: Option<maple_vm::VmFileSummary>,
}

#[derive(Clone, Debug)]
pub struct LoweredFunction {
    pub file_id: u32,
    pub language: &'static str,
    pub name: String,
    pub qualified_name: String,
    pub class_name: Option<String>,
    pub is_entrypoint: bool,
    pub is_test: bool,
    pub has_body: bool,
    pub has_explicit_source: bool,
    pub span: (u32, u32),
    pub num_params: u32,
    pub num_vars: u16,
    pub param_names: Vec<String>,
    pub param_types: Vec<Option<String>>,
    pub blocks: Vec<MapleBlock>,
    pub insts: Vec<MapleInst>,
    pub inst_spans: Vec<(u32, u32)>,
    pub charset_masks: Vec<MapleCharSet128>,
    pub call_sites: Vec<PendingCallSite>,
    pub sink_meta: HashMap<u32, SinkMeta>,
    /// Speculative external-call taint propagation merges keyed by `call_inst_idx`,
    /// neutralized to `OP_NOP` by `linker.rs` whenever `call_inst_idx` resolves internally.
    pub speculative_merge_insts: HashMap<u32, Vec<u32>>,
    /// Unresolved external call arguments carrying dynamic embedded-language templates
    /// (verified in Pass 3 via `maple_verify::detect_and_prove_embedded_shape`).
    pub zero_catalog_sinks: Vec<ZeroCatalogSink>,
    pub direct_findings: Vec<DirectFinding>,
    pub has_leak_check_vars: Vec<(u16, (u32, u32))>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroCatalogSink {
    pub call_inst_idx: u32,
    pub arg_var: u16,
    pub template: String,
    pub const_skeleton: String,
    pub holes: Vec<(u8, u16)>,
    pub trailing_only_nl: bool,
    pub span: (u32, u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SinkMeta {
    pub rule_id: u32,
    pub secondary_lang: Option<&'static str>,
    pub template: Option<String>,
    pub holes: Vec<(u8, u16)>,
    pub is_html_escaped: bool,
    pub trailing_only_nl: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PendingCallSite {
    pub inst_idx: u32,
    pub callee_name: String,
    pub receiver_type: Option<String>,
    pub arg_vars: Vec<u16>,
    pub dst_var: u16,
    pub span: (u32, u32),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectFinding {
    pub rule_id: u32,
    pub span: (u32, u32),
    pub message: String,
}

// -----------------------------------------------------------------------------
// Top-Level File Compilation Entrypoint
// -----------------------------------------------------------------------------

/// Compiles a unified [`HirFile`] into a [`LoweredFile`] of Micro-IR CFGs.
pub fn lower_hir_file(file_id: u32, path: &str, hir: &HirFile) -> LoweredFile {
    lower_hir_file_with_host(file_id, path, hir, None)
}

/// Compiles a unified [`HirFile`] into a [`LoweredFile`] with optional host-document
/// HTML5 context lifting (Primitive C).
pub fn lower_hir_file_with_host(
    file_id: u32,
    path: &str,
    hir: &HirFile,
    host_ctx: Option<&HtmlHostContextMap>,
) -> LoweredFile {
    let module_consts = collect_unique_module_consts(&hir.consts);
    let registered_handlers = collect_route_handlers(hir);
    let mut imports = hir.imports.clone();
    let mut functions = Vec::new();
    let mut direct_findings = Vec::new();

    for (name, lit) in &hir.consts {
        if let HirLiteral::Str(s) = lit
            && is_hardcoded_secret_assignment(name, s)
        {
            direct_findings.push(DirectFinding {
                rule_id: 21,
                span: (0, 0),
                message: format!("Hardcoded secret assigned to constant `{name}`."),
            });
        }
    }

    for func in &hir.functions {
        compile_fn_into(
            file_id,
            hir.language,
            func,
            None,
            &[],
            &registered_handlers,
            &module_consts,
            host_ctx,
            &mut functions,
            &mut imports,
        );
    }

    for cls in &hir.classes {
        compile_class_into(
            file_id,
            hir.language,
            cls,
            &registered_handlers,
            &module_consts,
            host_ctx,
            &mut functions,
            &mut imports,
        );
    }

    if !hir.top_stmts.is_empty() {
        let start = hir.top_stmts.first().map_or(0, |s| s.span().start);
        let end = hir.top_stmts.last().map_or(0, |s| s.span().end);
        let module_fn = HirFn {
            name: "<module>".to_string(),
            class_name: None,
            params: Vec::new(),
            return_ty: None,
            annotations: Vec::new(),
            is_method: false,
            is_constructor: false,
            is_async: false,
            is_test: false,
            body: hir.top_stmts.clone(),
            span: Span::new(start, end),
        };
        let is_script_entry = matches!(
            hir.language,
            "python" | "javascript" | "typescript" | "php" | "php_only" | "ruby" | "bash"
        );
        let mut compiler = FnCompiler::new(
            file_id,
            hir.language,
            &module_fn,
            "<module>".to_string(),
            None,
            &[],
            is_script_entry,
            &module_consts,
            host_ctx,
        );
        compiler.compile_body(&module_fn.body);
        let (main_fn, nested, syn_imps) = compiler.finish();
        functions.push(main_fn);
        functions.extend(nested);
        imports.extend(syn_imps);
    }

    LoweredFile {
        file_id,
        language: hir.language,
        path: path.to_string(),
        imports,
        functions,
        direct_findings,
        certified_safe: Vec::new(),
        vm_summary: None,
    }
}

/// Collects module-level constants, excluding conflicting multi-definition names (Law 11).
fn collect_unique_module_consts(consts: &[(String, HirLiteral)]) -> HashMap<String, HirLiteral> {
    let mut counts: HashMap<&str, usize> = HashMap::new();
    for (k, _) in consts {
        *counts.entry(k.as_str()).or_insert(0) += 1;
    }
    consts
        .iter()
        .filter(|(k, _)| counts.get(k.as_str()).copied() == Some(1))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect()
}

/// Pre-scans route-registration calls (e.g. `app.get("/path", handler)`, `http.HandleFunc("/p", fn)`)
/// so referenced callback handlers are marked as entrypoints when compiled.
fn collect_route_handlers(hir: &HirFile) -> HashSet<String> {
    let mut out = HashSet::new();
    collect_route_handlers_stmts(&hir.top_stmts, &mut out);
    for f in &hir.functions {
        collect_route_handlers_stmts(&f.body, &mut out);
    }
    for c in &hir.classes {
        for m in &c.methods {
            collect_route_handlers_stmts(&m.body, &mut out);
        }
    }
    out
}

fn is_route_registration_call(leaf_low: &str, args: &[HirArg]) -> bool {
    let is_verb = matches!(
        leaf_low,
        "get"
            | "post"
            | "put"
            | "delete"
            | "patch"
            | "head"
            | "options"
            | "all"
            | "route"
            | "handle"
            | "handlefunc"
            | "add_url_rule"
    );
    if !is_verb || args.len() < 2 {
        return false;
    }
    if matches!(leaf_low, "handlefunc" | "add_url_rule") {
        return true;
    }
    matches!(
        &args[0].value,
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } if s.starts_with('/')
    )
}

fn collect_route_handlers_stmts(stmts: &[HirStmt], out: &mut HashSet<String>) {
    for s in stmts {
        match s {
            HirStmt::Expr { expr, .. }
            | HirStmt::VarDecl {
                init: Some(expr), ..
            }
            | HirStmt::Assign { value: expr, .. } => collect_route_handlers_expr(expr, out),
            HirStmt::Block { stmts, .. } => collect_route_handlers_stmts(stmts, out),
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_route_handlers_stmts(then_body, out);
                collect_route_handlers_stmts(else_body, out);
            }
            _ => {}
        }
    }
}

fn collect_route_handlers_expr(expr: &HirExpr, out: &mut HashSet<String>) {
    if let HirExpr::Call { callee, args, .. } = expr {
        let (_, leaf, _) = decompose_callee(callee);
        if is_route_registration_call(&leaf.to_ascii_lowercase(), args) {
            for a in args.iter().skip(1) {
                if let HirExpr::Ident { name, .. } = &a.value {
                    out.insert(name.to_ascii_lowercase());
                } else if let HirExpr::Field { field, .. } = &a.value {
                    out.insert(field.to_ascii_lowercase());
                }
            }
        }
        collect_route_handlers_expr(callee, out);
        for a in args {
            collect_route_handlers_expr(&a.value, out);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn compile_class_into(
    file_id: u32,
    language: &'static str,
    cls: &HirClass,
    registered_handlers: &HashSet<String>,
    module_consts: &HashMap<String, HirLiteral>,
    host_ctx: Option<&HtmlHostContextMap>,
    out: &mut Vec<LoweredFunction>,
    imports: &mut Vec<HirImport>,
) {
    let class_is_test = cls.bases.iter().any(|b| {
        let low = b.to_ascii_lowercase();
        low.ends_with("testcase") || low.ends_with("unittest")
    }) || cls
        .annotations
        .iter()
        .any(|a| a.to_ascii_lowercase().contains("test"));

    for method in &cls.methods {
        let mut m = method.clone();
        if class_is_test && m.name.starts_with("test") {
            m.is_test = true;
        }
        let mut all_anns = cls.annotations.clone();
        all_anns.extend(m.annotations.clone());
        m.annotations = all_anns;
        compile_fn_into(
            file_id,
            language,
            &m,
            Some(&cls.name),
            &cls.fields,
            registered_handlers,
            module_consts,
            host_ctx,
            out,
            imports,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn compile_fn_into(
    file_id: u32,
    language: &'static str,
    func: &HirFn,
    class_name: Option<&str>,
    class_fields: &[HirField],
    registered_handlers: &HashSet<String>,
    module_consts: &HashMap<String, HirLiteral>,
    host_ctx: Option<&HtmlHostContextMap>,
    out: &mut Vec<LoweredFunction>,
    imports: &mut Vec<HirImport>,
) {
    let cls = class_name.or(func.class_name.as_deref());
    let qname = match cls {
        Some(c) => format!("{c}::{}", func.name),
        None => func.name.clone(),
    };
    let param_meta: Vec<(String, Option<String>, Vec<String>)> = func
        .params
        .iter()
        .map(|p| (p.name.clone(), p.ty.clone(), p.annotations.clone()))
        .collect();
    let is_entry = is_entrypoint_fn(language, &func.name, &func.annotations, &param_meta)
        || registered_handlers.contains(&func.name.to_ascii_lowercase());

    let mut compiler = FnCompiler::new(
        file_id,
        language,
        func,
        qname,
        cls.map(str::to_string),
        class_fields,
        is_entry,
        module_consts,
        host_ctx,
    );
    compiler.compile_body(&func.body);
    let (lowered, nested, syn_imps) = compiler.finish();
    out.push(lowered);
    out.extend(nested);
    imports.extend(syn_imps);
}

// -----------------------------------------------------------------------------
// Internal Compiler Data Structures
// -----------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
struct TemplateVal {
    text: String,
    holes: Vec<(u8, u16)>,
}

impl TemplateVal {
    fn from_literal(s: String) -> Self {
        Self {
            text: s,
            holes: Vec::new(),
        }
    }

    fn from_var(var: u16) -> Self {
        Self {
            text: "__MAPLE_H0__".to_string(),
            holes: vec![(0, var)],
        }
    }

    fn concat(&self, other: &Self) -> Self {
        let mut text = self.text.clone();
        let mut holes = self.holes.clone();
        let mut other_text = other.text.clone();
        for &(old_id, var) in &other.holes {
            if holes.len() >= MAX_HOLES {
                break;
            }
            let new_id = holes.len() as u8;
            if old_id != new_id {
                other_text = other_text.replace(
                    &format!("__MAPLE_H{old_id}__"),
                    &format!("__MAPLE_H{new_id}__"),
                );
            }
            holes.push((new_id, var));
        }
        text.push_str(&other_text);
        Self { text, holes }
    }
}

#[derive(Clone, Debug, Default)]
struct FlowState {
    const_ints: HashMap<u16, i64>,
    const_bools: HashMap<u16, bool>,
    const_strs: HashMap<u16, String>,
    const_regexes: HashMap<u16, String>,
    const_allowlists: HashMap<u16, Vec<String>>,
    /// Exact element variable IDs for small locally constructed lists (`ArrayList`, `[]`)
    /// so `list.add`/`remove(const)`/`get(const)` are element-sensitive while dynamic indexing
    /// falls back to whole-list merged taint.
    list_elems: HashMap<u16, Vec<u16>>,
    var_templates: HashMap<u16, TemplateVal>,
    var_types: HashMap<u16, String>,
    copy_alias: HashMap<u16, u16>,
    var_pre_strip_var: HashMap<u16, u16>,
    var_stripped_chars: HashMap<u16, MapleCharSet128>,
    var_html_escaped: HashSet<u16>,
    var_trailing_nl: HashSet<u16>,
    var_canonical_path_src: HashMap<u16, u16>,
    /// Relational path confinement base (`canon(join(base, rel)) ⊆ base`): tracks `base`
    /// separately so clearing `HAZ_PATH` on `rel` does not lose `base`'s taint (Law 12).
    var_confined_base: HashMap<u16, u16>,
    var_url_parsed_from: HashMap<u16, u16>,
    buf_cap_vars: HashMap<u16, u16>,
    /// Dual-lattice typestate: MUST-safe bits (AND-joined across branches).
    ts_must_safe: HashMap<u16, u64>,
    /// Dual-lattice typestate: MAY-unsafe bits (OR-joined across branches).
    ts_may_unsafe: HashMap<u16, u64>,
    /// Union-merged heap allocation origins (`var -> alloc temp var IDs`) for sound escape/free tracking across branches.
    alloc_origins: HashMap<u16, Vec<u16>>,
    /// Lifted closure bindings: local var -> (closure qualified name, captured outer vars).
    closure_bindings: HashMap<u16, (String, Vec<u16>)>,
}

impl FlowState {
    fn invalidate_var(&mut self, v: u16) {
        self.const_ints.remove(&v);
        self.const_bools.remove(&v);
        self.const_strs.remove(&v);
        self.const_regexes.remove(&v);
        self.const_allowlists.remove(&v);
        self.list_elems.remove(&v);
        self.var_templates.remove(&v);
        self.copy_alias.remove(&v);
        self.var_pre_strip_var.remove(&v);
        self.var_stripped_chars.remove(&v);
        self.var_html_escaped.remove(&v);
        self.var_trailing_nl.remove(&v);
        self.var_canonical_path_src.remove(&v);
        self.var_confined_base.remove(&v);
        self.var_url_parsed_from.remove(&v);
        self.closure_bindings.remove(&v);
        self.copy_alias.retain(|_, &mut target| target != v);
    }

    fn copy_meta(&mut self, src: u16, dst: u16) {
        if src == dst {
            return;
        }
        self.invalidate_var(dst);
        copy_entry(&mut self.const_ints, src, dst);
        copy_entry(&mut self.const_bools, src, dst);
        copy_entry(&mut self.const_strs, src, dst);
        copy_entry(&mut self.const_regexes, src, dst);
        copy_entry(&mut self.const_allowlists, src, dst);
        copy_entry(&mut self.list_elems, src, dst);
        copy_entry(&mut self.var_templates, src, dst);
        copy_entry(&mut self.var_types, src, dst);
        copy_entry(&mut self.var_pre_strip_var, src, dst);
        copy_entry(&mut self.var_stripped_chars, src, dst);
        copy_entry(&mut self.var_canonical_path_src, src, dst);
        copy_entry(&mut self.var_confined_base, src, dst);
        copy_entry(&mut self.var_url_parsed_from, src, dst);
        copy_entry(&mut self.buf_cap_vars, src, dst);
        copy_entry(&mut self.ts_must_safe, src, dst);
        copy_entry(&mut self.ts_may_unsafe, src, dst);
        copy_entry(&mut self.alloc_origins, src, dst);
        copy_entry(&mut self.closure_bindings, src, dst);
        if self.var_html_escaped.contains(&src) {
            self.var_html_escaped.insert(dst);
        }
        if self.var_trailing_nl.contains(&src) {
            self.var_trailing_nl.insert(dst);
        }
        let root = self.resolve_alias(src);
        if root != dst {
            self.copy_alias.insert(dst, root);
        }
    }

    fn resolve_alias(&self, mut v: u16) -> u16 {
        for _ in 0..16 {
            match self.copy_alias.get(&v) {
                Some(&p) if p != v => v = p,
                _ => break,
            }
        }
        v
    }
}

fn copy_entry<V: Clone>(map: &mut HashMap<u16, V>, src: u16, dst: u16) {
    if let Some(val) = map.get(&src).cloned() {
        map.insert(dst, val);
    }
}

fn intersect_map<K: Copy + Eq + Hash, V: Clone + PartialEq>(
    a: &HashMap<K, V>,
    b: &HashMap<K, V>,
) -> HashMap<K, V> {
    a.iter()
        .filter(|&(k, v)| b.get(k) == Some(v))
        .map(|(&k, v)| (k, v.clone()))
        .collect()
}

/// Sound branch merge: intersection/AND-join for constants & `ts_must_safe`, union/OR-join for `ts_may_unsafe`.
fn merge_snapshots(a: &FlowState, b: &FlowState) -> FlowState {
    let mut ts_must_safe = HashMap::new();
    for (&k, &ma) in &a.ts_must_safe {
        if let Some(&mb) = b.ts_must_safe.get(&k)
            && (ma & mb) != 0
        {
            ts_must_safe.insert(k, ma & mb);
        }
    }
    let mut ts_may_unsafe = a.ts_may_unsafe.clone();
    for (&k, &mb) in &b.ts_may_unsafe {
        *ts_may_unsafe.entry(k).or_insert(0) |= mb;
    }
    let mut alloc_origins = a.alloc_origins.clone();
    for (&k, vb) in &b.alloc_origins {
        let entry = alloc_origins.entry(k).or_default();
        for &orig in vb {
            if !entry.contains(&orig) {
                entry.push(orig);
            }
        }
    }
    let mut var_stripped_chars = HashMap::new();
    for (&k, &cs_a) in &a.var_stripped_chars {
        if let Some(&cs_b) = b.var_stripped_chars.get(&k) {
            let inter = cs_a.intersect(cs_b);
            if !inter.is_empty() {
                var_stripped_chars.insert(k, inter);
            }
        }
    }
    FlowState {
        const_ints: intersect_map(&a.const_ints, &b.const_ints),
        const_bools: intersect_map(&a.const_bools, &b.const_bools),
        const_strs: intersect_map(&a.const_strs, &b.const_strs),
        const_regexes: intersect_map(&a.const_regexes, &b.const_regexes),
        const_allowlists: intersect_map(&a.const_allowlists, &b.const_allowlists),
        list_elems: intersect_map(&a.list_elems, &b.list_elems),
        var_templates: intersect_map(&a.var_templates, &b.var_templates),
        var_types: intersect_map(&a.var_types, &b.var_types),
        copy_alias: intersect_map(&a.copy_alias, &b.copy_alias),
        var_pre_strip_var: intersect_map(&a.var_pre_strip_var, &b.var_pre_strip_var),
        var_stripped_chars,
        var_html_escaped: a
            .var_html_escaped
            .intersection(&b.var_html_escaped)
            .copied()
            .collect(),
        var_trailing_nl: a
            .var_trailing_nl
            .intersection(&b.var_trailing_nl)
            .copied()
            .collect(),
        var_canonical_path_src: intersect_map(&a.var_canonical_path_src, &b.var_canonical_path_src),
        var_confined_base: intersect_map(&a.var_confined_base, &b.var_confined_base),
        var_url_parsed_from: intersect_map(&a.var_url_parsed_from, &b.var_url_parsed_from),
        buf_cap_vars: intersect_map(&a.buf_cap_vars, &b.buf_cap_vars),
        ts_must_safe,
        ts_may_unsafe,
        alloc_origins,
        closure_bindings: intersect_map(&a.closure_bindings, &b.closure_bindings),
    }
}

#[derive(Clone, Debug)]
struct BlockBuf {
    insts: Vec<(MapleInst, (u32, u32))>,
    succ_true: u32,
    succ_false: u32,
    terminated: bool,
}

impl BlockBuf {
    fn new() -> Self {
        Self {
            insts: Vec::new(),
            succ_true: MAPLE_NO_BLOCK,
            succ_false: MAPLE_NO_BLOCK,
            terminated: false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SwitchArmConstMatch {
    Matched,
    NotMatched,
    Unknown,
}

#[derive(Clone, Debug)]
enum GuardAction {
    Charset {
        var: u16,
        charset: MapleCharSet128,
        clear_hazards: u64,
        trailing_only_nl: bool,
    },
    Sanitize {
        var: u16,
        clear_hazards: u64,
    },
    PathContain {
        var: u16,
        base_var: Option<u16>,
    },
    ClearTypestate {
        var: u16,
        mask: u64,
    },
}

// -----------------------------------------------------------------------------
// Function Compiler (`FnCompiler`)
// -----------------------------------------------------------------------------

type InstLoc = (u32, u32);

struct FnCompiler<'a> {
    file_id: u32,
    language: &'static str,
    name: String,
    qualified_name: String,
    class_name: Option<String>,
    is_entrypoint: bool,
    is_test: bool,
    has_body: bool,
    has_explicit_source: bool,
    span: (u32, u32),
    num_params: u32,
    param_names: Vec<String>,
    param_types: Vec<Option<String>>,
    field_types: HashMap<String, String>,
    blocks: Vec<BlockBuf>,
    cur_block: u32,
    var_table: HashMap<String, u16>,
    next_var: u16,
    charset_masks: Vec<MapleCharSet128>,
    pending_calls: Vec<(u32, u32, PendingCallSite)>,
    pending_sinks: Vec<(u32, u32, SinkMeta)>,
    pending_speculative_merges: Vec<(u32, u32, Vec<InstLoc>)>,
    pending_zero_sinks: Vec<(u32, u32, ZeroCatalogSink)>,
    synthetic_imports: Vec<HirImport>,
    direct_findings: Vec<DirectFinding>,
    alloc_vars: Vec<(u16, (u32, u32))>,
    escaped_allocs: HashSet<u16>,
    state: FlowState,
    loop_stack: Vec<u32>,
    /// Stack of active loop/switch `break` exit collectors (`(block_id, flow_state)`).
    break_exits: Vec<Vec<(u32, FlowState)>>,
    nested_fns: Vec<LoweredFunction>,
    closure_counter: u32,
    module_consts: &'a HashMap<String, HirLiteral>,
    host_ctx: Option<&'a HtmlHostContextMap>,
}

impl<'a> FnCompiler<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        file_id: u32,
        language: &'static str,
        func: &HirFn,
        qualified_name: String,
        class_name: Option<String>,
        class_fields: &[HirField],
        is_entrypoint: bool,
        module_consts: &'a HashMap<String, HirLiteral>,
        host_ctx: Option<&'a HtmlHostContextMap>,
    ) -> Self {
        let mut field_types = HashMap::new();
        for fld in class_fields {
            if let Some(ty) = &fld.ty {
                field_types.insert(fld.name.clone(), ty.clone());
            } else if let Some(HirExpr::Call {
                callee,
                is_new: true,
                ..
            }) = &fld.init
            {
                let (_, leaf, _) = decompose_callee(callee);
                if !leaf.is_empty() {
                    field_types.insert(fld.name.clone(), leaf);
                }
            }
        }
        let mut compiler = Self {
            file_id,
            language,
            name: func.name.clone(),
            qualified_name,
            class_name,
            is_entrypoint,
            is_test: func.is_test,
            has_body: !func.body.is_empty(),
            has_explicit_source: false,
            span: (func.span.start, func.span.end),
            num_params: func.params.len() as u32,
            param_names: func.params.iter().map(|p| p.name.clone()).collect(),
            param_types: func.params.iter().map(|p| p.ty.clone()).collect(),
            field_types,
            blocks: vec![BlockBuf::new()],
            cur_block: 0,
            var_table: HashMap::new(),
            next_var: 0,
            charset_masks: Vec::new(),
            pending_calls: Vec::new(),
            pending_sinks: Vec::new(),
            pending_speculative_merges: Vec::new(),
            pending_zero_sinks: Vec::new(),
            synthetic_imports: Vec::new(),
            direct_findings: Vec::new(),
            alloc_vars: Vec::new(),
            escaped_allocs: HashSet::new(),
            state: FlowState::default(),
            loop_stack: Vec::new(),
            break_exits: Vec::new(),
            nested_fns: Vec::new(),
            closure_counter: 0,
            module_consts,
            host_ctx,
        };
        compiler.init_params(&func.params, func.span);
        compiler
    }

    // --- Compact 1-Line Instruction Emitter Helpers ---

    #[allow(clippy::too_many_arguments)]
    fn emit_op(
        &mut self,
        op: u8,
        aux: u8,
        dst: u16,
        src1: u16,
        src2: u16,
        imm: u64,
        sp: (u32, u32),
    ) -> (u32, u32) {
        let blk = &mut self.blocks[self.cur_block as usize];
        let local_idx = blk.insts.len() as u32;
        blk.insts.push((
            MapleInst {
                op,
                aux,
                dst,
                src1,
                src2,
                imm,
            },
            sp,
        ));
        (self.cur_block, local_idx)
    }

    fn emit_kill(&mut self, dst: u16, val: i64, sp: (u32, u32)) {
        self.emit_op(OP_KILL, 0, dst, 0, 0, val as u64, sp);
    }

    fn emit_copy(&mut self, dst: u16, src1: u16, sp: (u32, u32)) {
        self.emit_op(OP_COPY, 0, dst, src1, 0, 0, sp);
    }

    fn emit_source(&mut self, dst: u16, mask: u64, sp: (u32, u32)) {
        let full = if (mask & ALL_INJECTION_HAZ) != 0 {
            mask | HAZ_MEM_OOB
        } else {
            mask
        };
        self.emit_op(OP_SOURCE, 0, dst, 0, 0, full, sp);
    }

    fn emit_merge(&mut self, aux: u8, dst: u16, src1: u16, src2: u16, sp: (u32, u32)) {
        self.emit_op(OP_MERGE, aux, dst, src1, src2, 0, sp);
    }

    fn emit_san(&mut self, dst: u16, src1: u16, clear_mask: u64, sp: (u32, u32)) {
        self.emit_op(OP_SANITIZE, 0, dst, src1, 0, clear_mask, sp);
    }

    fn emit_guard_san(&mut self, var: u16, clear_mask: u64, sp: (u32, u32)) {
        self.emit_op(OP_GUARD_SANITIZE, 0, 0, var, 0, clear_mask, sp);
    }

    fn emit_cs_inter(&mut self, dst: u16, src1: u16, cs: MapleCharSet128, sp: (u32, u32)) {
        let idx = self.intern_charset(cs);
        self.emit_op(OP_CHARSET_INTERSECT, 0, dst, src1, 0, idx, sp);
    }

    fn emit_ts(&mut self, aux: u8, dst: u16, src1: u16, mask: u64, sp: (u32, u32)) {
        self.emit_op(OP_TYPESTATE, aux, dst, src1, 0, mask, sp);
    }

    fn mark_escaped(&mut self, v: u16) {
        self.escaped_allocs.insert(v);
        self.escaped_allocs.insert(self.state.resolve_alias(v));
        if let Some(origs) = self.state.alloc_origins.get(&v) {
            for &o in origs {
                self.escaped_allocs.insert(o);
            }
        }
    }

    fn alloc_var(&mut self) -> u16 {
        if self.next_var < MAX_FUNC_VARS - 1 {
            let v = self.next_var;
            self.next_var += 1;
            v
        } else {
            MAX_FUNC_VARS - 1
        }
    }

    fn alloc_clean(&mut self, val: i64, sp: (u32, u32)) -> u16 {
        let v = self.alloc_var();
        self.emit_kill(v, val, sp);
        v
    }

    fn init_params(&mut self, params: &[HirParam], fn_span: Span) {
        let sp = (fn_span.start, fn_span.end);
        for (idx, param) in params.iter().enumerate() {
            let v = self.alloc_var();
            self.var_table.insert(param.name.clone(), v);
            if let Some(ty) = &param.ty {
                self.state.var_types.insert(v, ty.clone());
                if is_typed_scalar_safe(self.language, ty) {
                    self.emit_kill(v, CONST_TOP_VAL, sp);
                    continue;
                }
            }
            let mut mask = if idx < MAPLE_MAX_PARAMS {
                param_tag_bit(idx as u8) | ALL_INJECTION_HAZ
            } else {
                ALL_INJECTION_HAZ
            };
            let is_c_argv = matches!(self.language, "c" | "cpp")
                && self.name == "main"
                && (param.name == "argv" || param.ty.as_deref().is_some_and(|t| t.contains('*')));
            if is_c_argv {
                mask |= BIT_CLI_ARG;
            } else if self.is_entrypoint
                || is_request_param(self.language, param.ty.as_deref(), &param.annotations)
            {
                let low = param.name.to_ascii_lowercase();
                if !matches!(
                    low.as_str(),
                    "self" | "this" | "cls" | "res" | "resp" | "response" | "w" | "out"
                ) {
                    mask |= BIT_HTTP_PARAM;
                }
            }
            self.emit_source(v, mask, sp);
        }
    }

    fn get_or_alloc_var(&mut self, name: &str) -> u16 {
        if let Some(&v) = self.var_table.get(name) {
            return v;
        }
        let v = self.alloc_var();
        self.var_table.insert(name.to_string(), v);
        if let Some(ty) = self.field_types.get(name).cloned() {
            self.state.var_types.insert(v, ty);
        }
        if let Some(lit) = self.module_consts.get(name) {
            match lit {
                HirLiteral::Int(i) => {
                    self.emit_kill(v, pack_const_int(*i), self.span);
                    self.state.const_ints.insert(v, *i);
                }
                HirLiteral::Bool(b) => {
                    self.emit_kill(v, pack_const_int(i64::from(*b)), self.span);
                    self.state.const_bools.insert(v, *b);
                }
                HirLiteral::Str(s) => {
                    self.emit_kill(v, pack_const_str(fnv1a_56(s.as_bytes())), self.span);
                    self.state.const_strs.insert(v, s.clone());
                    self.state
                        .var_templates
                        .insert(v, TemplateVal::from_literal(s.clone()));
                }
                HirLiteral::Regex { pattern, flags } => {
                    self.state
                        .const_regexes
                        .insert(v, format_regex_with_flags(pattern, flags));
                }
                _ => {}
            }
        }
        v
    }

    fn intern_charset(&mut self, cs: MapleCharSet128) -> u64 {
        if let Some(pos) = self.charset_masks.iter().position(|&c| c == cs) {
            return pos as u64;
        }
        let idx = self.charset_masks.len() as u64;
        self.charset_masks.push(cs);
        idx
    }

    fn new_block(&mut self) -> u32 {
        let id = self.blocks.len() as u32;
        self.blocks.push(BlockBuf::new());
        id
    }

    fn switch_to(&mut self, blk: u32) {
        self.cur_block = blk;
    }

    fn set_jump(&mut self, target: u32) {
        let blk = &mut self.blocks[self.cur_block as usize];
        if !blk.terminated {
            blk.succ_true = target;
            blk.succ_false = MAPLE_NO_BLOCK;
            blk.terminated = true;
        }
    }

    fn set_branch(&mut self, cond_var: u16, t_blk: u32, f_blk: u32, sp: (u32, u32)) {
        if !self.blocks[self.cur_block as usize].terminated {
            self.emit_op(OP_BRANCH_CONST, 0, 0, cond_var, 0, 0, sp);
            let blk = &mut self.blocks[self.cur_block as usize];
            blk.succ_true = t_blk;
            blk.succ_false = f_blk;
            blk.terminated = true;
        }
    }

    fn is_cur_terminated(&self) -> bool {
        self.blocks[self.cur_block as usize].terminated
    }

    fn compile_body(&mut self, stmts: &[HirStmt]) {
        for stmt in stmts {
            if self.is_cur_terminated() {
                break;
            }
            self.lower_stmt(stmt);
        }
    }

    fn finish(self) -> (LoweredFunction, Vec<LoweredFunction>, Vec<HirImport>) {
        let mut flat_blocks = Vec::with_capacity(self.blocks.len());
        let mut flat_insts = Vec::new();
        let mut flat_spans = Vec::new();
        let mut blk_offsets = vec![0u32; self.blocks.len()];

        for (i, blk) in self.blocks.into_iter().enumerate() {
            let start = flat_insts.len() as u32;
            blk_offsets[i] = start;
            let len = blk.insts.len() as u32;
            for (inst, sp) in blk.insts {
                flat_insts.push(inst);
                flat_spans.push(sp);
            }
            flat_blocks.push(MapleBlock {
                inst_start: start,
                inst_len: len,
                succ_true: blk.succ_true,
                succ_false: blk.succ_false,
            });
        }

        let sink_meta = self
            .pending_sinks
            .into_iter()
            .map(|(b, li, m)| (blk_offsets[b as usize] + li, m))
            .collect();
        let call_sites = self
            .pending_calls
            .into_iter()
            .map(|(b, li, mut c)| {
                c.inst_idx = blk_offsets[b as usize] + li;
                c
            })
            .collect();
        let speculative_merge_insts = self
            .pending_speculative_merges
            .into_iter()
            .map(|(cb, cli, merges)| {
                let call_idx = blk_offsets[cb as usize] + cli;
                let flat_merges = merges
                    .into_iter()
                    .map(|(mb, mli)| blk_offsets[mb as usize] + mli)
                    .collect();
                (call_idx, flat_merges)
            })
            .collect();
        let zero_catalog_sinks = self
            .pending_zero_sinks
            .into_iter()
            .map(|(cb, cli, mut zs)| {
                zs.call_inst_idx = blk_offsets[cb as usize] + cli;
                zs
            })
            .collect();
        let has_leak_check_vars = self
            .alloc_vars
            .into_iter()
            .filter(|(v, _)| !self.escaped_allocs.contains(v))
            .collect();

        let func = LoweredFunction {
            file_id: self.file_id,
            language: self.language,
            name: self.name,
            qualified_name: self.qualified_name,
            class_name: self.class_name,
            is_entrypoint: self.is_entrypoint,
            is_test: self.is_test,
            has_body: self.has_body,
            has_explicit_source: self.has_explicit_source,
            span: self.span,
            num_params: self.num_params,
            num_vars: self.next_var.max(1),
            param_names: self.param_names,
            param_types: self.param_types,
            blocks: flat_blocks,
            insts: flat_insts,
            inst_spans: flat_spans,
            charset_masks: self.charset_masks,
            call_sites,
            sink_meta,
            speculative_merge_insts,
            zero_catalog_sinks,
            direct_findings: self.direct_findings,
            has_leak_check_vars,
        };
        (func, self.nested_fns, self.synthetic_imports)
    }

    // -------------------------------------------------------------------------
    // Statement Lowering
    // -------------------------------------------------------------------------

    fn lower_stmt(&mut self, stmt: &HirStmt) {
        match stmt {
            HirStmt::VarDecl {
                target,
                ty,
                init,
                span,
                ..
            } => self.lower_var_decl(target, ty.as_deref(), init.as_ref(), *span),
            HirStmt::Assign {
                target,
                op,
                value,
                span,
            } => {
                let _ = self.lower_assign(target, *op, value, *span);
            }
            HirStmt::Expr { expr, .. } => {
                let _ = self.lower_expr(expr);
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => self.lower_if(cond, then_body, else_body, *span),
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                span,
            } => self.lower_switch(scrutinee, arms, default, *span),
            HirStmt::Loop {
                init,
                cond,
                update,
                iter_var,
                iter_expr,
                body,
                is_do_while,
                span,
            } => self.lower_loop(
                init.as_deref(),
                cond.as_ref(),
                update.as_deref(),
                iter_var.as_ref(),
                iter_expr.as_ref(),
                body,
                *is_do_while,
                *span,
            ),
            HirStmt::Try {
                body,
                catches,
                finally,
                span,
            } => self.lower_try(body, catches, finally, *span),
            HirStmt::Return { value, span } => {
                let sp = (span.start, span.end);
                if let Some(e) = value {
                    let v = self.lower_expr(e);
                    self.mark_escaped(v);
                    self.emit_op(OP_RETURN, 0, 0, v, 0, 0, sp);
                }
                self.blocks[self.cur_block as usize].terminated = true;
            }
            HirStmt::Throw { value, .. } => {
                if let Some(e) = value {
                    let _ = self.lower_expr(e);
                }
                self.blocks[self.cur_block as usize].terminated = true;
            }
            HirStmt::Break { .. } => {
                if !self.is_cur_terminated() {
                    let cur = self.cur_block;
                    if let Some(frame) = self.break_exits.last_mut() {
                        frame.push((cur, self.state.clone()));
                    }
                    self.blocks[cur as usize].terminated = true;
                }
            }
            HirStmt::Continue { .. } => {
                if let Some(&header_blk) = self.loop_stack.last() {
                    self.set_jump(header_blk);
                } else {
                    self.blocks[self.cur_block as usize].terminated = true;
                }
            }
            HirStmt::Block { stmts, .. } => self.compile_body(stmts),
            HirStmt::LocalFn(local_fn) => {
                let qname = format!("{}::{}", self.qualified_name, local_fn.name);
                let mut sub = FnCompiler::new(
                    self.file_id,
                    self.language,
                    local_fn,
                    qname,
                    self.class_name.clone(),
                    &[],
                    false,
                    self.module_consts,
                    self.host_ctx,
                );
                sub.compile_body(&local_fn.body);
                let (lfn, nested, syn_imps) = sub.finish();
                self.nested_fns.push(lfn);
                self.nested_fns.extend(nested);
                self.synthetic_imports.extend(syn_imps);
            }
        }
    }

    fn lower_var_decl(
        &mut self,
        target: &HirTarget,
        ty: Option<&str>,
        init: Option<&HirExpr>,
        span: Span,
    ) {
        let sp = (span.start, span.end);
        let init_var = init.map(|e| self.lower_expr(e));

        if let (HirTarget::Ident(name), Some(iv)) = (target, init_var)
            && let Some(lit) = self.state.const_strs.get(&iv)
            && is_hardcoded_secret_assignment(name, lit)
        {
            self.direct_findings.push(DirectFinding {
                rule_id: 21,
                span: sp,
                message: format!("Hardcoded secret assigned to `{name}`."),
            });
        }

        if let HirTarget::Ident(name) = target {
            let dst = self.get_or_alloc_var(name);
            if let Some(t) = ty {
                self.state.var_types.insert(dst, t.to_string());
                if matches!(self.language, "c" | "cpp")
                    && let Some(cap) = parse_c_array_capacity(t)
                {
                    let cap_v = self.alloc_clean(pack_const_int(cap), sp);
                    self.state.const_ints.insert(cap_v, cap);
                    self.state.buf_cap_vars.insert(dst, cap_v);
                    self.emit_ts(TS_OP_SET, dst, 0, TS_FIXED_BUF, sp);
                }
            }
            if let Some(src) = init_var {
                self.emit_copy(dst, src, sp);
                self.state.copy_meta(src, dst);
                if ty.is_some_and(|t| is_typed_scalar_safe(self.language, t))
                    && !self.state.const_ints.contains_key(&src)
                {
                    self.emit_cs_inter(dst, dst, NUMERIC_CHARSET, sp);
                    self.emit_san(dst, dst, ALL_INJECTION_HAZ, sp);
                }
            } else {
                self.emit_kill(dst, CONST_TOP_VAL, sp);
            }
        } else if let Some(src) = init_var {
            self.bind_target(target, src, sp);
        }
    }

    fn bind_target(&mut self, target: &HirTarget, src: u16, sp: (u32, u32)) {
        match target {
            HirTarget::Ident(name) => {
                let dst = self.get_or_alloc_var(name);
                self.emit_copy(dst, src, sp);
                self.state.copy_meta(src, dst);
            }
            HirTarget::Destructure(items) => {
                for item in items {
                    self.bind_target(item, src, sp);
                }
            }
            HirTarget::Field { base, field } => {
                let base_v = self.lower_expr(base);
                self.store_field(base, base_v, field, src, sp);
            }
            HirTarget::Index { base, index } => {
                let base_v = self.lower_expr(base);
                let idx_v = self.lower_expr(index);
                self.store_index(base, base_v, idx_v, src, sp);
            }
            HirTarget::Wildcard => {}
        }
    }

    fn lower_assign(
        &mut self,
        target: &HirTarget,
        op: AssignOp,
        value: &HirExpr,
        span: Span,
    ) -> u16 {
        let sp = (span.start, span.end);
        let rhs_v = self.lower_expr(value);

        match target {
            HirTarget::Ident(name) => {
                let dst = self.get_or_alloc_var(name);
                if op == AssignOp::Assign {
                    if let Some(lit) = self.state.const_strs.get(&rhs_v)
                        && is_hardcoded_secret_assignment(name, lit)
                    {
                        self.direct_findings.push(DirectFinding {
                            rule_id: 21,
                            span: sp,
                            message: format!("Hardcoded secret assigned to `{name}`."),
                        });
                    }
                    self.emit_copy(dst, rhs_v, sp);
                    self.state.copy_meta(rhs_v, dst);
                } else if matches!(op, AssignOp::AddAssign | AssignOp::ConcatAssign) {
                    self.state.const_allowlists.remove(&dst);
                    if matches!(self.language, "c" | "cpp")
                        && (self.state.ts_may_unsafe.get(&dst).copied().unwrap_or(0) & TS_ALLOCATED)
                            != 0
                    {
                        self.emit_ts(TS_OP_SET, dst, 0, TS_PTR_OFFSET, sp);
                        *self.state.ts_may_unsafe.entry(dst).or_insert(0) |= TS_PTR_OFFSET;
                    }
                    let combined_tpl = self.combine_templates(dst, rhs_v);
                    self.emit_merge(MERGE_STR_CONCAT, dst, dst, rhs_v, sp);
                    self.state.invalidate_var(dst);
                    if let Some(tpl) = combined_tpl {
                        self.state.var_templates.insert(dst, tpl);
                    }
                } else {
                    self.state.const_allowlists.remove(&dst);
                    let bin_op = match op {
                        AssignOp::SubAssign => BIN_SUB,
                        AssignOp::MulAssign => BIN_MUL,
                        AssignOp::DivAssign => {
                            self.emit_div_zero_check(rhs_v, sp);
                            BIN_DIV
                        }
                        AssignOp::ModAssign => {
                            self.emit_div_zero_check(rhs_v, sp);
                            BIN_MOD
                        }
                        AssignOp::BitOrAssign => BIN_OR,
                        AssignOp::BitAndAssign => BIN_AND,
                        _ => BIN_ADD,
                    };
                    self.emit_op(OP_CONST_BINOP, bin_op, dst, dst, rhs_v, 0, sp);
                    self.state.invalidate_var(dst);
                }
                dst
            }
            HirTarget::Field { base, field } => {
                let base_v = self.lower_expr(base);
                self.store_field(base, base_v, field, rhs_v, sp);
                rhs_v
            }
            HirTarget::Index { base, index } => {
                let base_v = self.lower_expr(base);
                let idx_v = self.lower_expr(index);
                self.store_index(base, base_v, idx_v, rhs_v, sp);
                rhs_v
            }
            HirTarget::Destructure(items) => {
                for item in items {
                    self.bind_target(item, rhs_v, sp);
                }
                rhs_v
            }
            HirTarget::Wildcard => rhs_v,
        }
    }

    fn store_field(
        &mut self,
        base_expr: &HirExpr,
        base_v: u16,
        field: &str,
        val_v: u16,
        sp: (u32, u32),
    ) {
        let bv = self.state.const_bools.get(&val_v).copied();
        let iv = self.state.const_ints.get(&val_v).copied();
        if is_tls_disable_kv(field, bv, iv) {
            self.direct_findings.push(DirectFinding {
                rule_id: 19,
                span: sp,
                message: format!("TLS certificate verification disabled via `{field}`."),
            });
        }
        let base_expr_low = expr_dotted_path(base_expr).map(|s| s.to_ascii_lowercase());
        let base_type_low = self
            .state
            .var_types
            .get(&base_v)
            .map(|s| s.to_ascii_lowercase());
        if let Some(frule) = lookup_field_sink(
            self.language,
            field,
            base_expr_low.as_deref(),
            base_type_low.as_deref(),
        ) {
            self.emit_sink_with_meta(
                frule.rule_id,
                frule.hazard_mask,
                frule.secondary_lang,
                val_v,
                sp,
            );
        } else if field.eq_ignore_ascii_case("arguments")
            && (self.state.ts_may_unsafe.get(&base_v).copied().unwrap_or(0) & TS_SHELL_CMD) != 0
        {
            self.emit_sink_with_meta(2, HAZ_CMDI, Some("bash"), val_v, sp);
        }
        if field.eq_ignore_ascii_case("filename")
            && self
                .state
                .const_strs
                .get(&val_v)
                .is_some_and(|s| is_shell_binary(s))
        {
            *self.state.ts_may_unsafe.entry(base_v).or_insert(0) |= TS_SHELL_CMD;
        }
        self.mark_escaped(val_v);
        self.emit_op(
            OP_STORE_KEY,
            1,
            base_v,
            0,
            val_v,
            fnv1a_56(field.as_bytes()),
            sp,
        );
        if matches!(base_expr, HirExpr::Ident { name, .. } if matches!(name.as_str(), "this" | "self"))
        {
            self.emit_op(OP_STORE_FIELD_SUMMARY, 0, 0, 0, val_v, 0, sp);
        }
    }

    fn store_index(
        &mut self,
        base_expr: &HirExpr,
        base_v: u16,
        idx_v: u16,
        val_v: u16,
        sp: (u32, u32),
    ) {
        self.state.const_allowlists.remove(&base_v);
        self.mark_escaped(val_v);
        let base_expr_low = expr_dotted_path(base_expr).map(|s| s.to_ascii_lowercase());
        let base_type_low = self
            .state
            .var_types
            .get(&base_v)
            .map(|s| s.to_ascii_lowercase());
        if let Some(irule) = lookup_index_sink(
            self.language,
            base_expr_low.as_deref(),
            base_type_low.as_deref(),
        ) {
            self.emit_sink_with_meta(irule.rule_id, irule.hazard_mask, None, idx_v, sp);
            self.emit_sink_with_meta(irule.rule_id, irule.hazard_mask, None, val_v, sp);
        }
        if matches!(self.language, "c" | "cpp") {
            self.emit_uaf_check(base_v, sp);
            if let Some(&cap_v) = self.state.buf_cap_vars.get(&base_v) {
                self.emit_op(
                    OP_INT_CHECK,
                    INT_CHECK_IN_BOUNDS,
                    26,
                    idx_v,
                    cap_v,
                    HAZ_MEM_OOB,
                    sp,
                );
            }
        }
        let key_obj = self.state.resolve_alias(base_v);
        if let Some(ks) = self.state.const_strs.get(&idx_v).cloned() {
            self.emit_op(
                OP_STORE_KEY,
                1,
                key_obj,
                0,
                val_v,
                fnv1a_56(ks.as_bytes()),
                sp,
            );
        } else {
            self.emit_op(OP_STORE_KEY, 0, key_obj, idx_v, val_v, 0, sp);
        }
    }

    fn lower_if(
        &mut self,
        cond: &HirExpr,
        then_body: &[HirStmt],
        else_body: &[HirStmt],
        span: Span,
    ) {
        let sp = (span.start, span.end);
        let cond_v = self.lower_expr(cond);
        // Theorem 6: Dead-branch elimination when condition folds to a known constant.
        let const_branch = self
            .state
            .const_bools
            .get(&cond_v)
            .copied()
            .or_else(|| self.state.const_ints.get(&cond_v).map(|&i| i != 0));
        if let Some(take_then) = const_branch {
            self.compile_body(if take_then { then_body } else { else_body });
            return;
        }
        let then_guards = self.extract_guards(cond, false);
        let else_guards = self.extract_guards(cond, true);

        let then_blk = self.new_block();
        let else_blk = self.new_block();
        let join_blk = self.new_block();
        self.set_branch(cond_v, then_blk, else_blk, sp);
        let pre_state = self.state.clone();

        self.switch_to(then_blk);
        self.apply_guards(&then_guards, sp);
        self.compile_body(then_body);
        let then_ok = !self.is_cur_terminated();
        if then_ok {
            self.set_jump(join_blk);
        }
        let then_state = self.state.clone();

        self.state = pre_state;
        self.switch_to(else_blk);
        self.apply_guards(&else_guards, sp);
        self.compile_body(else_body);
        let else_ok = !self.is_cur_terminated();
        if else_ok {
            self.set_jump(join_blk);
        }
        let else_state = self.state.clone();

        self.switch_to(join_blk);
        match (then_ok, else_ok) {
            (true, true) => self.state = merge_snapshots(&then_state, &else_state),
            (true, false) => self.state = then_state,
            (false, true) => self.state = else_state,
            (false, false) => self.blocks[join_blk as usize].terminated = true,
        }
    }

    fn lower_switch(
        &mut self,
        scrutinee: &HirExpr,
        arms: &[ironoak_hir::HirSwitchArm],
        default: &[HirStmt],
        span: Span,
    ) {
        let sp = (span.start, span.end);
        let scrut_v = self.lower_expr(scrutinee);

        // Theorem 6: Constant-scrutinee dead-branch elimination (following `falls_through`
        // until `break`/`return`/`throw` in fallthrough languages).
        let scrut_str = self.state.const_strs.get(&scrut_v).cloned();
        let scrut_int = self.state.const_ints.get(&scrut_v).copied();
        if scrut_str.is_some() || scrut_int.is_some() {
            let mut matched_idx: Option<usize> = None;
            let mut saw_unknown = false;
            for (i, arm) in arms.iter().enumerate() {
                match self.match_switch_arm_const(arm, scrut_str.as_deref(), scrut_int) {
                    SwitchArmConstMatch::Matched => {
                        matched_idx = Some(i);
                        break;
                    }
                    SwitchArmConstMatch::NotMatched => {}
                    SwitchArmConstMatch::Unknown => {
                        saw_unknown = true;
                        break;
                    }
                }
            }
            if !saw_unknown {
                self.break_exits.push(Vec::new());
                if let Some(start_idx) = matched_idx {
                    let mut fell_past_end = false;
                    for arm in &arms[start_idx..] {
                        self.compile_body(&arm.body);
                        if self.is_cur_terminated() || !arm.falls_through {
                            fell_past_end = false;
                            break;
                        }
                        fell_past_end = true;
                    }
                    if fell_past_end && !self.is_cur_terminated() {
                        self.compile_body(default);
                    }
                } else {
                    self.compile_body(default);
                }
                let breaks = self.break_exits.pop().unwrap_or_default();
                if !breaks.is_empty() {
                    let join_blk = self.new_block();
                    let mut reachable = Vec::new();
                    if !self.is_cur_terminated() {
                        self.set_jump(join_blk);
                        reachable.push(self.state.clone());
                    }
                    for (brk_blk, brk_state) in breaks {
                        self.blocks[brk_blk as usize].succ_true = join_blk;
                        self.blocks[brk_blk as usize].succ_false = MAPLE_NO_BLOCK;
                        reachable.push(brk_state);
                    }
                    self.switch_to(join_blk);
                    if let Some(first) = reachable.first() {
                        self.state = reachable[1..]
                            .iter()
                            .fold(first.clone(), |acc, s| merge_snapshots(&acc, s));
                    } else {
                        self.blocks[join_blk as usize].terminated = true;
                    }
                }
                return;
            }
        }

        let entry_state = self.state.clone();
        let join_blk = self.new_block();
        let arm_body_blks: Vec<u32> = (0..arms.len()).map(|_| self.new_block()).collect();
        let default_blk = self.new_block();
        let mut reachable = Vec::new();
        let mut prev_dispatch = self.cur_block;
        let mut fallthrough_state: Option<FlowState> = None;

        self.break_exits.push(Vec::new());
        for (i, arm) in arms.iter().enumerate() {
            let arm_guard_blk = self.new_block();
            let next_dispatch = self.new_block();
            self.switch_to(prev_dispatch);
            let cmp_v = self.alloc_clean(CONST_TOP_VAL, sp);
            self.set_branch(cmp_v, arm_guard_blk, next_dispatch, sp);

            self.state = entry_state.clone();
            self.switch_to(arm_guard_blk);
            let mut pat_lits = Vec::new();
            let mut all_const_pats = !arm.patterns.is_empty();
            for p in &arm.patterns {
                match p {
                    HirExpr::Lit {
                        value: HirLiteral::Str(s),
                        ..
                    } => pat_lits.push(s.clone()),
                    HirExpr::List { elements, .. } if !elements.is_empty() => {
                        for el in elements {
                            if let HirExpr::Lit {
                                value: HirLiteral::Str(s),
                                ..
                            } = el
                            {
                                pat_lits.push(s.clone());
                            } else {
                                all_const_pats = false;
                            }
                        }
                    }
                    _ => all_const_pats = false,
                }
            }
            if all_const_pats
                && !pat_lits.is_empty()
                && let Some(cs) = charset_for_literal_allowlist(&pat_lits)
            {
                self.apply_guards(
                    &[GuardAction::Charset {
                        var: scrut_v,
                        charset: cs,
                        clear_hazards: hazards_cleared_by_charset(cs),
                        trailing_only_nl: false,
                    }],
                    sp,
                );
            }
            let guarded_state = self.state.clone();
            self.set_jump(arm_body_blks[i]);

            self.switch_to(arm_body_blks[i]);
            self.state = match fallthrough_state.take() {
                Some(ft) => merge_snapshots(&guarded_state, &ft),
                None => guarded_state,
            };
            self.compile_body(&arm.body);
            if !self.is_cur_terminated() {
                if arm.falls_through {
                    let next_body = if i + 1 < arms.len() {
                        arm_body_blks[i + 1]
                    } else {
                        default_blk
                    };
                    self.set_jump(next_body);
                    fallthrough_state = Some(self.state.clone());
                } else {
                    self.set_jump(join_blk);
                    reachable.push(self.state.clone());
                }
            }
            prev_dispatch = next_dispatch;
        }

        self.switch_to(prev_dispatch);
        self.set_jump(default_blk);

        self.switch_to(default_blk);
        self.state = match fallthrough_state.take() {
            Some(ft) => merge_snapshots(&entry_state, &ft),
            None => entry_state,
        };
        self.compile_body(default);
        if !self.is_cur_terminated() {
            self.set_jump(join_blk);
            reachable.push(self.state.clone());
        }

        // Theorem 7: Wire all `break` exits from switch arms into `join_blk` and merge states.
        let breaks = self.break_exits.pop().unwrap_or_default();
        for (brk_blk, brk_state) in breaks {
            self.blocks[brk_blk as usize].succ_true = join_blk;
            self.blocks[brk_blk as usize].succ_false = MAPLE_NO_BLOCK;
            reachable.push(brk_state);
        }

        self.switch_to(join_blk);
        if let Some(first) = reachable.first() {
            self.state = reachable[1..]
                .iter()
                .fold(first.clone(), |acc, s| merge_snapshots(&acc, s));
        } else {
            self.blocks[join_blk as usize].terminated = true;
        }
    }

    fn match_switch_arm_const(
        &self,
        arm: &ironoak_hir::HirSwitchArm,
        scrut_str: Option<&str>,
        scrut_int: Option<i64>,
    ) -> SwitchArmConstMatch {
        if arm.patterns.is_empty() {
            return SwitchArmConstMatch::Unknown;
        }
        let mut saw_unknown = false;
        for p in &arm.patterns {
            if let HirExpr::List { elements, .. } = p {
                for el in elements {
                    match self.match_switch_pat_const(el, scrut_str, scrut_int) {
                        SwitchArmConstMatch::Matched => return SwitchArmConstMatch::Matched,
                        SwitchArmConstMatch::NotMatched => {}
                        SwitchArmConstMatch::Unknown => saw_unknown = true,
                    }
                }
            } else {
                match self.match_switch_pat_const(p, scrut_str, scrut_int) {
                    SwitchArmConstMatch::Matched => return SwitchArmConstMatch::Matched,
                    SwitchArmConstMatch::NotMatched => {}
                    SwitchArmConstMatch::Unknown => saw_unknown = true,
                }
            }
        }
        if saw_unknown {
            SwitchArmConstMatch::Unknown
        } else {
            SwitchArmConstMatch::NotMatched
        }
    }

    fn match_switch_pat_const(
        &self,
        pat: &HirExpr,
        scrut_str: Option<&str>,
        scrut_int: Option<i64>,
    ) -> SwitchArmConstMatch {
        if let Some(ps) = self.const_str_of_expr(pat) {
            return if scrut_str == Some(ps.as_str()) {
                SwitchArmConstMatch::Matched
            } else {
                SwitchArmConstMatch::NotMatched
            };
        }
        if let Some(pi) = self.const_int_of_expr(pat) {
            return if scrut_int == Some(pi) {
                SwitchArmConstMatch::Matched
            } else {
                SwitchArmConstMatch::NotMatched
            };
        }
        SwitchArmConstMatch::Unknown
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_loop(
        &mut self,
        init: Option<&HirStmt>,
        cond: Option<&HirExpr>,
        update: Option<&HirStmt>,
        iter_var: Option<&HirTarget>,
        iter_expr: Option<&HirExpr>,
        body: &[HirStmt],
        is_do_while: bool,
        span: Span,
    ) {
        let sp = (span.start, span.end);
        if let Some(init_stmt) = init {
            self.lower_stmt(init_stmt);
        }
        let iter_src = iter_expr.map(|e| self.lower_expr(e));
        let header_blk = self.new_block();
        let body_blk = self.new_block();
        let exit_blk = self.new_block();
        self.set_jump(if is_do_while { body_blk } else { header_blk });

        self.switch_to(header_blk);
        let pre_loop = self.state.clone();
        let body_guards = if let Some(c) = cond {
            let cv = self.lower_expr(c);
            let gs = self.extract_guards(c, false);
            self.set_branch(cv, body_blk, exit_blk, sp);
            gs
        } else {
            let cv = self.alloc_clean(CONST_TOP_VAL, sp);
            self.set_branch(cv, body_blk, exit_blk, sp);
            Vec::new()
        };

        self.switch_to(body_blk);
        self.apply_guards(&body_guards, sp);
        if let (Some(target), Some(src)) = (iter_var, iter_src) {
            self.bind_target(target, src, sp);
        }
        self.loop_stack.push(header_blk);
        self.break_exits.push(Vec::new());
        self.compile_body(body);
        if let Some(upd) = update
            && !self.is_cur_terminated()
        {
            self.lower_stmt(upd);
        }
        self.loop_stack.pop();
        let breaks = self.break_exits.pop().unwrap_or_default();
        let body_ok = !self.is_cur_terminated();
        let body_state = self.state.clone();
        if body_ok {
            self.set_jump(header_blk);
        }

        // Theorem 7: Wire every recorded `break` block into `exit_blk` and merge all exit FlowStates.
        for &(brk_blk, _) in &breaks {
            self.blocks[brk_blk as usize].succ_true = exit_blk;
            self.blocks[brk_blk as usize].succ_false = MAPLE_NO_BLOCK;
        }

        self.switch_to(exit_blk);
        let mut exit_state = if body_ok {
            merge_snapshots(&pre_loop, &body_state)
        } else {
            pre_loop
        };
        for (_, brk_state) in breaks {
            exit_state = merge_snapshots(&exit_state, &brk_state);
        }
        self.state = exit_state;
    }

    fn lower_try(
        &mut self,
        body: &[HirStmt],
        catches: &[ironoak_hir::HirCatch],
        finally: &[HirStmt],
        span: Span,
    ) {
        let sp = (span.start, span.end);
        let pre_state = self.state.clone();
        let try_blk = self.new_block();
        let join_blk = self.new_block();

        if catches.is_empty() {
            self.set_jump(try_blk);
            self.switch_to(try_blk);
            self.compile_body(body);
            if !self.is_cur_terminated() {
                self.set_jump(join_blk);
            }
        } else {
            let catch_entry = self.new_block();
            let cv = self.alloc_clean(CONST_TOP_VAL, sp);
            self.set_branch(cv, try_blk, catch_entry, sp);

            self.switch_to(try_blk);
            self.compile_body(body);
            if !self.is_cur_terminated() {
                self.set_jump(join_blk);
            }
            let try_state = self.state.clone();

            self.state = pre_state;
            self.switch_to(catch_entry);
            let mut merged = try_state;
            for c in catches {
                let saved = self.state.clone();
                if let Some(vname) = &c.var_name {
                    let v = self.get_or_alloc_var(vname);
                    self.emit_kill(v, CONST_TOP_VAL, sp);
                }
                self.compile_body(&c.body);
                if !self.is_cur_terminated() {
                    merged = merge_snapshots(&merged, &self.state);
                }
                self.state = saved;
            }
            if !self.is_cur_terminated() {
                self.set_jump(join_blk);
            }
            self.state = merged;
        }
        self.switch_to(join_blk);
        self.compile_body(finally);
    }

    // -------------------------------------------------------------------------
    // Expression Lowering
    // -------------------------------------------------------------------------

    fn lower_expr(&mut self, expr: &HirExpr) -> u16 {
        let sp = (expr.span().start, expr.span().end);
        match expr {
            HirExpr::Lit { value, .. } => self.lower_literal(value, sp),
            HirExpr::Ident { name, .. } => {
                if let Some(mask) = lookup_source_expr(self.language, name) {
                    let v = self.alloc_var();
                    self.has_explicit_source = true;
                    self.emit_source(v, mask, sp);
                    return v;
                }
                self.get_or_alloc_var(name)
            }
            HirExpr::Field { base, field, .. } => {
                if let Some(path) = expr_dotted_path(expr)
                    && let Some(mask) = lookup_source_expr(self.language, &path)
                {
                    let v = self.alloc_var();
                    self.has_explicit_source = true;
                    self.emit_source(v, mask, sp);
                    return v;
                }
                let base_v = self.lower_expr(base);
                if matches!(self.language, "c" | "cpp") {
                    self.emit_uaf_check(base_v, sp);
                }
                if (self.state.ts_may_unsafe.get(&base_v).copied().unwrap_or(0) & TS_MAYBE_NULL)
                    != 0
                {
                    self.emit_ts(TS_OP_CHECK, 22, base_v, TS_MAYBE_NULL, sp);
                }
                let dst = self.alloc_var();
                self.emit_op(
                    OP_LOAD_KEY,
                    1,
                    dst,
                    base_v,
                    0,
                    fnv1a_56(field.as_bytes()),
                    sp,
                );
                if matches!(base.as_ref(), HirExpr::Ident { name, .. } if matches!(name.as_str(), "this" | "self"))
                    && let Some(ty) = self.field_types.get(field).cloned()
                {
                    self.state.var_types.insert(dst, ty);
                }
                dst
            }
            HirExpr::Index { base, index, .. } => {
                if let Some(path) = expr_dotted_path(base)
                    && let Some(mask) = lookup_source_expr(self.language, &path)
                {
                    let _ = self.lower_expr(index);
                    let v = self.alloc_var();
                    self.has_explicit_source = true;
                    self.emit_source(v, mask, sp);
                    return v;
                }
                let base_v = self.lower_expr(base);
                let idx_v = self.lower_expr(index);
                if matches!(self.language, "c" | "cpp") {
                    self.emit_uaf_check(base_v, sp);
                    if let Some(&cap_v) = self.state.buf_cap_vars.get(&base_v) {
                        self.emit_op(
                            OP_INT_CHECK,
                            INT_CHECK_IN_BOUNDS,
                            27,
                            idx_v,
                            cap_v,
                            HAZ_MEM_OOB,
                            sp,
                        );
                    }
                }
                let dst = self.alloc_var();
                if let Some(elems) = self.state.list_elems.get(&base_v).cloned()
                    && let Some(&idx_i) = self.state.const_ints.get(&idx_v)
                    && idx_i >= 0
                    && (idx_i as usize) < elems.len()
                {
                    let ev = elems[idx_i as usize];
                    self.emit_copy(dst, ev, sp);
                    self.state.copy_meta(ev, dst);
                    return dst;
                }
                // Theorem 6: Constant string indexing (e.g. `"ABC"[1]` -> `"B"`, UTF-8 safe).
                if let Some(cs) = self.state.const_strs.get(&base_v)
                    && cs.len() <= 256
                    && let Some(&idx_i) = self.state.const_ints.get(&idx_v)
                    && let Some(ch) = eval_str_char_at(cs, idx_i, self.language == "python")
                {
                    let out = ch.to_string();
                    self.emit_kill(dst, pack_const_str(fnv1a_56(out.as_bytes())), sp);
                    self.state.const_strs.insert(dst, out.clone());
                    self.state
                        .var_templates
                        .insert(dst, TemplateVal::from_literal(out));
                    return dst;
                }
                let key_obj = self.state.resolve_alias(base_v);
                if let Some(ks) = self.state.const_strs.get(&idx_v).cloned() {
                    self.emit_op(OP_LOAD_KEY, 1, dst, key_obj, 0, fnv1a_56(ks.as_bytes()), sp);
                } else {
                    self.emit_op(OP_LOAD_KEY, 0, dst, key_obj, idx_v, 0, sp);
                }
                dst
            }
            HirExpr::Unary { op, operand, .. } => {
                let v = self.lower_expr(operand);
                let dst = self.alloc_var();
                self.emit_copy(dst, v, sp);
                match op {
                    UnaryOp::Not => {
                        if let Some(&b) = self.state.const_bools.get(&v) {
                            let res = !b;
                            self.emit_kill(dst, pack_const_int(i64::from(res)), sp);
                            self.state.const_bools.insert(dst, res);
                        } else if let Some(&i) = self.state.const_ints.get(&v) {
                            let res = i == 0;
                            self.emit_kill(dst, pack_const_int(i64::from(res)), sp);
                            self.state.const_bools.insert(dst, res);
                        }
                    }
                    UnaryOp::Neg => {
                        if let Some(&i) = self.state.const_ints.get(&v) {
                            let neg = i.wrapping_neg();
                            self.emit_kill(dst, pack_const_int(neg), sp);
                            self.state.const_ints.insert(dst, neg);
                        }
                    }
                    UnaryOp::BitNot | UnaryOp::Plus => {
                        if let Some(&i) = self.state.const_ints.get(&v) {
                            let res = if *op == UnaryOp::BitNot { !i } else { i };
                            self.emit_kill(dst, pack_const_int(res), sp);
                            self.state.const_ints.insert(dst, res);
                        }
                    }
                }
                dst
            }
            HirExpr::Binary {
                op, left, right, ..
            } => self.lower_binary(*op, left, right, sp),
            HirExpr::Ternary {
                cond,
                then_expr,
                else_expr,
                ..
            } => {
                let cond_v = self.lower_expr(cond);
                // Theorem 6: Dead-branch elimination on constant ternary conditions.
                let const_branch = self
                    .state
                    .const_bools
                    .get(&cond_v)
                    .copied()
                    .or_else(|| self.state.const_ints.get(&cond_v).map(|&i| i != 0));
                if let Some(take_then) = const_branch {
                    return self.lower_expr(if take_then { then_expr } else { else_expr });
                }
                let (tg, eg) = (
                    self.extract_guards(cond, false),
                    self.extract_guards(cond, true),
                );
                let dst = self.alloc_var();
                let (t_blk, f_blk, j_blk) = (self.new_block(), self.new_block(), self.new_block());
                self.set_branch(cond_v, t_blk, f_blk, sp);
                let pre = self.state.clone();

                self.switch_to(t_blk);
                self.apply_guards(&tg, sp);
                let tv = self.lower_expr(then_expr);
                self.emit_copy(dst, tv, sp);
                self.state.copy_meta(tv, dst);
                self.set_jump(j_blk);
                let ts = self.state.clone();

                self.state = pre;
                self.switch_to(f_blk);
                self.apply_guards(&eg, sp);
                let fv = self.lower_expr(else_expr);
                self.emit_copy(dst, fv, sp);
                self.state.copy_meta(fv, dst);
                self.set_jump(j_blk);
                let fs = self.state.clone();

                self.switch_to(j_blk);
                self.state = merge_snapshots(&ts, &fs);
                dst
            }
            HirExpr::Call {
                callee,
                args,
                is_new,
                ..
            } => self.lower_call(callee, args, *is_new, sp),
            HirExpr::Template { parts, .. } => self.lower_template(parts, sp),
            HirExpr::List { elements, .. } => {
                let dst = self.alloc_clean(CONST_TOP_VAL, sp);
                let mut lits = Vec::new();
                let mut elem_vars = Vec::with_capacity(elements.len());
                let mut all_const = !elements.is_empty();
                for el in elements {
                    let ev = self.lower_expr(el);
                    elem_vars.push(ev);
                    if let Some(s) = self.state.const_strs.get(&ev) {
                        lits.push(s.clone());
                    } else {
                        all_const = false;
                    }
                    self.emit_merge(0, dst, dst, ev, sp);
                }
                if all_const {
                    self.state.const_allowlists.insert(dst, lits);
                }
                if elem_vars.len() <= 32 {
                    self.state.list_elems.insert(dst, elem_vars);
                }
                dst
            }
            HirExpr::Map { entries, .. } => {
                let dst = self.alloc_clean(CONST_TOP_VAL, sp);
                for (k_opt, v_expr) in entries {
                    let vv = self.lower_expr(v_expr);
                    if let Some(k_expr) = k_opt {
                        let kv = self.lower_expr(k_expr);
                        let key_str = self
                            .state
                            .const_strs
                            .get(&kv)
                            .cloned()
                            .or_else(|| expr_ident_name(k_expr).map(str::to_string));
                        if let Some(ks) = key_str {
                            let bv = self.state.const_bools.get(&vv).copied();
                            let iv = self.state.const_ints.get(&vv).copied();
                            if is_tls_disable_kv(&ks, bv, iv) {
                                self.direct_findings.push(DirectFinding {
                                    rule_id: 19,
                                    span: sp,
                                    message: format!(
                                        "TLS certificate verification disabled via `{ks}`."
                                    ),
                                });
                            }
                            self.emit_op(OP_STORE_KEY, 1, dst, 0, vv, fnv1a_56(ks.as_bytes()), sp);
                            continue;
                        }
                    }
                    self.emit_merge(0, dst, dst, vv, sp);
                }
                dst
            }
            HirExpr::Closure { params, body, .. } => self.lift_closure(params, body, sp),
            HirExpr::Cast { expr, ty, .. } => {
                let v = self.lower_expr(expr);
                let dst = self.alloc_var();
                if is_typed_scalar_safe(self.language, ty) {
                    self.emit_cs_inter(dst, v, NUMERIC_CHARSET, sp);
                    self.emit_san(dst, dst, ALL_INJECTION_HAZ, sp);
                } else {
                    self.emit_copy(dst, v, sp);
                    self.state.copy_meta(v, dst);
                }
                self.state.var_types.insert(dst, ty.clone());
                dst
            }
            HirExpr::AddressOf { expr, .. } => self.lower_expr(expr),
            HirExpr::Deref { expr, .. } => {
                let ptr_v = self.lower_expr(expr);
                self.emit_uaf_check(ptr_v, sp);
                if (self.state.ts_may_unsafe.get(&ptr_v).copied().unwrap_or(0) & TS_MAYBE_NULL) != 0
                {
                    self.emit_ts(TS_OP_CHECK, 22, ptr_v, TS_MAYBE_NULL, sp);
                }
                let dst = self.alloc_var();
                self.emit_copy(dst, ptr_v, sp);
                dst
            }
            HirExpr::AssignExpr {
                target,
                op,
                value,
                span,
            } => self.lower_assign(target, *op, value, *span),
            HirExpr::Raw { .. } => self.alloc_clean(CONST_TOP_VAL, sp),
        }
    }

    fn lower_literal(&mut self, lit: &HirLiteral, sp: (u32, u32)) -> u16 {
        match lit {
            HirLiteral::Int(i) => {
                let dst = self.alloc_clean(pack_const_int(*i), sp);
                self.state.const_ints.insert(dst, *i);
                dst
            }
            HirLiteral::Float(_) => self.alloc_clean(CONST_TOP_VAL, sp),
            HirLiteral::Bool(b) => {
                let dst = self.alloc_clean(pack_const_int(i64::from(*b)), sp);
                self.state.const_bools.insert(dst, *b);
                dst
            }
            HirLiteral::Null => {
                let dst = self.alloc_clean(CONST_TOP_VAL, sp);
                self.emit_ts(TS_OP_SET, dst, 0, TS_MAYBE_NULL, sp);
                *self.state.ts_may_unsafe.entry(dst).or_insert(0) |= TS_MAYBE_NULL;
                dst
            }
            HirLiteral::Str(s) => {
                let dst = self.alloc_clean(pack_const_str(fnv1a_56(s.as_bytes())), sp);
                self.state.const_strs.insert(dst, s.clone());
                self.state
                    .var_templates
                    .insert(dst, TemplateVal::from_literal(s.clone()));
                dst
            }
            HirLiteral::Regex { pattern, flags } => {
                let dst = self.alloc_clean(CONST_TOP_VAL, sp);
                self.state
                    .const_regexes
                    .insert(dst, format_regex_with_flags(pattern, flags));
                dst
            }
        }
    }

    fn lower_binary(&mut self, op: BinOp, left: &HirExpr, right: &HirExpr, sp: (u32, u32)) -> u16 {
        let lv = self.lower_expr(left);
        let rv = self.lower_expr(right);
        let dst = self.alloc_var();

        // Theorem 9: Python `pathlib.Path` `/` operator joins paths (NOT integer division!).
        if op == BinOp::Div && self.is_path_typed_var(lv) {
            if let (Some(ls), Some(rs)) = (
                self.state.const_strs.get(&lv).cloned(),
                self.state.const_strs.get(&rv).cloned(),
            ) {
                let joined = join_const_paths(&ls, &rs);
                self.emit_kill(dst, pack_const_str(fnv1a_56(joined.as_bytes())), sp);
                self.state.const_strs.insert(dst, joined.clone());
                self.state
                    .var_templates
                    .insert(dst, TemplateVal::from_literal(joined));
            } else {
                let tpl = self.combine_path_templates(lv, rv);
                self.emit_merge(MERGE_STR_CONCAT, dst, lv, rv, sp);
                self.state.var_templates.insert(dst, tpl);
            }
            self.state.var_types.insert(dst, "Path".to_string());
            return dst;
        }

        if op == BinOp::Mod && self.state.const_strs.contains_key(&lv) {
            let fmt = self.state.const_strs[&lv].clone();
            let (tpl, used_vars) = build_printf_template(&fmt, &[rv], &self.state.const_strs);
            if used_vars.is_empty() {
                self.emit_kill(dst, pack_const_str(fnv1a_56(tpl.text.as_bytes())), sp);
                self.state.const_strs.insert(dst, tpl.text.clone());
            } else {
                self.emit_copy(dst, lv, sp);
                for av in used_vars {
                    self.emit_merge(MERGE_STR_CONCAT, dst, dst, av, sp);
                }
            }
            self.state.var_templates.insert(dst, tpl);
            return dst;
        }
        if matches!(op, BinOp::Div | BinOp::Mod) {
            self.emit_div_zero_check(rv, sp);
        }

        let is_str_concat = op == BinOp::Concat
            || (op == BinOp::Add
                && (self.state.const_strs.contains_key(&lv)
                    || self.state.const_strs.contains_key(&rv)
                    || self.state.var_templates.contains_key(&lv)
                    || self.state.var_templates.contains_key(&rv)));
        if is_str_concat {
            if let (Some(ls), Some(rs)) = (
                self.state.const_strs.get(&lv).cloned(),
                self.state.const_strs.get(&rv).cloned(),
            ) {
                let joined = format!("{ls}{rs}");
                self.emit_kill(dst, pack_const_str(fnv1a_56(joined.as_bytes())), sp);
                self.state.const_strs.insert(dst, joined.clone());
                self.state
                    .var_templates
                    .insert(dst, TemplateVal::from_literal(joined));
                return dst;
            }
            let combined = self.combine_templates(lv, rv);
            self.emit_merge(MERGE_STR_CONCAT, dst, lv, rv, sp);
            if let Some(tpl) = combined {
                self.state.var_templates.insert(dst, tpl);
            }
            return dst;
        }

        if matches!(self.language, "c" | "cpp")
            && matches!(op, BinOp::Add | BinOp::Sub)
            && (self.state.ts_may_unsafe.get(&lv).copied().unwrap_or(0) & TS_ALLOCATED) != 0
        {
            self.emit_copy(dst, lv, sp);
            self.emit_ts(TS_OP_SET, dst, 0, TS_PTR_OFFSET, sp);
            *self.state.ts_may_unsafe.entry(dst).or_insert(0) |= TS_ALLOCATED | TS_PTR_OFFSET;
            return dst;
        }

        // Theorem 6: Constant folding for ints, bools, and strings (including `in` / `not in`).
        if let (Some(&a), Some(&b)) = (
            self.state.const_ints.get(&lv),
            self.state.const_ints.get(&rv),
        ) {
            let folded_int = match op {
                BinOp::Add => Some(a.wrapping_add(b)),
                BinOp::Sub => Some(a.wrapping_sub(b)),
                BinOp::Mul => Some(a.wrapping_mul(b)),
                BinOp::Div if b != 0 && !(a == i64::MIN && b == -1) => Some(a / b),
                BinOp::Mod if b != 0 && !(a == i64::MIN && b == -1) => Some(a % b),
                BinOp::BitAnd => Some(a & b),
                BinOp::BitOr => Some(a | b),
                BinOp::BitXor => Some(a ^ b),
                BinOp::Shl if (0..64).contains(&b) => Some(a.wrapping_shl(b as u32)),
                BinOp::Shr if (0..64).contains(&b) => Some(a.wrapping_shr(b as u32)),
                _ => None,
            };
            if let Some(res) = folded_int {
                self.emit_kill(dst, pack_const_int(res), sp);
                self.state.const_ints.insert(dst, res);
                return dst;
            }
            let folded_bool = match op {
                BinOp::Eq | BinOp::Is => Some(a == b),
                BinOp::Ne | BinOp::IsNot => Some(a != b),
                BinOp::Lt => Some(a < b),
                BinOp::Le => Some(a <= b),
                BinOp::Gt => Some(a > b),
                BinOp::Ge => Some(a >= b),
                _ => None,
            };
            if let Some(res) = folded_bool {
                self.emit_kill(dst, pack_const_int(i64::from(res)), sp);
                self.state.const_bools.insert(dst, res);
                return dst;
            }
        }
        if let (Some(&a), Some(&b)) = (
            self.state.const_bools.get(&lv),
            self.state.const_bools.get(&rv),
        ) {
            let folded = match op {
                BinOp::And => Some(a && b),
                BinOp::Or => Some(a || b),
                BinOp::Eq | BinOp::Is => Some(a == b),
                BinOp::Ne | BinOp::IsNot => Some(a != b),
                _ => None,
            };
            if let Some(res) = folded {
                self.emit_kill(dst, pack_const_int(i64::from(res)), sp);
                self.state.const_bools.insert(dst, res);
                return dst;
            }
        }
        if let Some(ls) = self.state.const_strs.get(&lv) {
            if let Some(rs) = self.state.const_strs.get(&rv) {
                let folded = match op {
                    BinOp::Eq | BinOp::Is => Some(ls == rs),
                    BinOp::Ne | BinOp::IsNot => Some(ls != rs),
                    BinOp::In => Some(rs.contains(ls.as_str())),
                    BinOp::NotIn => Some(!rs.contains(ls.as_str())),
                    _ => None,
                };
                if let Some(res) = folded {
                    self.emit_kill(dst, pack_const_int(i64::from(res)), sp);
                    self.state.const_bools.insert(dst, res);
                    return dst;
                }
            } else if let Some(list) = self.state.const_allowlists.get(&rv)
                && matches!(op, BinOp::In | BinOp::NotIn)
            {
                let found = list.iter().any(|item| item == ls);
                let res = if op == BinOp::In { found } else { !found };
                self.emit_kill(dst, pack_const_int(i64::from(res)), sp);
                self.state.const_bools.insert(dst, res);
                return dst;
            }
        }

        let abi_op = match op {
            BinOp::Add => Some(BIN_ADD),
            BinOp::Sub => Some(BIN_SUB),
            BinOp::Mul => Some(BIN_MUL),
            BinOp::Div => Some(BIN_DIV),
            BinOp::Mod => Some(BIN_MOD),
            BinOp::Eq | BinOp::Is => Some(BIN_EQ),
            BinOp::Ne | BinOp::IsNot => Some(BIN_NE),
            BinOp::Lt => Some(BIN_LT),
            BinOp::Le => Some(BIN_LE),
            BinOp::Gt => Some(BIN_GT),
            BinOp::Ge => Some(BIN_GE),
            BinOp::BitAnd => Some(BIN_AND),
            BinOp::BitOr => Some(BIN_OR),
            BinOp::BitXor => Some(BIN_XOR),
            _ => None,
        };
        if let Some(aux) = abi_op {
            self.emit_op(OP_CONST_BINOP, aux, dst, lv, rv, 0, sp);
        } else {
            self.emit_merge(0, dst, lv, rv, sp);
        }
        dst
    }

    fn lower_template(&mut self, parts: &[HirTemplatePart], sp: (u32, u32)) -> u16 {
        let dst = self.alloc_clean(CONST_TOP_VAL, sp);
        let mut tpl = TemplateVal::from_literal(String::new());
        let mut all_const = true;
        let mut full_const = String::new();

        for part in parts {
            match part {
                HirTemplatePart::Literal(s) => {
                    tpl.text.push_str(s);
                    full_const.push_str(s);
                }
                HirTemplatePart::Expr(e) => {
                    let ev = self.lower_expr(e);
                    if let Some(cs) = self.state.const_strs.get(&ev).cloned() {
                        tpl.text.push_str(&cs);
                        full_const.push_str(&cs);
                    } else {
                        all_const = false;
                        let part_tpl = self
                            .state
                            .var_templates
                            .get(&ev)
                            .cloned()
                            .unwrap_or_else(|| TemplateVal::from_var(ev));
                        tpl = tpl.concat(&part_tpl);
                        self.emit_merge(MERGE_STR_CONCAT, dst, dst, ev, sp);
                    }
                }
            }
        }
        if all_const {
            self.emit_kill(dst, pack_const_str(fnv1a_56(full_const.as_bytes())), sp);
            self.state.const_strs.insert(dst, full_const);
        }
        self.state.var_templates.insert(dst, tpl);
        dst
    }

    fn lift_closure(&mut self, params: &[HirParam], body: &[HirStmt], sp: (u32, u32)) -> u16 {
        self.closure_counter += 1;
        let cname = format!("__closure_{}", self.closure_counter);
        let qname = format!("{}::{cname}", self.qualified_name);

        let own: HashSet<&str> = params.iter().map(|p| p.name.as_str()).collect();
        let mut free = Vec::new();
        collect_free_idents_stmts(body, &own, &mut free);

        let mut captured = Vec::new();
        let mut full_params = params.to_vec();
        for name in free {
            if full_params.len() >= MAPLE_MAX_PARAMS {
                break;
            }
            if let Some(&outer_v) = self.var_table.get(&name)
                && !full_params.iter().any(|p| p.name == name)
            {
                captured.push(outer_v);
                full_params.push(HirParam {
                    name,
                    ty: self.state.var_types.get(&outer_v).cloned(),
                    annotations: Vec::new(),
                    default: None,
                    span: Span::new(sp.0, sp.1),
                });
            }
        }

        let closure_fn = HirFn {
            name: cname,
            class_name: self.class_name.clone(),
            params: full_params,
            return_ty: None,
            annotations: Vec::new(),
            is_method: false,
            is_constructor: false,
            is_async: false,
            is_test: self.is_test,
            body: body.to_vec(),
            span: Span::new(sp.0, sp.1),
        };
        let mut sub = FnCompiler::new(
            self.file_id,
            self.language,
            &closure_fn,
            qname.clone(),
            self.class_name.clone(),
            &[],
            false,
            self.module_consts,
            self.host_ctx,
        );
        sub.compile_body(&closure_fn.body);
        let (lfn, nested, syn_imps) = sub.finish();
        self.nested_fns.push(lfn);
        self.nested_fns.extend(nested);
        self.synthetic_imports.extend(syn_imps);

        let dst = self.alloc_clean(CONST_TOP_VAL, sp);
        self.state.closure_bindings.insert(dst, (qname, captured));
        dst
    }

    // -------------------------------------------------------------------------
    // Call Lowering (Declarative Dispatch + General Language Semantics)
    // -------------------------------------------------------------------------

    fn lower_call(
        &mut self,
        callee: &HirExpr,
        args: &[HirArg],
        is_new: bool,
        sp: (u32, u32),
    ) -> u16 {
        let (full_callee, method_leaf, recv_expr_opt) = decompose_callee(callee);
        let recv_var = recv_expr_opt.map(|re| self.lower_expr(re));
        let recv_expr_lower = recv_expr_opt
            .and_then(expr_dotted_path)
            .map(|s| s.to_ascii_lowercase());
        let recv_type_lower = recv_var
            .and_then(|rv| self.state.var_types.get(&rv))
            .map(|s| s.to_ascii_lowercase());

        let mut arg_vars = Vec::with_capacity(args.len());
        let mut const_arg_strs = Vec::with_capacity(args.len());
        let is_route_reg = is_route_registration_call(&method_leaf.to_ascii_lowercase(), args);
        for (arg_idx, a) in args.iter().enumerate() {
            // Inline route handler closures (`app.get("/x", (req, res) => ...)`) are HTTP entrypoints.
            if is_route_reg
                && arg_idx >= 1
                && let HirExpr::Closure { params, body, .. } = &a.value
            {
                let prev_len = self.nested_fns.len();
                let own_param_count = params.len().min(MAPLE_MAX_PARAMS);
                let av = self.lift_closure(params, body, sp);
                let captured_outer = self
                    .state
                    .closure_bindings
                    .get(&av)
                    .map(|(_, caps)| caps.clone())
                    .unwrap_or_default();
                if let Some(lifted) = self.nested_fns.get_mut(prev_len) {
                    lifted.is_entrypoint = true;
                    // Seed ONLY the closure's own declared parameters — NEVER captured outer variables!
                    for p in 0..own_param_count {
                        let p_low = lifted
                            .param_names
                            .get(p)
                            .map(|s| s.to_ascii_lowercase())
                            .unwrap_or_default();
                        if !matches!(
                            p_low.as_str(),
                            "self" | "this" | "cls" | "res" | "resp" | "response" | "w" | "out"
                        ) && let Some(inst) = lifted.insts.get_mut(p)
                            && inst.op == OP_SOURCE
                        {
                            inst.imm |= BIT_HTTP_PARAM;
                        }
                    }
                    // For captured outer constants (e.g. `const BASE = path.resolve("/srv/docs")`),
                    // kill placeholder `ALL_INJECTION_HAZ` so merging with a sanitized param cannot
                    // fabricate a false hazard bit!
                    for (ci, &outer_v) in captured_outer.iter().enumerate() {
                        let p = own_param_count + ci;
                        if let Some(inst) = lifted.insts.get_mut(p)
                            && inst.op == OP_SOURCE
                        {
                            if let Some(cs) = self.state.const_strs.get(&outer_v) {
                                inst.op = OP_KILL;
                                inst.imm = pack_const_str(fnv1a_56(cs.as_bytes())) as u64;
                            } else if let Some(&ci_val) = self.state.const_ints.get(&outer_v) {
                                inst.op = OP_KILL;
                                inst.imm = pack_const_int(ci_val) as u64;
                            } else if let Some(&cb_val) = self.state.const_bools.get(&outer_v) {
                                inst.op = OP_KILL;
                                inst.imm = pack_const_int(i64::from(cb_val)) as u64;
                            }
                        }
                    }
                }
                const_arg_strs.push(None);
                arg_vars.push(av);
                continue;
            }
            let av = self.lower_expr(&a.value);
            // C/C++ `&out_ptr` passed as an out-parameter may initialize the pointer (e.g. `strtol(s, &end, 10)`).
            if matches!(self.language, "c" | "cpp")
                && let HirExpr::AddressOf { expr: inner, .. } = &a.value
                && let Some(iv) = self.resolve_expr_var(inner)
            {
                self.emit_ts(TS_OP_CLEAR, iv, 0, TS_MAYBE_NULL, sp);
                if let Some(e) = self.state.ts_may_unsafe.get_mut(&iv) {
                    *e &= !TS_MAYBE_NULL;
                }
            }
            if let Some(aname) = &a.name {
                let bv = self.state.const_bools.get(&av).copied();
                let iv = self.state.const_ints.get(&av).copied();
                if is_tls_disable_kv(aname, bv, iv) {
                    self.direct_findings.push(DirectFinding {
                        rule_id: 19,
                        span: sp,
                        message: format!("TLS certificate verification disabled via `{aname}`."),
                    });
                }
            }
            const_arg_strs.push(self.state.const_strs.get(&av).cloned());
            arg_vars.push(av);
        }

        let leaf_low = method_leaf.to_ascii_lowercase();
        let full_low = full_callee.to_ascii_lowercase();

        // Record PHP `require_once`/`include` and CommonJS `require` with constant path as workspace imports
        if matches!(
            leaf_low.as_str(),
            "require" | "require_once" | "include" | "include_once"
        ) && let Some(Some(mod_path)) = const_arg_strs.first()
        {
            self.synthetic_imports.push(HirImport {
                module: mod_path.clone(),
                names: Vec::new(),
                span: Span::new(sp.0, sp.1),
            });
        }

        // Rust numeric `.parse::<T>()` (`i8`..`u128`/`usize`/`isize`/`f32`/`f64`) -> numeric sanitizer
        if self.language == "rust"
            && let Some(rv) = recv_var
            && (leaf_low == "parse" || leaf_low.starts_with("parse::<"))
            && arg_vars.is_empty()
            && is_rust_numeric_parse(&full_low, &leaf_low)
        {
            let dst = self.alloc_var();
            self.emit_copy(dst, rv, sp);
            self.emit_san(dst, dst, ALL_INJECTION_HAZ, sp);
            self.emit_cs_inter(dst, dst, NUMERIC_CHARSET, sp);
            return dst;
        }

        let ctor_leaf = leaf_low.split('<').next().unwrap_or(&leaf_low).trim();

        // Empty list/map constructors (`new ArrayList<>()`, `new LinkedList<>()`, `new HashMap<>()`)
        if is_new
            && matches!(
                ctor_leaf,
                "arraylist"
                    | "linkedlist"
                    | "vector"
                    | "list"
                    | "hashmap"
                    | "treemap"
                    | "linkedhashmap"
                    | "concurrenthashmap"
                    | "hashtable"
                    | "map"
                    | "dictionary"
            )
            && arg_vars.is_empty()
        {
            let dst = self.alloc_clean(CONST_TOP_VAL, sp);
            self.state.var_types.insert(dst, ctor_leaf.to_string());
            if matches!(ctor_leaf, "arraylist" | "linkedlist" | "vector" | "list") {
                self.state.list_elems.insert(dst, Vec::new());
            }
            return dst;
        }

        // In-memory string builder constructors (`new StringBuilder("SELECT ")`, `new StringBuffer(...)`)
        if is_new && matches!(ctor_leaf, "stringbuilder" | "stringbuffer" | "stringwriter") {
            let dst = self.alloc_clean(CONST_TOP_VAL, sp);
            self.state.var_types.insert(dst, ctor_leaf.to_string());
            if let Some(&a0) = arg_vars.first() {
                self.emit_copy(dst, a0, sp);
                self.state.copy_meta(a0, dst);
            } else {
                self.state
                    .var_templates
                    .insert(dst, TemplateVal::from_literal(String::new()));
            }
            return dst;
        }

        // PHP `curl_setopt` TLS bypass & SSRF
        if leaf_low == "curl_setopt" && args.len() >= 3 {
            let opt_name = expr_ident_name(&args[1].value).unwrap_or("");
            if is_tls_disable_kv(
                opt_name,
                self.state.const_bools.get(&arg_vars[2]).copied(),
                self.state.const_ints.get(&arg_vars[2]).copied(),
            ) {
                self.direct_findings.push(DirectFinding {
                    rule_id: 19,
                    span: sp,
                    message: format!("TLS certificate verification disabled via `{opt_name}`."),
                });
            }
            if opt_name.eq_ignore_ascii_case("CURLOPT_URL") {
                self.emit_sink_with_meta(5, HAZ_SSRF, None, arg_vars[2], sp);
            }
        }

        // 1. Container mutators: key-sensitive `OP_STORE_KEY` for `map.put(k, v)`/`map.set(k, v)`,
        //    element-sensitive tracking for small lists (`add`/`remove(idx)`), and allowlist invalidation.
        if matches!(leaf_low.as_str(), "put" | "set")
            && let Some(rv) = recv_var
            && arg_vars.len() == 2
        {
            self.state.const_allowlists.remove(&rv);
            let kv = arg_vars[0];
            let vv = arg_vars[1];
            if let Some(elems) = self.state.list_elems.get_mut(&rv) {
                if let Some(&idx_i) = self.state.const_ints.get(&kv)
                    && idx_i >= 0
                    && (idx_i as usize) < elems.len()
                {
                    elems[idx_i as usize] = vv;
                } else {
                    self.state.list_elems.remove(&rv);
                }
            }
            let key_obj = self.state.resolve_alias(rv);
            if let Some(ks) = self.state.const_strs.get(&kv).cloned() {
                self.emit_op(OP_STORE_KEY, 1, key_obj, 0, vv, fnv1a_56(ks.as_bytes()), sp);
            } else {
                self.emit_op(OP_STORE_KEY, 0, key_obj, kv, vv, 0, sp);
            }
            // Theorem 11: Return early for ordinary map/container `put`/`set` (never emit whole-map
            // speculative merges), while letting sink-matched calls (`session.set`, `res.set`, etc.)
            // continue to declarative sink lowering!
            if lookup_sink(
                self.language,
                &full_callee,
                &method_leaf,
                recv_expr_lower.as_deref(),
                recv_type_lower.as_deref(),
            )
            .is_none()
            {
                return self.alloc_clean(CONST_TOP_VAL, sp);
            }
        } else if leaf_low == "remove"
            && let Some(rv) = recv_var
            && arg_vars.len() == 1
        {
            self.state.const_allowlists.remove(&rv);
            if let Some(elems) = self.state.list_elems.get_mut(&rv) {
                if let Some(&idx_i) = self.state.const_ints.get(&arg_vars[0])
                    && idx_i >= 0
                    && (idx_i as usize) < elems.len()
                {
                    elems.remove(idx_i as usize);
                } else {
                    self.state.list_elems.remove(&rv);
                }
            }
        } else if matches!(
            leaf_low.as_str(),
            "append"
                | "push"
                | "add"
                | "extend"
                | "insert"
                | "unshift"
                | "splice"
                | "array_push"
                | "array_unshift"
                | "array_splice"
        ) {
            if let Some(rv) = recv_var {
                self.state.const_allowlists.remove(&rv);
                if matches!(leaf_low.as_str(), "add" | "append" | "push") && arg_vars.len() == 1 {
                    if let Some(elems) = self.state.list_elems.get_mut(&rv) {
                        if elems.len() < 32 {
                            elems.push(arg_vars[0]);
                        } else {
                            self.state.list_elems.remove(&rv);
                        }
                    }
                } else {
                    self.state.list_elems.remove(&rv);
                }
                for &av in &arg_vars {
                    self.emit_merge(0, rv, rv, av, sp);
                }
            } else if let Some(&a0) = arg_vars.first()
                && matches!(
                    leaf_low.as_str(),
                    "array_push" | "array_unshift" | "array_splice"
                )
            {
                self.state.const_allowlists.remove(&a0);
                self.state.list_elems.remove(&a0);
                for &av in &arg_vars[1..] {
                    self.emit_merge(0, a0, a0, av, sp);
                }
            }
        }

        // 2. Direct posture checks (Primitive #4)
        if let Some(drule) =
            lookup_direct_call(self.language, &full_callee, &method_leaf, &const_arg_strs)
        {
            self.direct_findings.push(DirectFinding {
                rule_id: drule.rule_id,
                span: sp,
                message: drule.message.to_string(),
            });
        }
        if is_new && leaf_low == "random" {
            self.direct_findings.push(DirectFinding {
                rule_id: 18,
                span: sp,
                message: "Non-cryptographic Random PRNG instantiated.".to_string(),
            });
        }

        // 3b. POSIX C `<regex.h>` `regcomp(&re, pattern, flags)`
        if leaf_low == "regcomp"
            && args.len() >= 2
            && let Some(re_v) = self.resolve_expr_var(&args[0].value)
            && let Some(&pat_v) = arg_vars.get(1)
            && let Some(pat) = self.state.const_strs.get(&pat_v).cloned()
        {
            let has_newline_flag = args.get(2).is_some_and(|a| {
                expr_dotted_path(&a.value).is_some_and(|p| p.contains("REG_NEWLINE"))
            });
            if !has_newline_flag {
                self.state.const_regexes.insert(re_v, pat);
            }
        }

        // 3. Compiled regex tracking
        if matches!(
            full_low.as_str(),
            "re.compile"
                | "pattern.compile"
                | "regex::new"
                | "regexp.mustcompile"
                | "regexp.compile"
                | "regexp"
                | "std::regex"
                | "regex"
        ) && let Some(&a0) = arg_vars.first()
            && let Some(p) = self
                .state
                .const_regexes
                .get(&a0)
                .cloned()
                .or_else(|| self.state.const_strs.get(&a0).cloned())
        {
            let flags = arg_vars
                .get(1)
                .and_then(|v| self.state.const_strs.get(v).cloned())
                .or_else(|| args.get(1).and_then(|a| expr_dotted_path(&a.value)))
                .unwrap_or_default();
            let fl = flags.to_ascii_lowercase();
            if !fl.contains("multiline")
                && !fl.contains("verbose")
                && !fl.contains('m')
                && !fl.contains('x')
                && !fl.contains('y')
            {
                let dst = self.alloc_clean(CONST_TOP_VAL, sp);
                let norm = if !flags.is_empty() && flags.bytes().all(|b| b.is_ascii_alphabetic()) {
                    format_regex_with_flags(&p, &flags)
                } else {
                    p
                };
                self.state.const_regexes.insert(dst, norm);
                return dst;
            }
        }

        // 4. Canonical path / 1-arg full-URL parser tracking
        if matches!(
            leaf_low.as_str(),
            "realpath"
                | "abspath"
                | "canonicalize"
                | "getcanonicalpath"
                | "getfullpath"
                | "resolve"
                | "clean"
        ) && let Some(sv) = arg_vars.first().copied().or(recv_var)
        {
            let dst = self.alloc_var();
            self.emit_copy(dst, sv, sp);
            self.state.copy_meta(sv, dst);
            // Multi-arg `path.resolve(base, rel, ...)` joins all segments before canonicalizing!
            if arg_vars.len() > 1 {
                self.state.const_strs.remove(&dst);
                for &extra in &arg_vars[1..] {
                    self.emit_merge(MERGE_STR_CONCAT, dst, dst, extra, sp);
                }
            }
            if leaf_low != "clean" {
                let src_root = if arg_vars.len() > 1 {
                    self.state.resolve_alias(*arg_vars.last().unwrap())
                } else {
                    self.state.resolve_alias(sv)
                };
                self.state.var_canonical_path_src.insert(dst, src_root);
            }
            return dst;
        }
        let is_url_parse = (matches!(leaf_low.as_str(), "urlparse" | "urlsplit" | "parse")
            && (full_low.contains("url") || full_low.contains("uri")))
            || (is_new && matches!(leaf_low.as_str(), "url" | "uri"));
        if is_url_parse && arg_vars.len() == 1 {
            let sv = arg_vars[0];
            let dst = self.alloc_var();
            self.emit_copy(dst, sv, sp);
            self.state.copy_meta(sv, dst);
            self.state
                .var_url_parsed_from
                .insert(dst, self.state.resolve_alias(sv));
            return dst;
        }

        // 5. C/C++ format string & memory-copy bounds checks (MUST run before format lowering!)
        if matches!(self.language, "c" | "cpp") {
            self.check_c_memory_and_format_calls(&leaf_low, args, &arg_vars, &const_arg_strs, sp);
        }

        // 6. String formatting & path joining (Theorem 1A)
        if let Some(fmt_dst) = self.try_lower_string_format(
            &full_low,
            &leaf_low,
            recv_var,
            recv_expr_lower.as_deref(),
            &arg_vars,
            is_new,
            sp,
        ) {
            return fmt_dst;
        }

        // 6b. Theorem 6: Small-string constant micro-evaluator (`<= 256` bytes, UTF-8 safe).
        if let Some(const_dst) = self.try_eval_const_string_call(
            &full_low, &leaf_low, ctor_leaf, recv_var, &arg_vars, is_new, sp,
        ) {
            return const_dst;
        }

        // 7. Single-byte `.replace` & regex strip (Law 7 & Law 11)
        if let Some(rep_dst) =
            self.try_lower_strip_or_replace(&full_low, &leaf_low, recv_var, &arg_vars, sp)
        {
            return rep_dst;
        }

        // 8. Typestate transitions & checks
        if let Some(ts_rule) = lookup_typestate(self.language, &full_callee, &method_leaf)
            && let Some(ts_dst) = self.apply_typestate_rule(
                ts_rule.action,
                recv_var,
                &arg_vars,
                args,
                &const_arg_strs,
                sp,
            )
        {
            return ts_dst;
        }

        // 9. Constant-template XSS verification via `maple_verify::verify_template_xss`
        if let Some(tpl_rule) = lookup_template_rule(self.language, &full_callee, &method_leaf) {
            let tpl_arg = if leaf_low == "render" {
                args.iter()
                    .position(|a| a.name.as_deref() == Some("inline"))
                    .and_then(|i| arg_vars.get(i).copied())
            } else {
                arg_vars.get(tpl_rule.template_arg).copied()
            };
            if let Some(tv) = tpl_arg
                && let Some(tpl_str) = self.state.const_strs.get(&tv).cloned()
            {
                if matches!(
                    verify_template_xss(&tpl_str, tpl_rule.syntax),
                    SinkVerdict::Injectable { .. }
                ) {
                    for &av in &arg_vars {
                        if av != tv {
                            self.emit_sink_with_meta(3, HAZ_XSS, Some("html"), av, sp);
                        }
                    }
                }
                return self.alloc_clean(CONST_TOP_VAL, sp);
            }
        }

        // 10a. PHP `filter_var($x, FILTER_SANITIZE_* / FILTER_VALIDATE_*)` exact ext/filter charsets
        if matches!(self.language, "php" | "php_only")
            && leaf_low == "filter_var"
            && args.len() >= 2
            && let Some(&payload_v) = arg_vars.first()
            && let Some(flag_name) = expr_dotted_path(&args[1].value)
        {
            let flag_up = flag_name.to_ascii_uppercase();
            if let Some((cs, clear_mask, mark_html_esc)) = php_filter_var_spec(&flag_up) {
                let dst = self.alloc_var();
                self.emit_copy(dst, payload_v, sp);
                let pre_origin = self
                    .state
                    .var_pre_strip_var
                    .get(&payload_v)
                    .copied()
                    .unwrap_or(payload_v);
                self.state.var_pre_strip_var.insert(dst, pre_origin);
                if clear_mask != 0 {
                    self.emit_san(dst, dst, clear_mask, sp);
                }
                self.emit_cs_inter(dst, dst, cs, sp);
                if mark_html_esc {
                    self.state.var_html_escaped.insert(dst);
                }
                return dst;
            }
        }

        // 10. Stdlib / RFC Sanitizers (`catalog::lookup_sanitizer`)
        if let Some(san_rule) = lookup_sanitizer(self.language, &full_callee, &method_leaf) {
            // Procedural 2-arg SQL escapers like `mysqli_real_escape_string($conn, $u)` take arg 1
            let payload_opt = if san_rule.charset_effect == CharsetEffect::AfterSqlEscape
                && recv_var.is_none()
                && arg_vars.len() >= 2
            {
                Some(arg_vars[1])
            } else {
                arg_vars.first().copied().or(recv_var)
            };
            if let Some(payload_v) = payload_opt {
                let dst = self.alloc_var();
                self.emit_copy(dst, payload_v, sp);
                let pre_origin = self
                    .state
                    .var_pre_strip_var
                    .get(&payload_v)
                    .copied()
                    .unwrap_or(payload_v);
                self.state.var_pre_strip_var.insert(dst, pre_origin);
                if san_rule.clear_mask != 0 {
                    self.emit_san(dst, dst, san_rule.clear_mask, sp);
                }
                let cs_opt = match san_rule.charset_effect {
                    CharsetEffect::None => None,
                    CharsetEffect::Fixed(cs) => Some(cs),
                    CharsetEffect::AfterSqlEscape => Some(MapleCharSet128::after_sql_escape()),
                    CharsetEffect::PhpHtmlEscape => {
                        let arg_texts: Vec<String> = args
                            .iter()
                            .map(|a| expr_dotted_path(&a.value).unwrap_or_default())
                            .collect();
                        Some(charset_for_php_html_escape(&arg_texts))
                    }
                };
                if let Some(cs) = cs_opt {
                    self.emit_cs_inter(dst, dst, cs, sp);
                    if (san_rule.clear_mask & HAZ_XSS) != 0
                        && !cs.contains_byte(b'<')
                        && !cs.contains_byte(b'"')
                        && !cs.contains_byte(b'\'')
                    {
                        self.state.var_html_escaped.insert(dst);
                    }
                }
                return dst;
            }
        }

        // 10b. Reversible Decoders (Theorem 1C): propagate taint & restore ALL_INJECTION_HAZ + ALL charset
        // from pre-encoded/pre-guarded provenance while keeping clean inputs clean!
        if is_reversible_decoder(&full_callee, &method_leaf)
            && let Some(payload_v) = arg_vars.first().copied().or(recv_var)
        {
            let dst = self.alloc_var();
            let origin_v = self
                .state
                .var_pre_strip_var
                .get(&payload_v)
                .copied()
                .unwrap_or(payload_v);
            if origin_v != payload_v {
                self.emit_merge(0, dst, payload_v, origin_v, sp);
            } else {
                self.emit_copy(dst, payload_v, sp);
            }
            self.state.var_pre_strip_var.insert(dst, origin_v);
            return dst;
        }

        // 11. PHP `file_get_contents("php://input")` is an HTTP body source
        if leaf_low == "file_get_contents"
            && const_arg_strs
                .first()
                .and_then(|s| s.as_deref())
                .is_some_and(|s| s.eq_ignore_ascii_case("php://input"))
        {
            let dst = self.alloc_var();
            self.has_explicit_source = true;
            self.emit_source(dst, BIT_HTTP_BODY | ALL_INJECTION_HAZ, sp);
            return dst;
        }

        // 12. Source calls (`catalog::lookup_source_call`)
        if let Some(src_mask) = lookup_source_call(self.language, &full_callee, &method_leaf) {
            let dst = self.alloc_var();
            self.has_explicit_source = true;
            self.emit_source(dst, src_mask, sp);
            // Primitive D: C/C++ Pointer-Base Projection for out-parameter I/O sources
            // (`recv(sock, (char *)(data + dataLen), ...)`, `fgets(data + off, ...)`, `fread`, `read`, `scanf`/`fscanf`)
            if matches!(leaf_low.as_str(), "gets" | "fgets" | "fgetws" | "fread")
                && let Some(arg0) = args.first()
            {
                let target_v = self
                    .resolve_base_ptr_var(&arg0.value)
                    .or_else(|| arg_vars.first().copied());
                if let Some(buf_v) = target_v {
                    self.emit_source(buf_v, src_mask, sp);
                    let root = self.state.resolve_alias(buf_v);
                    if root != buf_v {
                        self.emit_source(root, src_mask, sp);
                    }
                }
            } else if matches!(self.language, "c" | "cpp")
                && matches!(leaf_low.as_str(), "recv" | "recvfrom" | "read")
                && let Some(arg1) = args.get(1)
            {
                let target_v = self
                    .resolve_base_ptr_var(&arg1.value)
                    .or_else(|| arg_vars.get(1).copied());
                if let Some(buf_v) = target_v {
                    self.emit_source(buf_v, src_mask, sp);
                    let root = self.state.resolve_alias(buf_v);
                    if root != buf_v {
                        self.emit_source(root, src_mask, sp);
                    }
                }
            } else if matches!(self.language, "c" | "cpp")
                && matches!(leaf_low.as_str(), "scanf" | "fscanf" | "sscanf")
            {
                let start = if leaf_low == "scanf" { 1 } else { 2 };
                for a in args.iter().skip(start) {
                    if let Some(ov) = self.resolve_base_ptr_var(&a.value) {
                        self.emit_source(ov, src_mask, sp);
                        let root = self.state.resolve_alias(ov);
                        if root != ov {
                            self.emit_source(root, src_mask, sp);
                        }
                    }
                }
            } else if self.language == "bash" && leaf_low == "read" {
                for (i, a) in args.iter().enumerate() {
                    if let HirExpr::Ident { name, .. } = &a.value
                        && !name.starts_with('-')
                    {
                        self.emit_source(arg_vars[i], src_mask, sp);
                    }
                }
            } else if self.language == "rust"
                && leaf_low == "read_line"
                && let Some(&buf_v) = arg_vars.first()
            {
                self.emit_source(buf_v, src_mask, sp);
            }
            return dst;
        }

        // 13. Declarative Sink calls (`catalog::lookup_sink`) — MUST run before generic `.get(k)`!
        let (matched_sink, is_shell_builder_ret) = if let Some(sink_rule) = lookup_sink(
            self.language,
            &full_callee,
            &method_leaf,
            recv_expr_lower.as_deref(),
            recv_type_lower.as_deref(),
        ) {
            let shell_ret = self.lower_sink_call(
                sink_rule, &full_low, &leaf_low, recv_var, args, &arg_vars, sp,
            );
            // In PHP, `shell_exec` (including backtick `` `cmd` ``), `exec`, and `passthru`
            // both execute a shell command (sink checked above) AND return external stdout!
            if matches!(self.language, "php" | "php_only")
                && matches!(leaf_low.as_str(), "shell_exec" | "exec" | "system")
            {
                let dst = self.alloc_var();
                self.has_explicit_source = true;
                self.emit_source(dst, BIT_FILE_INPUT | ALL_INJECTION_HAZ, sp);
                return dst;
            }
            (true, shell_ret)
        } else {
            (false, false)
        };

        // Fluent shell command builder `.arg(x)` / `.args(xs)` (Theorem 5)
        if !matched_sink
            && matches!(leaf_low.as_str(), "arg" | "args")
            && let Some(rv) = recv_var
        {
            if (self.state.ts_may_unsafe.get(&rv).copied().unwrap_or(0) & TS_SHELL_CMD) != 0 {
                for &av in &arg_vars {
                    self.emit_sink_with_meta(2, HAZ_CMDI, Some("bash"), av, sp);
                }
                let dst = self.alloc_clean(CONST_TOP_VAL, sp);
                *self.state.ts_may_unsafe.entry(dst).or_insert(0) |= TS_SHELL_CMD;
                return dst;
            }
            // Safe non-shell command builder (`Command::new("ls").arg(user)`): propagate clean builder
            let dst = self.alloc_clean(CONST_TOP_VAL, sp);
            return dst;
        }

        // Single-arg and 2-arg `.get(key, [default])` / `.getOrDefault(key, default)` / `.fetch` (Theorem 1B)
        if !matched_sink
            && matches!(
                leaf_low.as_str(),
                "get" | "getordefault" | "get_or_default" | "fetch"
            )
            && let Some(rv) = recv_var
            && (arg_vars.len() == 1 || arg_vars.len() == 2)
        {
            let dst = self.alloc_var();
            if arg_vars.len() == 1
                && let Some(elems) = self.state.list_elems.get(&rv).cloned()
                && let Some(&idx_i) = self.state.const_ints.get(&arg_vars[0])
                && idx_i >= 0
                && (idx_i as usize) < elems.len()
            {
                let ev = elems[idx_i as usize];
                self.emit_copy(dst, ev, sp);
                self.state.copy_meta(ev, dst);
                return dst;
            }
            let key_obj = self.state.resolve_alias(rv);
            if let Some(ks) = self.state.const_strs.get(&arg_vars[0]).cloned() {
                self.emit_op(OP_LOAD_KEY, 1, dst, key_obj, 0, fnv1a_56(ks.as_bytes()), sp);
            } else {
                self.emit_op(OP_LOAD_KEY, 0, dst, key_obj, arg_vars[0], 0, sp);
            }
            if arg_vars.len() == 1 && leaf_low == "get" {
                self.emit_ts(TS_OP_SET, dst, 0, TS_MAYBE_NULL, sp);
                *self.state.ts_may_unsafe.entry(dst).or_insert(0) |= TS_MAYBE_NULL;
            } else if arg_vars.len() == 2 {
                let def_v = arg_vars[1];
                let is_const_def = self.state.const_strs.contains_key(&def_v)
                    || self.state.const_ints.contains_key(&def_v)
                    || self.state.const_bools.contains_key(&def_v);
                if !is_const_def {
                    self.emit_merge(0, dst, dst, def_v, sp);
                }
            }
            return dst;
        }

        // In-memory string builder `.append(x)` / `.push_str(x)` / `.write_str(x)` / `.writestring(x)` (Theorem 1D)
        if !matched_sink
            && matches!(
                leaf_low.as_str(),
                "append" | "push_str" | "write_str" | "writestring"
            )
            && let Some(rv) = recv_var
            && let Some(&a0) = arg_vars.first()
        {
            if let (Some(ls), Some(rs)) = (
                self.state.const_strs.get(&rv).cloned(),
                self.state.const_strs.get(&a0).cloned(),
            ) && ls.len() + rs.len() <= 256
            {
                let joined = format!("{ls}{rs}");
                self.emit_kill(rv, pack_const_str(fnv1a_56(joined.as_bytes())), sp);
                self.state.const_strs.insert(rv, joined.clone());
                self.state
                    .var_templates
                    .insert(rv, TemplateVal::from_literal(joined));
                return rv;
            }
            let combined_tpl = self.combine_templates(rv, a0);
            self.emit_merge(MERGE_STR_CONCAT, rv, rv, a0, sp);
            self.state.const_strs.remove(&rv);
            if let Some(tpl) = combined_tpl {
                self.state.var_templates.insert(rv, tpl);
            }
            return rv;
        }

        // 14. Higher-order callback invocation (e.g. `[raw].map(x => eval(x))`)
        if matches!(
            leaf_low.as_str(),
            "map" | "foreach" | "filter" | "flatmap" | "then" | "each"
        ) && let Some(rv) = recv_var
            && let Some(&cb_v) = arg_vars.first()
            && let Some((closure_qname, captured)) = self.state.closure_bindings.get(&cb_v).cloned()
        {
            let mut cb_args = vec![rv];
            cb_args.extend(captured);
            return self.emit_user_call(
                &closure_qname,
                None,
                None,
                &cb_args,
                false,
                false,
                false,
                false,
                sp,
            );
        }

        // 15. User-defined / inter-procedural call site (or direct local closure call)
        if let HirExpr::Ident { name, .. } = callee
            && let Some(&fn_var) = self.var_table.get(name)
            && let Some((closure_qname, captured)) =
                self.state.closure_bindings.get(&fn_var).cloned()
        {
            let mut all_args = arg_vars;
            all_args.extend(captured);
            return self.emit_user_call(
                &closure_qname,
                None,
                None,
                &all_args,
                false,
                false,
                false,
                false,
                sp,
            );
        }

        let allow_speculative = !matched_sink
            && !is_pure_predicate_or_numeric(&leaf_low)
            && !is_prepared_param_setter(&leaf_low);
        let allow_zero_cat = !matched_sink && !is_non_exec_for_zero_catalog(&full_low, &leaf_low);
        let dst = self.emit_user_call(
            &full_callee,
            recv_var,
            recv_type_lower,
            &arg_vars,
            allow_speculative,
            allow_zero_cat,
            !matched_sink && allow_speculative,
            is_new,
            sp,
        );
        if is_shell_builder_ret {
            *self.state.ts_may_unsafe.entry(dst).or_insert(0) |= TS_SHELL_CMD;
        }
        if !matched_sink && is_string_view_passthrough(&leaf_low) {
            let src_tpl = recv_var
                .and_then(|rv| self.state.var_templates.get(&rv).cloned())
                .or_else(|| {
                    arg_vars
                        .first()
                        .and_then(|av| self.state.var_templates.get(av).cloned())
                });
            if let Some(tpl) = src_tpl {
                self.state.var_templates.insert(dst, tpl);
            }
            if let Some(rv) = recv_var
                && self.state.var_html_escaped.contains(&rv)
            {
                self.state.var_html_escaped.insert(dst);
            }
        }
        if is_new && !ctor_leaf.is_empty() {
            self.state.var_types.insert(dst, ctor_leaf.to_string());
        } else if full_low == "runtime.getruntime" {
            self.state.var_types.insert(dst, "Runtime".to_string());
        }
        dst
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_user_call(
        &mut self,
        callee_name: &str,
        recv_var: Option<u16>,
        receiver_type: Option<String>,
        arg_vars: &[u16],
        allow_speculative: bool,
        allow_zero_catalog: bool,
        allow_mnet: bool,
        is_new: bool,
        sp: (u32, u32),
    ) -> u16 {
        for (i, &av) in arg_vars.iter().take(MAPLE_MAX_PARAMS).enumerate() {
            self.emit_op(OP_ARG, i as u8, 0, av, 0, 0, sp);
        }
        let dst = self.alloc_var();
        let (blk_id, local_idx) = self.emit_op(
            OP_CALL_SUMMARY,
            0,
            dst,
            recv_var.unwrap_or(u16::MAX),
            0,
            u32::MAX as u64,
            sp,
        );
        self.pending_calls.push((
            blk_id,
            local_idx,
            PendingCallSite {
                inst_idx: 0,
                callee_name: callee_name.to_string(),
                receiver_type: receiver_type.clone(),
                arg_vars: arg_vars.to_vec(),
                dst_var: dst,
                span: sp,
            },
        ));

        let mut spec_insts: Vec<(u32, u32)> = Vec::new();

        // Theorem 1D: Speculative external-call value propagation (neutralized to OP_NOP by
        // `linker.rs` whenever `OP_CALL_SUMMARY` resolves to an internal workspace function!).
        if allow_speculative {
            if let Some(rv) = recv_var {
                let m = self.emit_op(OP_MERGE, 0, dst, dst, rv, 0, sp);
                spec_insts.push(m);
            }
            for &av in arg_vars {
                let is_const = self.state.const_strs.contains_key(&av)
                    || self.state.const_ints.contains_key(&av)
                    || self.state.const_bools.contains_key(&av);
                if !is_const {
                    let m = self.emit_op(OP_MERGE, 0, dst, dst, av, 0, sp);
                    spec_insts.push(m);
                }
            }
        }

        // Primitive B (Maple-MNET): L1-cache INT8 NEON/SSE2 neural contract proposer for
        // unresolved external framework/library APIs. Every emitted IR op is registered in
        // `spec_insts` (neutralized to OP_NOP if resolved internally by `linker.rs`) and
        // strictly gated by Maple's deterministic assembly solver + `maple-verify` provers!
        if allow_mnet && !self.is_test {
            let (recv_name, method_name) = split_callee_recv_method(callee_name);
            let eff_recv = receiver_type.as_deref().unwrap_or(recv_name);

            let mut mnet_ctx = CallContextFeatures {
                language: self.language,
                receiver: eff_recv,
                method: method_name,
                arg_count: arg_vars.len(),
                in_entrypoint: self.is_entrypoint,
                is_new,
                ret_is_used: true,
                ..Default::default()
            };

            for &av in arg_vars {
                let is_const_str = self.state.const_strs.contains_key(&av);
                let is_const = is_const_str
                    || self.state.const_ints.contains_key(&av)
                    || self.state.const_bools.contains_key(&av);
                if is_const_str {
                    mnet_ctx.has_const_str_arg = true;
                    if let Some(s) = self.state.const_strs.get(&av) {
                        scan_arg_shapes(s, &mut mnet_ctx);
                    }
                } else if !is_const {
                    mnet_ctx.has_nonconst_arg = true;
                }
                if let Some(tpl) = self.state.var_templates.get(&av)
                    && !tpl.holes.is_empty()
                {
                    mnet_ctx.has_template_arg = true;
                    scan_arg_shapes(&tpl.text, &mut mnet_ctx);
                }
            }

            if let Some(proposal) = propose_contract(&mnet_ctx) {
                match proposal {
                    MnetProposal::Source { source_bits } => {
                        let s_op = self.emit_op(OP_SOURCE, 0, dst, 0, 0, source_bits, sp);
                        spec_insts.push(s_op);
                    }
                    MnetProposal::Sink {
                        rule_id,
                        hazard_mask,
                        embedded_lang,
                    } => {
                        let blocked_by_ts = (rule_id == 7
                            && recv_var.is_some_and(|rv| self.is_xml_hardened(rv)))
                            || (rule_id == 6
                                && recv_var.is_some_and(|rv| {
                                    (self.state.ts_must_safe.get(&rv).copied().unwrap_or(0)
                                        & TS_DESER_SAFE)
                                        != 0
                                }));
                        if !blocked_by_ts {
                            // For SQLi, parameterized queries (`exec(const_sql, bind_params...)`) are safe:
                            // only inspect arg 0 (the query string).
                            let candidate_args: &[u16] = if rule_id == 1 && !arg_vars.is_empty() {
                                &arg_vars[..1]
                            } else {
                                arg_vars
                            };
                            for &av in candidate_args {
                                let is_const = self.state.const_strs.contains_key(&av)
                                    || self.state.const_ints.contains_key(&av)
                                    || self.state.const_bools.contains_key(&av);
                                if !is_const {
                                    let s_op = self.emit_sink_with_meta(
                                        rule_id,
                                        hazard_mask,
                                        embedded_lang,
                                        av,
                                        sp,
                                    );
                                    spec_insts.push(s_op);
                                }
                            }
                        }
                    }
                    MnetProposal::Sanitizer { clear_mask } => {
                        let san_op = self.emit_op(OP_SANITIZE, 0, dst, dst, 0, clear_mask, sp);
                        spec_insts.push(san_op);
                    }
                }
            }
        }

        if !spec_insts.is_empty() {
            self.pending_speculative_merges
                .push((blk_id, local_idx, spec_insts));
        }

        // Theorem 2: Zero-catalog embedded-sink candidate recording (removed by `linker.rs`
        // if the call resolves internally; proven in Pass 3 by `detect_and_prove_embedded_shape`).
        if allow_zero_catalog {
            for &av in arg_vars {
                if let Some(tpl) = self.state.var_templates.get(&av)
                    && !tpl.holes.is_empty()
                {
                    let skel = strip_hole_sentinels(&tpl.text);
                    self.pending_zero_sinks.push((
                        blk_id,
                        local_idx,
                        ZeroCatalogSink {
                            call_inst_idx: 0,
                            arg_var: av,
                            template: tpl.text.clone(),
                            const_skeleton: skel,
                            holes: tpl.holes.clone(),
                            trailing_only_nl: self.state.var_trailing_nl.contains(&av),
                            span: sp,
                        },
                    ));
                }
            }
        }

        dst
    }

    /// Lowers a matched declarative sink call; returns `true` if this call constructs a
    /// shell command builder (`Command::new("sh")`, `new ProcessBuilder("sh")`, etc.).
    #[allow(clippy::too_many_arguments)]
    fn lower_sink_call(
        &mut self,
        rule: &SinkRule,
        full_low: &str,
        leaf_low: &str,
        recv_var: Option<u16>,
        args: &[HirArg],
        arg_vars: &[u16],
        sp: (u32, u32),
    ) -> bool {
        if rule.rule_id == 1 {
            // Parameterized query with constant SQL string (`cursor.execute("SELECT %s", [x])`)
            if let Some(param_idx) = rule.param_sql_arg
                && arg_vars.len() > param_idx
                && let Some(&sql_v) = arg_vars.first()
                && self.state.const_strs.contains_key(&sql_v)
            {
                return false;
            }
            // Prepared-statement bind-parameter array (`$stmt->execute([$sku])` in PHP PDO)
            if args
                .first()
                .is_some_and(|a| matches!(a.value, HirExpr::List { .. } | HirExpr::Map { .. }))
            {
                return false;
            }
        }
        if rule.rule_id == 7 {
            if matches!(self.language, "php" | "php_only")
                && args.len() >= 2
                && php_xml_args_safe_nonet(&args[1..])
            {
                return false;
            }
            // Theorem 8: Suppress XXE when receiver OR any parser argument (e.g. Python
            // `xml.sax.make_parser()`) carries MUST-safe `TS_XML_HARDENED` without `TS_XML_UNSAFE`.
            if recv_var.is_some_and(|rv| self.is_xml_hardened(rv))
                || arg_vars.iter().any(|&av| self.is_xml_hardened(av))
            {
                return false;
            }
        }
        if rule.rule_id == 2 && rule.array_execve_safe {
            let is_shell_builder = self.execve_invokes_shell_binary(full_low, args, arg_vars);
            if self.is_execve_call_safe(full_low, args, arg_vars) {
                // Theorem 9: Java `Runtime.exec(cmdarray, envp)` — even when `cmdarray` is a
                // safe constant non-shell binary, attacker-controlled `envp` (arg 1) is a CMDi sink!
                if leaf_low == "exec"
                    && matches!(self.language, "java" | "kotlin")
                    && let Some(&envp_v) = arg_vars.get(1)
                {
                    self.emit_sink_with_meta(
                        rule.rule_id,
                        rule.hazard_mask,
                        rule.secondary_lang,
                        envp_v,
                        sp,
                    );
                }
                return false;
            }
            // Unsafe execve / shell invocation (e.g. `exec.Command("sh", "-c", cmd)`,
            // `subprocess.run("cmd " + x, shell=True)`, `Command::new(tainted)`):
            // check ALL arguments (not just arg 0 which may be `"sh"`!).
            for &av in arg_vars {
                self.emit_sink_with_meta(
                    rule.rule_id,
                    rule.hazard_mask,
                    rule.secondary_lang,
                    av,
                    sp,
                );
            }
            return is_shell_builder;
        }
        if rule.rule_id == 6 {
            if let Some(rv) = recv_var
                && (self.state.ts_must_safe.get(&rv).copied().unwrap_or(0) & TS_DESER_SAFE) != 0
            {
                return false;
            }
            if full_low.contains("yaml.load")
                && args.iter().skip(1).any(|a| {
                    expr_dotted_path(&a.value).is_some_and(|p| {
                        let low = p.to_ascii_lowercase();
                        low.ends_with("safeloader")
                            || low.ends_with("csafeloader")
                            || low.ends_with("baseloader")
                    })
                })
            {
                return false;
            }
            if leaf_low == "unserialize"
                && let Some(opt_arg) = args.get(1)
                && is_php_allowed_classes_false(&opt_arg.value)
            {
                return false;
            }
        }
        if rule.check_recv
            && let Some(rv) = recv_var
        {
            self.emit_sink_with_meta(rule.rule_id, rule.hazard_mask, rule.secondary_lang, rv, sp);
        }
        if let Some(idx) = rule.primary_arg {
            if let Some(&pv) = arg_vars.get(idx) {
                self.emit_sink_with_meta(
                    rule.rule_id,
                    rule.hazard_mask,
                    rule.secondary_lang,
                    pv,
                    sp,
                );
            }
        } else {
            for &av in arg_vars {
                self.emit_sink_with_meta(
                    rule.rule_id,
                    rule.hazard_mask,
                    rule.secondary_lang,
                    av,
                    sp,
                );
            }
        }
        false
    }

    fn execve_invokes_shell_binary(
        &self,
        full_low: &str,
        args: &[HirArg],
        arg_vars: &[u16],
    ) -> bool {
        let bin_idx = usize::from(full_low.contains("commandcontext"));
        let Some(a_bin) = args.get(bin_idx) else {
            return false;
        };
        let bin_str = match &a_bin.value {
            HirExpr::List { elements, .. } => {
                elements.first().and_then(|e| self.const_str_of_expr(e))
            }
            _ => arg_vars
                .get(bin_idx)
                .and_then(|v| self.state.const_strs.get(v).cloned()),
        };
        bin_str.as_deref().is_some_and(is_shell_binary)
    }

    fn is_execve_call_safe(&self, full_low: &str, args: &[HirArg], arg_vars: &[u16]) -> bool {
        for (i, a) in args.iter().enumerate() {
            if a.name
                .as_deref()
                .is_some_and(|n| n.eq_ignore_ascii_case("shell"))
                && self.state.const_bools.get(&arg_vars[i]) != Some(&false)
            {
                return false;
            }
            if i >= 1 && matches!(a.value, HirExpr::Map { .. }) && map_enables_shell(&a.value) {
                return false;
            }
            if i >= 2
                && (full_low.contains("execfile") || full_low.contains("spawn"))
                && !matches!(a.value, HirExpr::Map { .. } | HirExpr::Lit { .. })
            {
                return false;
            }
        }
        let bin_idx = usize::from(full_low.contains("commandcontext"));
        let Some(a0) = args.get(bin_idx) else {
            return false;
        };
        let (bin_str, second_str) = match &a0.value {
            HirExpr::List { elements, .. } => (
                elements.first().and_then(|e| self.const_str_of_expr(e)),
                elements.get(1).and_then(|e| self.const_str_of_expr(e)),
            ),
            _ => {
                // Python `subprocess.*` and PHP `proc_open` MUST pass a list/argv array (never a string!)
                if full_low.contains("subprocess") || full_low.ends_with("proc_open") {
                    return false;
                }
                (
                    arg_vars
                        .get(bin_idx)
                        .and_then(|v| self.state.const_strs.get(v).cloned()),
                    arg_vars
                        .get(bin_idx + 1)
                        .and_then(|v| self.state.const_strs.get(v).cloned()),
                )
            }
        };
        let Some(bin) = bin_str else {
            return false;
        };
        if is_shell_binary(&bin) {
            return false;
        }
        let bin_leaf = bin
            .rsplit(['/', '\\'])
            .next()
            .unwrap_or(&bin)
            .to_ascii_lowercase();
        !(bin_leaf == "env" && second_str.as_deref().is_some_and(|s| s.starts_with("-S")))
    }

    fn emit_sink_with_meta(
        &mut self,
        rule_id: u32,
        hazard_mask: u64,
        secondary_lang: Option<&'static str>,
        payload_var: u16,
        sp: (u32, u32),
    ) -> (u32, u32) {
        let (blk_id, local_idx) =
            self.emit_op(OP_SINK, 0, rule_id as u16, payload_var, 0, hazard_mask, sp);
        let (mut template, mut holes) = match self.state.var_templates.get(&payload_var).cloned() {
            Some(t) => (Some(t.text), t.holes),
            None => (None, Vec::new()),
        };
        // Primitive C: Host-Embedded Polyglot Document-Context Lifting!
        // Lift PHP-in-HTML sinks (`echo`/`print`) into their exact enclosing WHATWG HTML5 slot
        // (`<script>`, `<style>`, `<a href="...">`, `<div class=...>`, `<div>...</div>`, etc.)
        // so `maple-verify`'s Differential HTML/JS AST Prover formally proves or refutes XSS in context!
        if rule_id == 3
            && secondary_lang == Some("html")
            && let Some(hctx) = self.host_ctx.and_then(|m| m.context_at(sp.0))
        {
            match template {
                Some(ref tpl) if !holes.is_empty() => {
                    template = Some(hctx.wrap_template(tpl));
                }
                None => {
                    template = Some(hctx.wrap_template("__MAPLE_H0__"));
                    holes = vec![(0, payload_var)];
                }
                _ => {}
            }
        }
        self.pending_sinks.push((
            blk_id,
            local_idx,
            SinkMeta {
                rule_id,
                secondary_lang,
                template,
                holes,
                is_html_escaped: self.state.var_html_escaped.contains(&payload_var),
                trailing_only_nl: self.state.var_trailing_nl.contains(&payload_var),
            },
        ));
        // Law 12 exact relational path confinement: if `payload_var` was confined under a dynamic
        // base `bv`, check `bv` independently so an attacker-controlled base STILL fires Path Traversal
        // without blaming the confined relative child parameter!
        if rule_id == 4
            && let Some(&base_v) = self.state.var_confined_base.get(&payload_var)
        {
            self.emit_op(OP_SINK, 0, rule_id as u16, base_v, 0, hazard_mask, sp);
        }
        (blk_id, local_idx)
    }

    fn apply_typestate_rule(
        &mut self,
        action: TypestateAction,
        recv_var: Option<u16>,
        arg_vars: &[u16],
        args: &[HirArg],
        const_arg_strs: &[Option<String>],
        sp: (u32, u32),
    ) -> Option<u16> {
        match action {
            TypestateAction::SetRet(bits) => {
                // Theorem 8: If creating a parser/builder/transformer from a factory carrying
                // MUST-safe `TS_XML_HARDENED` (and not `TS_XML_UNSAFE`), inherit `TS_XML_HARDENED`
                // and do NOT re-set `TS_XML_UNSAFE` onto the returned builder!
                if (bits & TS_XML_UNSAFE) != 0
                    && recv_var.is_some_and(|rv| self.is_xml_hardened(rv))
                {
                    let dst = self.alloc_clean(CONST_TOP_VAL, sp);
                    *self.state.ts_must_safe.entry(dst).or_insert(0) |= TS_XML_HARDENED;
                    return Some(dst);
                }
                let dst = self.alloc_clean(CONST_TOP_VAL, sp);
                if (bits & TS_XML_HARDENED) != 0 {
                    *self.state.ts_must_safe.entry(dst).or_insert(0) |= bits;
                    return Some(dst);
                }
                self.emit_ts(TS_OP_SET, dst, 0, bits, sp);
                if (bits & TS_ALLOCATED) != 0 {
                    self.emit_ts(TS_OP_CLEAR, dst, 0, TS_FREED | TS_PTR_OFFSET, sp);
                    self.alloc_vars.push((dst, sp));
                    self.state.alloc_origins.insert(dst, vec![dst]);
                    if let Some(&sz_v) = arg_vars.first() {
                        self.state.buf_cap_vars.insert(dst, sz_v);
                    }
                }
                *self.state.ts_may_unsafe.entry(dst).or_insert(0) |= bits;
                Some(dst)
            }
            TypestateAction::SetRecv(bits) => {
                if let Some(rv) = recv_var {
                    self.emit_ts(TS_OP_SET, rv, 0, bits, sp);
                    if (bits & (TS_DESER_SAFE | TS_URL_VALIDATED)) != 0 {
                        *self.state.ts_must_safe.entry(rv).or_insert(0) |= bits;
                    } else {
                        *self.state.ts_may_unsafe.entry(rv).or_insert(0) |= bits;
                    }
                }
                None
            }
            TypestateAction::ClearRecv(bits) => {
                if let Some(rv) = recv_var {
                    self.emit_ts(TS_OP_CLEAR, rv, 0, bits, sp);
                    if let Some(e) = self.state.ts_may_unsafe.get_mut(&rv) {
                        *e &= !bits;
                    }
                }
                None
            }
            TypestateAction::CheckRecv { rule_id, mask } => {
                let target = if rule_id == 20 {
                    arg_vars.first().copied().or(recv_var)
                } else {
                    recv_var.or_else(|| arg_vars.first().copied())
                };
                if let Some(tv) = target {
                    self.emit_ts(TS_OP_CHECK, rule_id as u16, tv, mask, sp);
                }
                None
            }
            TypestateAction::FreeArg {
                arg_idx,
                double_free_rule,
                offset_free_rule,
            } => {
                if let Some(&ptr_v) = arg_vars.get(arg_idx) {
                    let root = self.state.resolve_alias(ptr_v);
                    self.emit_ts(TS_OP_CHECK, double_free_rule as u16, ptr_v, TS_FREED, sp);
                    self.emit_ts(
                        TS_OP_CHECK,
                        offset_free_rule as u16,
                        ptr_v,
                        TS_PTR_OFFSET,
                        sp,
                    );
                    let mut free_vars = vec![ptr_v, root];
                    if let Some(origs) = self.state.alloc_origins.get(&ptr_v) {
                        for &o in origs {
                            if !free_vars.contains(&o) {
                                free_vars.push(o);
                            }
                        }
                    }
                    for v in free_vars {
                        self.emit_ts(TS_OP_SET, v, 0, TS_FREED, sp);
                        self.emit_ts(TS_OP_CLEAR, v, 0, TS_ALLOCATED, sp);
                        let e = self.state.ts_may_unsafe.entry(v).or_insert(0);
                        *e = (*e | TS_FREED) & !TS_ALLOCATED;
                        self.escaped_allocs.insert(v);
                    }
                }
                Some(self.alloc_clean(CONST_TOP_VAL, sp))
            }
            TypestateAction::ToggleRecvOnBoolArg {
                arg_idx,
                on_true_clear,
                on_true_set,
                on_false_clear,
                on_false_set,
            } => {
                if let (Some(rv), Some(&av)) = (recv_var, arg_vars.get(arg_idx))
                    && let Some(&b) = self.state.const_bools.get(&av)
                {
                    let (clr, set) = if b {
                        (on_true_clear, on_true_set)
                    } else {
                        (on_false_clear, on_false_set)
                    };
                    if clr != 0 {
                        self.emit_ts(TS_OP_CLEAR, rv, 0, clr, sp);
                        if let Some(e) = self.state.ts_may_unsafe.get_mut(&rv) {
                            *e &= !clr;
                        }
                    }
                    if set != 0 {
                        self.emit_ts(TS_OP_SET, rv, 0, set, sp);
                        *self.state.ts_may_unsafe.entry(rv).or_insert(0) |= set;
                    }
                }
                None
            }
            TypestateAction::XmlFeatureToggle => {
                if let Some(rv) = recv_var {
                    // Support 1-arg `setExpandEntityReferences(false)` as well as 2-arg
                    // `setFeature(feat, bool)` / `setProperty(prop, val)` / `setAttribute(attr, val)`
                    // where arg 0 may be a string literal OR a constant identifier (e.g.
                    // `XMLConstants.ACCESS_EXTERNAL_DTD`, `xml.sax.handler.feature_external_ges`).
                    if args.len() == 1 {
                        if let Some(&b) =
                            arg_vars.first().and_then(|v| self.state.const_bools.get(v))
                        {
                            if !b {
                                self.emit_ts(TS_OP_CLEAR, rv, 0, TS_XML_UNSAFE, sp);
                                if let Some(e) = self.state.ts_may_unsafe.get_mut(&rv) {
                                    *e &= !TS_XML_UNSAFE;
                                }
                                *self.state.ts_must_safe.entry(rv).or_insert(0) |= TS_XML_HARDENED;
                            } else {
                                self.emit_ts(TS_OP_SET, rv, 0, TS_XML_UNSAFE, sp);
                                *self.state.ts_may_unsafe.entry(rv).or_insert(0) |= TS_XML_UNSAFE;
                                if let Some(e) = self.state.ts_must_safe.get_mut(&rv) {
                                    *e &= !TS_XML_HARDENED;
                                }
                            }
                        }
                        return None;
                    }
                    let feat_opt = const_arg_strs
                        .first()
                        .and_then(|s| s.as_deref())
                        .map(str::to_string)
                        .or_else(|| args.first().and_then(|a| expr_dotted_path(&a.value)));
                    if let Some(feat) = feat_opt {
                        let fl = feat.to_ascii_lowercase().replace('_', "-");
                        let val_bool = arg_vars
                            .get(1)
                            .and_then(|v| self.state.const_bools.get(v).copied());
                        let val_str = const_arg_strs.get(1).and_then(|s| s.as_deref());
                        let ext_ent = fl.contains("external-general-entities")
                            || fl.contains("external-parameter-entities")
                            || fl.contains("feature-external-ges")
                            || fl.contains("feature-external-pes")
                            || fl.contains("support-dtd")
                            || fl.contains("is-supporting-external-entities")
                            || fl.contains("load-external-dtd");
                        let hardens = (fl.contains("disallow-doctype-decl")
                            && val_bool == Some(true))
                            || (ext_ent && val_bool == Some(false))
                            || ((fl.contains("access-external-dtd")
                                || fl.contains("access-external-stylesheet")
                                || fl.contains("access-external-schema"))
                                && val_str == Some(""));
                        let re_enables = (fl.contains("disallow-doctype-decl")
                            && val_bool == Some(false))
                            || (ext_ent && val_bool == Some(true));
                        if hardens {
                            self.emit_ts(TS_OP_CLEAR, rv, 0, TS_XML_UNSAFE, sp);
                            if let Some(e) = self.state.ts_may_unsafe.get_mut(&rv) {
                                *e &= !TS_XML_UNSAFE;
                            }
                            *self.state.ts_must_safe.entry(rv).or_insert(0) |= TS_XML_HARDENED;
                        } else if re_enables {
                            self.emit_ts(TS_OP_SET, rv, 0, TS_XML_UNSAFE, sp);
                            *self.state.ts_may_unsafe.entry(rv).or_insert(0) |= TS_XML_UNSAFE;
                            if let Some(e) = self.state.ts_must_safe.get_mut(&rv) {
                                *e &= !TS_XML_HARDENED;
                            }
                        }
                    }
                }
                None
            }
            TypestateAction::DeserPermissionCheck => {
                if let Some(rv) = recv_var {
                    let arg0_path = args
                        .first()
                        .and_then(|a| expr_dotted_path(&a.value))
                        .unwrap_or_default()
                        .to_ascii_lowercase();
                    if arg0_path.contains("notypepermission.none") {
                        self.emit_ts(TS_OP_SET, rv, 0, TS_DESER_SAFE, sp);
                        *self.state.ts_must_safe.entry(rv).or_insert(0) |= TS_DESER_SAFE;
                    } else if arg0_path.contains("anytypepermission")
                        || args
                            .first()
                            .is_some_and(|a| expr_contains_wildcard_str(&a.value))
                    {
                        self.emit_ts(TS_OP_CLEAR, rv, 0, TS_DESER_SAFE, sp);
                        if let Some(e) = self.state.ts_must_safe.get_mut(&rv) {
                            *e &= !TS_DESER_SAFE;
                        }
                    }
                }
                None
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn try_lower_string_format(
        &mut self,
        full_low: &str,
        leaf_low: &str,
        recv_var: Option<u16>,
        recv_expr_lower: Option<&str>,
        arg_vars: &[u16],
        is_new: bool,
        sp: (u32, u32),
    ) -> Option<u16> {
        // C/C++ in-place buffer formatting: `sprintf(buf, fmt, ...)` & `snprintf(buf, n, fmt, ...)`
        if matches!(self.language, "c" | "cpp")
            && matches!(leaf_low, "sprintf" | "snprintf" | "vsprintf" | "vsnprintf")
        {
            let fmt_idx = if leaf_low.contains("snprintf") { 2 } else { 1 };
            if let (Some(&buf_v), Some(&fmt_v)) = (arg_vars.first(), arg_vars.get(fmt_idx)) {
                let val_args = arg_vars.get(fmt_idx + 1..).unwrap_or(&[]);
                if let Some(fmt_str) = self.state.const_strs.get(&fmt_v).cloned() {
                    let (tpl, used_vars) =
                        build_printf_template(&fmt_str, val_args, &self.state.const_strs);
                    if used_vars.is_empty() {
                        self.emit_kill(buf_v, pack_const_str(fnv1a_56(tpl.text.as_bytes())), sp);
                        self.state.invalidate_var(buf_v);
                        self.state.const_strs.insert(buf_v, tpl.text.clone());
                    } else {
                        self.emit_copy(buf_v, fmt_v, sp);
                        for av in used_vars {
                            self.emit_merge(MERGE_STR_CONCAT, buf_v, buf_v, av, sp);
                        }
                        self.state.invalidate_var(buf_v);
                    }
                    self.state.var_templates.insert(buf_v, tpl);
                } else {
                    self.emit_copy(buf_v, fmt_v, sp);
                    for &av in val_args {
                        self.emit_merge(MERGE_STR_CONCAT, buf_v, buf_v, av, sp);
                    }
                    self.state.invalidate_var(buf_v);
                }
                return Some(self.alloc_clean(CONST_TOP_VAL, sp));
            }
        }

        // Value-returning printf/brace formatters across all languages
        let is_static_printf = matches!(
            full_low,
            "fmt.sprintf"
                | "string.format"
                | "util.format"
                | "strings.format"
                | "str.format"
                | "format!"
                | "format"
                | "sprintf"
                | "vsprintf"
        ) || (recv_var.is_none()
            && matches!(leaf_low, "sprintf" | "vsprintf" | "format!" | "format"));
        let is_http_writer_recv = recv_expr_lower
            .is_some_and(|r| r.contains("writer") || r.contains("response") || r.contains("resp"));
        if is_static_printf
            && !is_http_writer_recv
            && let Some(&fmt_v) = arg_vars.first()
        {
            let val_args = &arg_vars[1..];
            let dst = self.alloc_var();
            if let Some(fmt_str) = self.state.const_strs.get(&fmt_v).cloned() {
                let (tpl, used_vars) =
                    build_printf_template(&fmt_str, val_args, &self.state.const_strs);
                if used_vars.is_empty() {
                    self.emit_kill(dst, pack_const_str(fnv1a_56(tpl.text.as_bytes())), sp);
                    self.state.const_strs.insert(dst, tpl.text.clone());
                } else {
                    self.emit_copy(dst, fmt_v, sp);
                    for av in used_vars {
                        self.emit_merge(MERGE_STR_CONCAT, dst, dst, av, sp);
                    }
                }
                self.state.var_templates.insert(dst, tpl);
            } else {
                self.emit_copy(dst, fmt_v, sp);
                for &av in val_args {
                    self.emit_merge(MERGE_STR_CONCAT, dst, dst, av, sp);
                }
            }
            return Some(dst);
        }

        // Python `"SELECT {}".format(x)` receiver-based format (never intercept Java writer.format!)
        if leaf_low == "format"
            && !is_http_writer_recv
            && let Some(rv) = recv_var
            && (self.language == "python" || self.state.const_strs.contains_key(&rv))
        {
            let dst = self.alloc_var();
            if let Some(fmt_str) = self.state.const_strs.get(&rv).cloned() {
                let (tpl, used_vars) =
                    build_printf_template(&fmt_str, arg_vars, &self.state.const_strs);
                if used_vars.is_empty() {
                    self.emit_kill(dst, pack_const_str(fnv1a_56(tpl.text.as_bytes())), sp);
                    self.state.const_strs.insert(dst, tpl.text.clone());
                } else {
                    self.emit_copy(dst, rv, sp);
                    for av in used_vars {
                        self.emit_merge(MERGE_STR_CONCAT, dst, dst, av, sp);
                    }
                }
                self.state.var_templates.insert(dst, tpl);
            } else {
                self.emit_copy(dst, rv, sp);
                for &av in arg_vars {
                    self.emit_merge(MERGE_STR_CONCAT, dst, dst, av, sp);
                }
            }
            return Some(dst);
        }

        // Path joining & Path constructors (`os.path.join`, `filepath.Join`, `Path::new(a)`,
        // `PathBuf::from(a)`, `pathlib.Path(a, b)`, `Paths.get(a, b)`, `new File(a, b)`).
        let is_py_path_ctor = self.language == "python"
            && matches!(
                leaf_low,
                "path"
                    | "purepath"
                    | "posixpath"
                    | "windowspath"
                    | "pureposixpath"
                    | "purewindowspath"
            );
        let is_path_obj_ctor = is_py_path_ctor
            || matches!(
                full_low,
                "paths.get" | "path.of" | "path::new" | "pathbuf::from"
            );
        let is_static_path_join = is_path_obj_ctor
            || matches!(
                full_low,
                "os.path.join" | "path.join" | "filepath.join" | "path.combine" | "file.join"
            )
            || (is_new && leaf_low == "file" && !arg_vars.is_empty());
        if is_static_path_join && !arg_vars.is_empty() {
            let dst = self.alloc_var();
            self.emit_copy(dst, arg_vars[0], sp);
            let mut all_const = self.state.const_strs.get(&arg_vars[0]).cloned();
            let mut tpl = self
                .state
                .var_templates
                .get(&arg_vars[0])
                .cloned()
                .unwrap_or_else(|| TemplateVal::from_var(arg_vars[0]));
            for &av in &arg_vars[1..] {
                self.emit_merge(MERGE_STR_CONCAT, dst, dst, av, sp);
                if let (Some(acc), Some(seg_s)) =
                    (all_const.as_ref(), self.state.const_strs.get(&av))
                {
                    all_const = Some(join_const_paths(acc, seg_s));
                } else {
                    all_const = None;
                }
                let seg = self
                    .state
                    .var_templates
                    .get(&av)
                    .cloned()
                    .unwrap_or_else(|| TemplateVal::from_var(av));
                tpl = if tpl.text.ends_with('/') || tpl.text.ends_with('\\') {
                    tpl.concat(&seg)
                } else {
                    tpl.concat(&TemplateVal::from_literal("/".to_string()))
                        .concat(&seg)
                };
            }
            if let Some(cs) = all_const {
                self.emit_kill(dst, pack_const_str(fnv1a_56(cs.as_bytes())), sp);
                self.state.const_strs.insert(dst, cs);
            }
            self.state.var_templates.insert(dst, tpl);
            if is_new && leaf_low == "file" {
                self.state.var_types.insert(dst, "File".to_string());
            } else if is_path_obj_ctor {
                self.state.var_types.insert(dst, "Path".to_string());
            }
            return Some(dst);
        }
        if matches!(leaf_low, "join" | "joinpath")
            && let Some(rv) = recv_var
            && arg_vars.len() == 1
            && !self.state.const_strs.contains_key(&rv)
        {
            let av = arg_vars[0];
            let dst = self.alloc_var();
            self.emit_merge(MERGE_STR_CONCAT, dst, rv, av, sp);
            let base_tpl = self
                .state
                .var_templates
                .get(&rv)
                .cloned()
                .unwrap_or_else(|| TemplateVal::from_var(rv));
            let seg = self
                .state
                .var_templates
                .get(&av)
                .cloned()
                .unwrap_or_else(|| TemplateVal::from_var(av));
            self.state.var_templates.insert(
                dst,
                base_tpl
                    .concat(&TemplateVal::from_literal("/".to_string()))
                    .concat(&seg),
            );
            return Some(dst);
        }
        None
    }

    fn check_c_memory_and_format_calls(
        &mut self,
        leaf_low: &str,
        args: &[HirArg],
        arg_vars: &[u16],
        const_arg_strs: &[Option<String>],
        sp: (u32, u32),
    ) {
        let fmt_idx = match leaf_low {
            "printf" | "vprintf" | "wprintf" | "vwprintf" => Some(0),
            "fprintf" | "vfprintf" | "fwprintf" | "vfwprintf" | "sprintf" | "vsprintf"
            | "swprintf" | "vswprintf" | "syslog" => Some(1),
            "snprintf" | "vsnprintf" | "snwprintf" | "vsnwprintf" => Some(2),
            _ => None,
        };
        if let Some(idx) = fmt_idx
            && let Some(&fv) = arg_vars.get(idx)
            && const_arg_strs.get(idx).and_then(|s| s.as_ref()).is_none()
        {
            self.emit_sink_with_meta(25, ALL_INJECTION_HAZ, None, fv, sp);
        }
        // Primitive D: ISO C/POSIX in-place buffer copy/concat taint propagation via base pointer projection
        if matches!(
            leaf_low,
            "strcpy"
                | "strncpy"
                | "strcat"
                | "strncat"
                | "wcscpy"
                | "wcsncpy"
                | "wcscat"
                | "wcsncat"
                | "memcpy"
                | "memmove"
                | "wmemcpy"
                | "wmemmove"
        ) && args.len() >= 2
            && let Some(&sv) = arg_vars.get(1)
        {
            let dst_v = self
                .resolve_base_ptr_var(&args[0].value)
                .or_else(|| arg_vars.first().copied());
            if let Some(dv) = dst_v {
                let is_concat = matches!(leaf_low, "strcat" | "strncat" | "wcscat" | "wcsncat");
                let merge_aux = if is_concat { MERGE_STR_CONCAT } else { 0 };
                if is_concat {
                    self.emit_merge(merge_aux, dv, dv, sv, sp);
                } else {
                    self.emit_copy(dv, sv, sp);
                }
                let root = self.state.resolve_alias(dv);
                if root != dv {
                    self.emit_merge(merge_aux, root, root, sv, sp);
                }
            }
        }
        let (dst_idx, len_idx) = match leaf_low {
            "memcpy" | "memmove" | "strncpy" | "strncat" => (Some(0), Some(2)),
            "read" | "recv" => (Some(1), Some(2)),
            "snprintf" => (Some(0), Some(1)),
            _ => (None, None),
        };
        if let (Some(di), Some(li)) = (dst_idx, len_idx)
            && let (Some(&dv), Some(&lv)) = (arg_vars.get(di), arg_vars.get(li))
            && let Some(&cap_v) = self.state.buf_cap_vars.get(&dv)
        {
            self.emit_op(
                OP_INT_CHECK,
                INT_CHECK_SIZE_LE,
                26,
                lv,
                cap_v,
                HAZ_MEM_OOB,
                sp,
            );
        }
        if matches!(leaf_low, "strcpy" | "strcat")
            && let (Some(&dv), Some(&sv)) = (arg_vars.first(), arg_vars.get(1))
            && self.state.buf_cap_vars.contains_key(&dv)
        {
            self.emit_sink_with_meta(26, ALL_INJECTION_HAZ, None, sv, sp);
        }
    }

    /// Sound single-byte ASCII `.replace(lit, repl)` & regex strip (enforces Law 7 and Law 11).
    fn try_lower_strip_or_replace(
        &mut self,
        full_low: &str,
        leaf_low: &str,
        recv_var: Option<u16>,
        arg_vars: &[u16],
        sp: (u32, u32),
    ) -> Option<u16> {
        let is_regex_strip = matches!(
            full_low,
            "re.sub" | "preg_replace" | "regexp.replaceallstring"
        ) || matches!(leaf_low, "replaceall" | "gsub");
        let is_method_replace = leaf_low == "replace" && recv_var.is_some() && arg_vars.len() >= 2;
        let is_func_replace = matches!(
            full_low,
            "str_replace" | "strings.replaceall" | "strings.replace"
        ) && arg_vars.len() >= 3;
        if !is_regex_strip && !is_method_replace && !is_func_replace {
            return None;
        }

        let (src_v, pat_v, repl_v) = if is_method_replace || (recv_var.is_some() && is_regex_strip)
        {
            (recv_var?, *arg_vars.first()?, *arg_vars.get(1)?)
        } else if full_low == "strings.replaceall" || full_low == "strings.replace" {
            (*arg_vars.first()?, *arg_vars.get(1)?, *arg_vars.get(2)?)
        } else {
            (*arg_vars.get(2)?, *arg_vars.first()?, *arg_vars.get(1)?)
        };

        let pre_origin = self
            .state
            .var_pre_strip_var
            .get(&src_v)
            .copied()
            .unwrap_or(src_v);
        let prior_stripped = self
            .state
            .var_stripped_chars
            .get(&src_v)
            .copied()
            .unwrap_or(MapleCharSet128::EMPTY);
        let repl_bytes_cs = self
            .state
            .const_strs
            .get(&repl_v)
            .map(|s| MapleCharSet128::from_bytes(s.as_bytes()));

        // Law 11: Dynamic replacement or re-introduction of previously stripped bytes
        // MUST re-base from `pre_origin` (never copy prior sanitized hazard clears!).
        if repl_bytes_cs.is_none_or(|rcs| !prior_stripped.intersect(rcs).is_empty()) {
            let dst = self.alloc_var();
            self.emit_copy(dst, pre_origin, sp);
            if let Some(rcs) = repl_bytes_cs {
                let still_stripped = prior_stripped.difference(rcs);
                if !still_stripped.is_empty() {
                    let surviving = MapleCharSet128::ALL.difference(still_stripped);
                    self.emit_cs_inter(dst, dst, surviving, sp);
                    let cleared = hazards_cleared_by_charset(surviving);
                    if cleared != 0 {
                        self.emit_san(dst, dst, cleared, sp);
                    }
                    self.state.var_stripped_chars.insert(dst, still_stripped);
                }
            }
            self.state.var_pre_strip_var.insert(dst, pre_origin);
            return Some(dst);
        }

        let repl_cs = repl_bytes_cs.unwrap_or(MapleCharSet128::EMPTY);
        let new_remaining = if let Some(re_pat) = self.state.const_regexes.get(&pat_v) {
            charset_for_regex_strip_for_lang(re_pat, self.language, leaf_low == "replace")
                .map(|rem| rem.union(repl_cs))
        } else if is_regex_strip && let Some(s) = self.state.const_strs.get(&pat_v) {
            charset_for_regex_strip_for_lang(s, self.language, false).map(|rem| rem.union(repl_cs))
        } else if let Some(needle) = self.state.const_strs.get(&pat_v) {
            let replaces_all =
                !(matches!(self.language, "javascript" | "typescript") && leaf_low == "replace");
            if replaces_all {
                charset_for_removed_substring(needle).map(|rem| rem.union(repl_cs))
            } else {
                None
            }
        } else {
            None
        };

        let dst = self.alloc_var();
        self.emit_copy(dst, src_v, sp);
        self.state.var_pre_strip_var.insert(dst, pre_origin);
        if let Some(rem) = new_remaining {
            let total_stripped = prior_stripped.union(MapleCharSet128::ALL.difference(rem));
            let total_surviving = MapleCharSet128::ALL.difference(total_stripped);
            self.emit_cs_inter(dst, dst, total_surviving, sp);
            let cleared = hazards_cleared_by_charset(total_surviving);
            if cleared != 0 {
                self.emit_san(dst, dst, cleared, sp);
            }
            self.state.var_stripped_chars.insert(dst, total_stripped);
        } else {
            self.state.var_stripped_chars.insert(dst, prior_stripped);
        }
        Some(dst)
    }

    fn is_xml_hardened(&self, var: u16) -> bool {
        (self.state.ts_must_safe.get(&var).copied().unwrap_or(0) & TS_XML_HARDENED) != 0
            && (self.state.ts_may_unsafe.get(&var).copied().unwrap_or(0) & TS_XML_UNSAFE) == 0
    }

    fn is_path_typed_var(&self, var: u16) -> bool {
        self.state.var_types.get(&var).is_some_and(|t| {
            let tl = t.to_ascii_lowercase();
            matches!(
                tl.as_str(),
                "path"
                    | "pathbuf"
                    | "posixpath"
                    | "windowspath"
                    | "purepath"
                    | "pureposixpath"
                    | "purewindowspath"
            ) || tl.ends_with(".path")
                || tl.ends_with("::path")
                || tl.ends_with("::pathbuf")
        })
    }

    fn combine_path_templates(&self, lv: u16, rv: u16) -> TemplateVal {
        let lt = self
            .state
            .var_templates
            .get(&lv)
            .cloned()
            .unwrap_or_else(|| TemplateVal::from_var(lv));
        let rt = self
            .state
            .var_templates
            .get(&rv)
            .cloned()
            .unwrap_or_else(|| TemplateVal::from_var(rv));
        if lt.text.ends_with('/') || lt.text.ends_with('\\') {
            lt.concat(&rt)
        } else {
            lt.concat(&TemplateVal::from_literal("/".to_string()))
                .concat(&rt)
        }
    }

    /// Theorem 6: Small-string constant micro-evaluator (`<= 256` bytes, UTF-8 safe).
    /// Evaluates pure string operations and RFC 4648 base64 encode/decode ONLY when all
    /// inputs are known constants, emitting `OP_KILL` with the packed constant so dead
    /// branches fold cleanly without touching any tainted/dynamic flows.
    #[allow(clippy::too_many_arguments)]
    fn try_eval_const_string_call(
        &mut self,
        full_low: &str,
        leaf_low: &str,
        ctor_leaf: &str,
        recv_var: Option<u16>,
        arg_vars: &[u16],
        is_new: bool,
        sp: (u32, u32),
    ) -> Option<u16> {
        const MAX_EVAL_BYTES: usize = 256;

        let emit_str = |this: &mut Self, s: String| -> Option<u16> {
            if s.len() > MAX_EVAL_BYTES {
                return None;
            }
            let dst = this.alloc_clean(pack_const_str(fnv1a_56(s.as_bytes())), sp);
            this.state.const_strs.insert(dst, s.clone());
            this.state
                .var_templates
                .insert(dst, TemplateVal::from_literal(s));
            Some(dst)
        };
        let emit_int = |this: &mut Self, n: i64| -> Option<u16> {
            let dst = this.alloc_clean(pack_const_int(n), sp);
            this.state.const_ints.insert(dst, n);
            Some(dst)
        };
        let emit_bool = |this: &mut Self, b: bool| -> Option<u16> {
            let dst = this.alloc_clean(pack_const_int(i64::from(b)), sp);
            this.state.const_bools.insert(dst, b);
            Some(dst)
        };

        // `new String(const_bytes[, charset])`
        if is_new
            && ctor_leaf == "string"
            && let Some(&a0) = arg_vars.first()
            && let Some(s) = self.state.const_strs.get(&a0).cloned()
            && s.len() <= MAX_EVAL_BYTES
        {
            return emit_str(self, s);
        }

        // RFC 4648 Base64 encode/decode on constant strings
        let is_b64_enc = matches!(leaf_low, "b64encode" | "base64_encode" | "btoa")
            || (full_low.contains("base64")
                && matches!(leaf_low, "encodetostring" | "encode" | "encodebase64"));
        if is_b64_enc
            && let Some(&a0) = arg_vars.first()
            && let Some(s) = self.state.const_strs.get(&a0).cloned()
            && s.len() <= MAX_EVAL_BYTES
        {
            return emit_str(self, base64_encode_str(s.as_bytes()));
        }
        let is_b64_dec = matches!(leaf_low, "b64decode" | "base64_decode" | "atob")
            || (full_low.contains("base64")
                && matches!(leaf_low, "decode" | "decodebase64" | "frombase64string"));
        if is_b64_dec
            && let Some(&a0) = arg_vars.first()
            && let Some(s) = self.state.const_strs.get(&a0).cloned()
            && s.len() <= MAX_EVAL_BYTES
            && let Some(dec) = base64_decode_str(&s)
        {
            return emit_str(self, dec);
        }

        // Free-function `len(s)` / `str(x)` / `String.valueOf(x)` on constant inputs
        if recv_var.is_none() || full_low == "string.valueof" {
            if matches!(leaf_low, "len" | "strlen")
                && arg_vars.len() == 1
                && let Some(s) = self.state.const_strs.get(&arg_vars[0])
                && s.len() <= MAX_EVAL_BYTES
            {
                return emit_int(self, s.chars().count() as i64);
            }
            if matches!(leaf_low, "str" | "string" | "valueof") && arg_vars.len() == 1 {
                if let Some(s) = self.state.const_strs.get(&arg_vars[0]).cloned()
                    && s.len() <= MAX_EVAL_BYTES
                {
                    return emit_str(self, s);
                }
                if let Some(&n) = self.state.const_ints.get(&arg_vars[0]) {
                    return emit_str(self, n.to_string());
                }
            }
        }

        // Receiver-based string methods when receiver is a known constant string (`<= 256` bytes)
        let rv = recv_var?;
        let s = self.state.const_strs.get(&rv)?.clone();
        if s.len() > MAX_EVAL_BYTES {
            return None;
        }
        match leaf_low {
            "charat" if arg_vars.len() == 1 => {
                let &idx = self.state.const_ints.get(&arg_vars[0])?;
                let ch = eval_str_char_at(&s, idx, false)?;
                emit_str(self, ch.to_string())
            }
            "substring" if arg_vars.len() == 1 || arg_vars.len() == 2 => {
                let &start = self.state.const_ints.get(&arg_vars[0])?;
                let end = match arg_vars.get(1) {
                    Some(v) => Some(*self.state.const_ints.get(v)?),
                    None => None,
                };
                let is_js = matches!(self.language, "javascript" | "typescript");
                let sub = eval_str_slice(&s, start, end, false, is_js)?;
                emit_str(self, sub)
            }
            "slice" if arg_vars.len() == 1 || arg_vars.len() == 2 => {
                let &start = self.state.const_ints.get(&arg_vars[0])?;
                let end = match arg_vars.get(1) {
                    Some(v) => Some(*self.state.const_ints.get(v)?),
                    None => None,
                };
                let sub = eval_str_slice(&s, start, end, true, false)?;
                emit_str(self, sub)
            }
            "indexof" | "find" if arg_vars.len() == 1 || arg_vars.len() == 2 => {
                let needle = self.state.const_strs.get(&arg_vars[0])?;
                let from_chars = match arg_vars.get(1) {
                    Some(v) => (*self.state.const_ints.get(v)?).max(0) as usize,
                    None => 0,
                };
                let byte_start = s
                    .char_indices()
                    .nth(from_chars)
                    .map(|(i, _)| i)
                    .unwrap_or(s.len());
                let pos = match s[byte_start..].find(needle.as_str()) {
                    Some(rel) => {
                        (from_chars + s[byte_start..byte_start + rel].chars().count()) as i64
                    }
                    None => -1,
                };
                emit_int(self, pos)
            }
            "len" | "length" | "size" if arg_vars.is_empty() => {
                emit_int(self, s.chars().count() as i64)
            }
            "tolowercase" | "lower" | "to_lowercase" if arg_vars.is_empty() => {
                emit_str(self, s.to_lowercase())
            }
            "touppercase" | "upper" | "to_uppercase" if arg_vars.is_empty() => {
                emit_str(self, s.to_uppercase())
            }
            "trim" | "strip" if arg_vars.is_empty() => emit_str(self, s.trim().to_string()),
            "startswith" | "starts_with" if arg_vars.len() == 1 => {
                let pat = self.state.const_strs.get(&arg_vars[0])?;
                emit_bool(self, s.starts_with(pat.as_str()))
            }
            "endswith" | "ends_with" if arg_vars.len() == 1 => {
                let pat = self.state.const_strs.get(&arg_vars[0])?;
                emit_bool(self, s.ends_with(pat.as_str()))
            }
            "contains" | "includes" if arg_vars.len() == 1 => {
                let pat = self.state.const_strs.get(&arg_vars[0])?;
                emit_bool(self, s.contains(pat.as_str()))
            }
            "equals" if arg_vars.len() == 1 => {
                let other = self.state.const_strs.get(&arg_vars[0])?;
                emit_bool(self, s == *other)
            }
            "equalsignorecase" if arg_vars.len() == 1 => {
                let other = self.state.const_strs.get(&arg_vars[0])?;
                emit_bool(self, s.eq_ignore_ascii_case(other))
            }
            "replace" if arg_vars.len() == 2 => {
                let pat = self.state.const_strs.get(&arg_vars[0])?;
                let repl = self.state.const_strs.get(&arg_vars[1])?;
                if pat.is_empty() {
                    return None;
                }
                let out = if matches!(self.language, "javascript" | "typescript") {
                    s.replacen(pat.as_str(), repl.as_str(), 1)
                } else {
                    s.replace(pat.as_str(), repl.as_str())
                };
                emit_str(self, out)
            }
            "getbytes" | "encode" | "decode" | "tostring" | "to_string"
                if arg_vars.len() <= 1 && !full_low.contains("base64") =>
            {
                emit_str(self, s)
            }
            _ => None,
        }
    }

    fn combine_templates(&self, lv: u16, rv: u16) -> Option<TemplateVal> {
        let lt = self
            .state
            .var_templates
            .get(&lv)
            .cloned()
            .unwrap_or_else(|| TemplateVal::from_var(lv));
        let rt = self
            .state
            .var_templates
            .get(&rv)
            .cloned()
            .unwrap_or_else(|| TemplateVal::from_var(rv));
        Some(lt.concat(&rt))
    }

    fn emit_uaf_check(&mut self, ptr_v: u16, sp: (u32, u32)) {
        self.emit_ts(TS_OP_CHECK, 23, ptr_v, TS_FREED, sp);
    }

    fn emit_div_zero_check(&mut self, divisor_v: u16, sp: (u32, u32)) {
        self.emit_op(OP_INT_CHECK, INT_CHECK_NONZERO, 28, divisor_v, 0, 0, sp);
    }

    // -------------------------------------------------------------------------
    // Branch Guard Compiler (`extract_guards` + `apply_guards`)
    // -------------------------------------------------------------------------

    fn extract_guards(&self, cond: &HirExpr, negated: bool) -> Vec<GuardAction> {
        match cond {
            HirExpr::Unary {
                op: UnaryOp::Not,
                operand,
                ..
            } => self.extract_guards(operand, !negated),
            HirExpr::Binary {
                op: BinOp::And,
                left,
                right,
                ..
            } if !negated => {
                let mut out = self.extract_guards(left, false);
                out.extend(self.extract_guards(right, false));
                out
            }
            HirExpr::Binary {
                op: BinOp::Or,
                left,
                right,
                ..
            } if negated => {
                let mut out = self.extract_guards(left, true);
                out.extend(self.extract_guards(right, true));
                out
            }
            HirExpr::Binary { op: BinOp::Or, .. } if !negated => {
                if let Some((var, lits)) = self.extract_eq_allowlist_chain(cond, false)
                    && let Some(cs) = charset_for_literal_allowlist(&lits)
                {
                    return vec![GuardAction::Charset {
                        var,
                        charset: cs,
                        clear_hazards: hazards_cleared_by_charset(cs),
                        trailing_only_nl: false,
                    }];
                }
                Vec::new()
            }
            HirExpr::Binary { op: BinOp::And, .. } if negated => {
                // De Morgan's Law: `!(x != "a" && x != "b")` ≡ `x == "a" || x == "b"`,
                // `!(!x.equals("a") && !x.equals("b"))` ≡ `x.equals("a") || x.equals("b")`.
                if let Some((var, lits)) = self.extract_eq_allowlist_chain(cond, true)
                    && let Some(cs) = charset_for_literal_allowlist(&lits)
                {
                    return vec![GuardAction::Charset {
                        var,
                        charset: cs,
                        clear_hazards: hazards_cleared_by_charset(cs),
                        trailing_only_nl: false,
                    }];
                }
                Vec::new()
            }
            HirExpr::Binary {
                op: op @ (BinOp::Eq | BinOp::Ne | BinOp::Is | BinOp::IsNot),
                left,
                right,
                ..
            } => self.extract_eq_or_null_guard(*op, left, right, negated),
            HirExpr::Binary {
                op: op @ (BinOp::In | BinOp::NotIn),
                left,
                right,
                ..
            } => {
                let is_member = (*op == BinOp::In) ^ negated;
                if is_member {
                    if let Some(target_v) = self.resolve_expr_var(left)
                        && let Some(lits) = self.resolve_allowlist(right)
                        && let Some(cs) = charset_for_literal_allowlist(&lits)
                    {
                        return vec![GuardAction::Charset {
                            var: target_v,
                            charset: cs,
                            clear_hazards: hazards_cleared_by_charset(cs),
                            trailing_only_nl: false,
                        }];
                    }
                } else if let Some(s) = self.const_str_of_expr(left)
                    && s.len() == 1
                    && s.as_bytes()[0] < 128
                    && let Some(target_v) = self.resolve_expr_var(right)
                {
                    // Theorem 6: Negated single-byte ASCII membership (`if "'" in bar: return`,
                    // `"'" not in bar`) soundly excludes that byte from `bar`'s CharSet128 (Law 7).
                    let cs = MapleCharSet128::ALL
                        .difference(MapleCharSet128::from_bytes(&[s.as_bytes()[0]]));
                    return vec![GuardAction::Charset {
                        var: target_v,
                        charset: cs,
                        clear_hazards: hazards_cleared_by_charset(cs),
                        trailing_only_nl: false,
                    }];
                }
                Vec::new()
            }
            HirExpr::Binary {
                op: op @ (BinOp::RegexMatch | BinOp::RegexNotMatch),
                left,
                right,
                ..
            } => {
                if ((*op == BinOp::RegexMatch) ^ negated)
                    && let Some(target_v) = self.resolve_expr_var(left)
                    && let Some(pat) = self.resolve_regex_pattern(right)
                {
                    return self.regex_guard_action(target_v, &pat, true, true);
                }
                Vec::new()
            }
            HirExpr::Binary {
                op: op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge),
                left,
                right,
                ..
            } => {
                // Theorem 6: `bar.indexOf('\'') < 0`, `bar.indexOf('\'') <= -1`,
                // `!(bar.indexOf('\'') >= 0)`, `!(bar.indexOf('\'') > -1)` -> single-byte exclude!
                if let Some((target_v, byte)) =
                    self.extract_indexof_cmp_exclude(*op, left, right, negated)
                {
                    let cs = MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(&[byte]));
                    return vec![GuardAction::Charset {
                        var: target_v,
                        charset: cs,
                        clear_hazards: hazards_cleared_by_charset(cs),
                        trailing_only_nl: false,
                    }];
                }
                if !negated {
                    return [self.resolve_expr_var(left), self.resolve_expr_var(right)]
                        .into_iter()
                        .flatten()
                        .map(|var| GuardAction::Sanitize {
                            var,
                            clear_hazards: HAZ_MEM_OOB,
                        })
                        .collect();
                }
                Vec::new()
            }
            HirExpr::Call { callee, args, .. } if !negated => self.extract_call_guard(callee, args),
            HirExpr::Call { callee, args, .. } if negated => {
                self.extract_negated_call_guard(callee, args)
            }
            HirExpr::Ident { name, .. } if !negated => self
                .var_table
                .get(name)
                .map(|&var| {
                    vec![GuardAction::ClearTypestate {
                        var,
                        mask: TS_MAYBE_NULL,
                    }]
                })
                .unwrap_or_default(),
            _ => Vec::new(),
        }
    }

    fn extract_eq_or_null_guard(
        &self,
        op: BinOp,
        left: &HirExpr,
        right: &HirExpr,
        negated: bool,
    ) -> Vec<GuardAction> {
        let is_eq = matches!(op, BinOp::Eq | BinOp::Is) ^ negated;
        if !is_eq {
            let null_target = if matches!(
                right,
                HirExpr::Lit {
                    value: HirLiteral::Null,
                    ..
                }
            ) {
                self.resolve_expr_var(left)
            } else if matches!(
                left,
                HirExpr::Lit {
                    value: HirLiteral::Null,
                    ..
                }
            ) {
                self.resolve_expr_var(right)
            } else {
                None
            };
            return null_target
                .map(|var| {
                    vec![GuardAction::ClearTypestate {
                        var,
                        mask: TS_MAYBE_NULL,
                    }]
                })
                .unwrap_or_default();
        }
        if let Some((var, lit)) = self.extract_single_eq_str(left, right) {
            if let Some(url_guard) = self.extract_url_host_guard(left, &lit) {
                return vec![url_guard];
            }
            if let Some(cs) = charset_for_literal_allowlist(&[lit]) {
                return vec![GuardAction::Charset {
                    var,
                    charset: cs,
                    clear_hazards: hazards_cleared_by_charset(cs),
                    trailing_only_nl: false,
                }];
            }
        }
        // Theorem 6: `bar.indexOf('\'') == -1` / `!(bar.indexOf('\'') != -1)` /
        // `strpos($bar, "'") === false` -> exclude that single ASCII byte!
        if let Some((target_v, byte)) = self.extract_indexof_eq_not_found(left, right) {
            let cs = MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(&[byte]));
            return vec![GuardAction::Charset {
                var: target_v,
                charset: cs,
                clear_hazards: hazards_cleared_by_charset(cs),
                trailing_only_nl: false,
            }];
        }
        if let HirExpr::Call { callee, args, .. } = left {
            let (full, leaf, _) = decompose_callee(callee);
            // POSIX C `<regex.h>`: `regexec(&re, str, ...) == 0` proves `str` matches `re`!
            if leaf.eq_ignore_ascii_case("regexec")
                && args.len() >= 2
                && self.const_int_of_expr(right) == Some(0)
                && let Some(pat) = self.resolve_regex_pattern(&args[0].value)
                && let Some(target_v) = self.resolve_expr_var(&args[1].value)
            {
                return self.regex_guard_action(target_v, &pat, true, true);
            }
            // PHP `preg_match($re, $str) == 1` / `=== 1` proves `$str` matches `$re`!
            if leaf.eq_ignore_ascii_case("preg_match")
                && args.len() >= 2
                && args.len() < 5
                && self.const_int_of_expr(right) == Some(1)
                && let Some(pat) = self.resolve_regex_pattern(&args[0].value)
                && let Some(target_v) = self.resolve_expr_var(&args[1].value)
            {
                return self.regex_guard_action(target_v, &pat, true, true);
            }
            if (leaf.eq_ignore_ascii_case("commonpath")
                || full.to_ascii_lowercase().ends_with("commonpath"))
                && let Some(base_lit) = self.const_str_of_expr(right)
                && is_safe_containment_base(&base_lit, false)
                && let Some(HirExpr::List { elements, .. }) = args.first().map(|a| &a.value)
            {
                let mut out = Vec::new();
                for el in elements {
                    if let Some(ev) = self.resolve_expr_var(el)
                        && let Some(&src_v) = self.state.var_canonical_path_src.get(&ev)
                    {
                        out.push(GuardAction::PathContain {
                            var: ev,
                            base_var: None,
                        });
                        out.push(GuardAction::PathContain {
                            var: src_v,
                            base_var: None,
                        });
                    }
                }
                return out;
            }
        }
        Vec::new()
    }

    fn extract_url_host_guard(&self, lhs: &HirExpr, allowed_val: &str) -> Option<GuardAction> {
        let (base_expr, prop) = match lhs {
            HirExpr::Field { base, field, .. } => (base.as_ref(), field.to_ascii_lowercase()),
            HirExpr::Call { callee, .. } => {
                let (_, leaf, recv) = decompose_callee(callee);
                (recv?, leaf.to_ascii_lowercase())
            }
            _ => return None,
        };
        if !matches!(prop.as_str(), "host" | "hostname" | "gethost" | "netloc")
            || allowed_val.is_empty()
            || allowed_val.contains('*')
            || allowed_val.contains('/')
        {
            return None;
        }
        let parsed_v = self.resolve_expr_var(base_expr)?;
        let target_v = self
            .state
            .var_url_parsed_from
            .get(&parsed_v)
            .copied()
            .unwrap_or(parsed_v);
        Some(GuardAction::Sanitize {
            var: target_v,
            clear_hazards: HAZ_SSRF | HAZ_REDIRECT,
        })
    }

    fn extract_call_guard(&self, callee: &HirExpr, args: &[HirArg]) -> Vec<GuardAction> {
        let (full, leaf, recv) = decompose_callee(callee);
        let full_low = full.to_ascii_lowercase();
        let leaf_low = leaf.to_ascii_lowercase();

        // 1. Regex validation predicates
        if leaf_low == "regex_match"
            && args.len() >= 2
            && let (Some(target_v), Some(pat)) = (
                self.resolve_expr_var(&args[0].value),
                self.resolve_regex_pattern(&args[1].value),
            )
        {
            return self.regex_guard_action(target_v, &pat, false, false);
        }
        if matches!(
            full_low.as_str(),
            "re.fullmatch" | "re.match" | "re.search" | "pattern.matches" | "regexp.matchstring"
        ) || matches!(
            leaf_low.as_str(),
            "fullmatch" | "matches" | "preg_match" | "test" | "is_match" | "matchstring"
        ) {
            if leaf_low == "preg_match" && args.len() >= 5 {
                return Vec::new();
            }
            if args.iter().skip(2).any(|a| {
                expr_dotted_path(&a.value).is_some_and(|p| {
                    let up = p.to_ascii_uppercase();
                    up.contains("MULTILINE")
                        || up.contains("VERBOSE")
                        || up.ends_with(".M")
                        || up.ends_with(".X")
                })
            }) {
                return Vec::new();
            }
            let (req_start, req_end) = match leaf_low.as_str() {
                "fullmatch" | "matches" => (false, false),
                "match" => (false, true),
                _ => (true, true),
            };
            let (pat_opt, target_opt) = if let Some(re_expr) = recv {
                if let Some(p) = self.resolve_regex_pattern(re_expr) {
                    (
                        Some(p),
                        args.first().and_then(|a| self.resolve_expr_var(&a.value)),
                    )
                } else {
                    (
                        args.first()
                            .and_then(|a| self.resolve_regex_pattern(&a.value)),
                        self.resolve_expr_var(re_expr),
                    )
                }
            } else if args.len() >= 2 {
                (
                    self.resolve_regex_pattern(&args[0].value),
                    self.resolve_expr_var(&args[1].value),
                )
            } else {
                (None, None)
            };
            if let (Some(pat), Some(target_v)) = (pat_opt, target_opt) {
                return self.regex_guard_action(target_v, &pat, req_start, req_end);
            }
        }

        // 2. Constant allowlist membership
        if matches!(leaf_low.as_str(), "contains" | "includes" | "has")
            && let (Some(re_expr), Some(a0)) = (recv, args.first())
            && let Some(lits) = self.resolve_allowlist(re_expr)
            && let Some(target_v) = self.resolve_expr_var(&a0.value)
            && let Some(cs) = charset_for_literal_allowlist(&lits)
        {
            return vec![GuardAction::Charset {
                var: target_v,
                charset: cs,
                clear_hazards: hazards_cleared_by_charset(cs),
                trailing_only_nl: false,
            }];
        }
        if leaf_low == "in_array"
            && args.len() >= 2
            && let Some(target_v) = self.resolve_expr_var(&args[0].value)
            && let Some(lits) = self.resolve_allowlist(&args[1].value)
            && let Some(cs) = charset_for_literal_allowlist(&lits)
        {
            return vec![GuardAction::Charset {
                var: target_v,
                charset: cs,
                clear_hazards: hazards_cleared_by_charset(cs),
                trailing_only_nl: false,
            }];
        }

        // 3. Canonicalized path containment (Law 11 & Law 12)
        if matches!(
            leaf_low.as_str(),
            "starts_with" | "startswith" | "is_relative_to" | "hasprefix"
        ) {
            let (cand_expr, base_expr) = if let Some(re_expr) = recv {
                (Some(re_expr), args.first().map(|a| &a.value))
            } else if args.len() >= 2 {
                (Some(&args[0].value), Some(&args[1].value))
            } else {
                (None, None)
            };
            if let (Some(ce), Some(be)) = (cand_expr, base_expr)
                && let Some(cand_v) = self.resolve_expr_var(ce)
                && let Some(&src_v) = self.state.var_canonical_path_src.get(&cand_v)
            {
                // `Path.is_relative_to` (Python) and `std::path::Path::starts_with` (Rust on a
                // canonicalized `PathBuf`, NOT `.to_string_lossy()`) are component-aware!
                let is_rust_path_starts_with = self.language == "rust" && leaf_low == "starts_with";
                let req_sep = leaf_low != "is_relative_to" && !is_rust_path_starts_with;
                if let Some(base_lit) = self.const_str_of_expr(be) {
                    if is_safe_containment_base(&base_lit, req_sep) {
                        return vec![
                            GuardAction::PathContain {
                                var: cand_v,
                                base_var: None,
                            },
                            GuardAction::PathContain {
                                var: src_v,
                                base_var: None,
                            },
                        ];
                    }
                } else if !req_sep && let Some(bv) = self.resolve_expr_var(be) {
                    return vec![
                        GuardAction::PathContain {
                            var: cand_v,
                            base_var: Some(bv),
                        },
                        GuardAction::PathContain {
                            var: src_v,
                            base_var: Some(bv),
                        },
                    ];
                }
            }
        }

        // 4b. PHP `filter_var($x, FILTER_VALIDATE_*)` predicate guard
        if matches!(self.language, "php" | "php_only")
            && leaf_low == "filter_var"
            && args.len() >= 2
            && let Some(target_v) = self.resolve_expr_var(&args[0].value)
            && let Some(flag_name) = expr_dotted_path(&args[1].value)
            && let Some((cs, clear_mask, _)) = php_filter_var_spec(&flag_name.to_ascii_uppercase())
        {
            return vec![GuardAction::Charset {
                var: target_v,
                charset: cs,
                clear_hazards: clear_mask,
                trailing_only_nl: false,
            }];
        }

        // 4. Built-in character-class predicates
        if matches!(
            leaf_low.as_str(),
            "isdigit"
                | "isdecimal"
                | "isnumeric"
                | "isalnum"
                | "isalpha"
                | "is_numeric"
                | "ctype_digit"
                | "ctype_alnum"
                | "ctype_alpha"
        ) && let Some(v) = recv
            .and_then(|r| self.resolve_expr_var(r))
            .or_else(|| args.first().and_then(|a| self.resolve_expr_var(&a.value)))
        {
            let cs = match leaf_low.as_str() {
                "isdigit" | "isdecimal" | "isnumeric" | "ctype_digit" => MapleCharSet128::digits(),
                "is_numeric" => NUMERIC_CHARSET,
                "isalnum" | "ctype_alnum" => MapleCharSet128::alnum(),
                _ => MapleCharSet128::alpha(),
            };
            return vec![GuardAction::Charset {
                var: v,
                charset: cs,
                clear_hazards: hazards_cleared_by_charset(cs),
                trailing_only_nl: false,
            }];
        }

        // 5. Theorem 11: String equality predicate (`x.equals("a")`, `"a".equals(x)`,
        //    `x.equalsIgnoreCase("a")`, `u.getHost().equals("allowed.example")`).
        if matches!(
            leaf_low.as_str(),
            "equals" | "equalsignorecase" | "eq_ignore_ascii_case"
        ) && args.len() == 1
        {
            if let Some(re_expr) = recv
                && let Some(lit) = self.const_str_of_expr(&args[0].value)
                && let Some(url_guard) = self.extract_url_host_guard(re_expr, &lit)
            {
                return vec![url_guard];
            }
            if let Some(re_expr) = recv
                && let Some(lit) = self.const_str_of_expr(re_expr)
                && let Some(url_guard) = self.extract_url_host_guard(&args[0].value, &lit)
            {
                return vec![url_guard];
            }
            if let Some((var, lits)) = self.extract_single_str_eq_call(callee, args)
                && let Some(cs) = charset_for_literal_allowlist(&lits)
            {
                return vec![GuardAction::Charset {
                    var,
                    charset: cs,
                    clear_hazards: hazards_cleared_by_charset(cs),
                    trailing_only_nl: false,
                }];
            }
        }

        Vec::new()
    }

    /// Theorem 6: Negated call guards (`if (bar.contains("'")) return;`, `if (!bar.includes("\n"))`).
    /// Strictly restricted to single-byte ASCII needles (`unesc.len() == 1 && b < 128`, Law 7).
    fn extract_negated_call_guard(&self, callee: &HirExpr, args: &[HirArg]) -> Vec<GuardAction> {
        let (_, leaf, recv) = decompose_callee(callee);
        let leaf_low = leaf.to_ascii_lowercase();
        if matches!(leaf_low.as_str(), "contains" | "includes")
            && let (Some(re_expr), Some(a0)) = (recv, args.first())
            && let Some(target_v) = self.resolve_expr_var(re_expr)
            && let Some(needle) = self.const_str_of_expr(&a0.value)
            && needle.len() == 1
            && needle.as_bytes()[0] < 128
        {
            let cs = MapleCharSet128::ALL
                .difference(MapleCharSet128::from_bytes(&[needle.as_bytes()[0]]));
            return vec![GuardAction::Charset {
                var: target_v,
                charset: cs,
                clear_hazards: hazards_cleared_by_charset(cs),
                trailing_only_nl: false,
            }];
        }
        Vec::new()
    }

    fn extract_indexof_single_byte(&self, expr: &HirExpr) -> Option<(u16, u8, bool)> {
        let HirExpr::Call { callee, args, .. } = expr else {
            return None;
        };
        let (_, leaf, recv) = decompose_callee(callee);
        let leaf_low = leaf.to_ascii_lowercase();
        if matches!(leaf_low.as_str(), "indexof" | "find")
            && let Some(re_expr) = recv
            && args.len() == 1
        {
            let target_v = self.resolve_expr_var(re_expr)?;
            let needle = self.const_str_of_expr(&args[0].value)?;
            if needle.len() == 1 && needle.as_bytes()[0] < 128 {
                return Some((target_v, needle.as_bytes()[0], false));
            }
        } else if matches!(leaf_low.as_str(), "strpos" | "stripos") && args.len() == 2 {
            let target_v = self.resolve_expr_var(&args[0].value)?;
            let needle = self.const_str_of_expr(&args[1].value)?;
            if needle.len() == 1 && needle.as_bytes()[0] < 128 {
                return Some((target_v, needle.as_bytes()[0], true));
            }
        }
        None
    }

    fn extract_indexof_eq_not_found(&self, left: &HirExpr, right: &HirExpr) -> Option<(u16, u8)> {
        let is_not_found_rhs = |e: &HirExpr, is_php_strpos: bool| -> bool {
            if is_php_strpos {
                matches!(
                    e,
                    HirExpr::Lit {
                        value: HirLiteral::Bool(false),
                        ..
                    }
                )
            } else {
                self.const_int_of_expr(e) == Some(-1)
            }
        };
        if let Some((v, b, is_php)) = self.extract_indexof_single_byte(left)
            && is_not_found_rhs(right, is_php)
        {
            return Some((v, b));
        }
        if let Some((v, b, is_php)) = self.extract_indexof_single_byte(right)
            && is_not_found_rhs(left, is_php)
        {
            return Some((v, b));
        }
        None
    }

    fn extract_indexof_cmp_exclude(
        &self,
        op: BinOp,
        left: &HirExpr,
        right: &HirExpr,
        negated: bool,
    ) -> Option<(u16, u8)> {
        let eff_op = if negated {
            match op {
                BinOp::Lt => BinOp::Ge,
                BinOp::Le => BinOp::Gt,
                BinOp::Gt => BinOp::Le,
                BinOp::Ge => BinOp::Lt,
                other => other,
            }
        } else {
            op
        };
        if let Some((v, b, false)) = self.extract_indexof_single_byte(left)
            && let Some(rhs_i) = self.const_int_of_expr(right)
            && ((eff_op == BinOp::Lt && rhs_i == 0) || (eff_op == BinOp::Le && rhs_i == -1))
        {
            return Some((v, b));
        }
        if let Some((v, b, false)) = self.extract_indexof_single_byte(right)
            && let Some(lhs_i) = self.const_int_of_expr(left)
            && ((eff_op == BinOp::Gt && lhs_i == 0) || (eff_op == BinOp::Ge && lhs_i == -1))
        {
            return Some((v, b));
        }
        None
    }

    fn regex_guard_action(
        &self,
        var: u16,
        pat: &str,
        req_start: bool,
        req_end: bool,
    ) -> Vec<GuardAction> {
        let Some(cs) =
            compile_anchored_regex_charset_for_lang(pat, self.language, req_start, req_end)
        else {
            return Vec::new();
        };
        let trailing_only_nl =
            regex_newline_is_trailing_only_for_lang(pat, self.language, req_start, req_end);
        vec![GuardAction::Charset {
            var,
            charset: cs,
            clear_hazards: hazards_cleared_by_charset(cs),
            trailing_only_nl,
        }]
    }

    fn apply_guards(&mut self, guards: &[GuardAction], sp: (u32, u32)) {
        for g in guards {
            match *g {
                GuardAction::Charset {
                    var,
                    charset,
                    clear_hazards,
                    trailing_only_nl,
                } => {
                    if !self.state.var_pre_strip_var.contains_key(&var) {
                        let pre = self.alloc_var();
                        self.emit_copy(pre, var, sp);
                        self.state.var_pre_strip_var.insert(var, pre);
                    }
                    let mask_idx = self.intern_charset(charset);
                    let parent = self.state.resolve_alias(var);
                    let has_parent = parent != var;
                    self.emit_op(
                        OP_CHARSET_GUARD,
                        u8::from(has_parent),
                        if has_parent { parent } else { 0 },
                        var,
                        0,
                        mask_idx,
                        sp,
                    );
                    if clear_hazards != 0 {
                        self.emit_guard_san(var, clear_hazards, sp);
                        if has_parent {
                            self.emit_guard_san(parent, clear_hazards, sp);
                        }
                    }
                    if trailing_only_nl {
                        self.state.var_trailing_nl.insert(var);
                        if has_parent {
                            self.state.var_trailing_nl.insert(parent);
                        }
                    }
                }
                GuardAction::Sanitize { var, clear_hazards } => {
                    let parent = self.state.resolve_alias(var);
                    self.emit_guard_san(var, clear_hazards, sp);
                    if parent != var {
                        self.emit_guard_san(parent, clear_hazards, sp);
                    }
                }
                GuardAction::PathContain { var, base_var } => {
                    self.emit_guard_san(var, HAZ_PATH, sp);
                    if let Some(bv) = base_var {
                        self.state.var_confined_base.insert(var, bv);
                    }
                }
                GuardAction::ClearTypestate { var, mask } => {
                    self.emit_ts(TS_OP_CLEAR, var, 0, mask, sp);
                    if let Some(e) = self.state.ts_may_unsafe.get_mut(&var) {
                        *e &= !mask;
                    }
                }
            }
        }
    }

    // --- Side-Effect-Free Guard Inspection Helpers ---

    fn resolve_expr_var(&self, expr: &HirExpr) -> Option<u16> {
        match expr {
            HirExpr::Ident { name, .. } => self.var_table.get(name).copied(),
            HirExpr::AddressOf { expr: inner, .. } => self.resolve_expr_var(inner),
            _ => None,
        }
    }

    /// Primitive D: Base-pointer projection unwrapping `(T*)(p + off)` / `&buf[i]` -> base var ID.
    fn resolve_base_ptr_var(&self, expr: &HirExpr) -> Option<u16> {
        match expr {
            HirExpr::Ident { name, .. } => self.var_table.get(name).copied(),
            HirExpr::Cast { expr: inner, .. } | HirExpr::AddressOf { expr: inner, .. } => {
                self.resolve_base_ptr_var(inner)
            }
            HirExpr::Index { base, .. } => self.resolve_base_ptr_var(base),
            HirExpr::Binary {
                op: BinOp::Add | BinOp::Sub,
                left,
                ..
            } => self.resolve_base_ptr_var(left),
            _ => None,
        }
    }

    fn const_int_of_expr(&self, expr: &HirExpr) -> Option<i64> {
        match expr {
            HirExpr::Lit {
                value: HirLiteral::Int(i),
                ..
            } => Some(*i),
            HirExpr::Unary {
                op: UnaryOp::Neg,
                operand,
                ..
            } => self.const_int_of_expr(operand).map(i64::wrapping_neg),
            HirExpr::Unary {
                op: UnaryOp::Plus,
                operand,
                ..
            } => self.const_int_of_expr(operand),
            HirExpr::Ident { name, .. } => self
                .var_table
                .get(name)
                .and_then(|v| self.state.const_ints.get(v).copied())
                .or_else(|| match self.module_consts.get(name) {
                    Some(HirLiteral::Int(i)) => Some(*i),
                    _ => None,
                }),
            _ => None,
        }
    }

    fn const_str_of_expr(&self, expr: &HirExpr) -> Option<String> {
        match expr {
            HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } => Some(s.clone()),
            HirExpr::Ident { name, .. } => self
                .var_table
                .get(name)
                .and_then(|v| self.state.const_strs.get(v).cloned())
                .or_else(|| match self.module_consts.get(name) {
                    Some(HirLiteral::Str(s)) => Some(s.clone()),
                    _ => None,
                }),
            _ => None,
        }
    }

    fn resolve_regex_pattern(&self, expr: &HirExpr) -> Option<String> {
        match expr {
            HirExpr::Lit {
                value: HirLiteral::Regex { pattern, flags },
                ..
            } => Some(format_regex_with_flags(pattern, flags)),
            HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } => Some(s.clone()),
            HirExpr::Ident { name, .. } => self.var_table.get(name).and_then(|v| {
                self.state
                    .const_regexes
                    .get(v)
                    .cloned()
                    .or_else(|| self.state.const_strs.get(v).cloned())
            }),
            _ => None,
        }
    }

    fn resolve_allowlist(&self, expr: &HirExpr) -> Option<Vec<String>> {
        match expr {
            HirExpr::List { elements, .. } if !elements.is_empty() => elements
                .iter()
                .map(|el| self.const_str_of_expr(el))
                .collect(),
            HirExpr::Ident { name, .. } => self
                .var_table
                .get(name)
                .and_then(|v| self.state.const_allowlists.get(v).cloned()),
            _ => None,
        }
    }

    fn extract_single_eq_str(&self, left: &HirExpr, right: &HirExpr) -> Option<(u16, String)> {
        if let (Some(v), Some(s)) = (self.resolve_expr_var(left), self.const_str_of_expr(right)) {
            return Some((v, s));
        }
        if let (Some(s), Some(v)) = (self.const_str_of_expr(left), self.resolve_expr_var(right)) {
            return Some((v, s));
        }
        None
    }

    fn extract_single_str_eq_call(
        &self,
        callee: &HirExpr,
        args: &[HirArg],
    ) -> Option<(u16, Vec<String>)> {
        let (_, leaf, recv) = decompose_callee(callee);
        let leaf_low = leaf.to_ascii_lowercase();
        let case_insensitive = match leaf_low.as_str() {
            "equals" => false,
            "equalsignorecase" | "eq_ignore_ascii_case" => true,
            _ => return None,
        };
        if args.len() != 1 {
            return None;
        }
        let re_expr = recv?;
        let (var, lit) = self.extract_single_eq_str(re_expr, &args[0].value)?;
        let lits = if case_insensitive {
            vec![lit.to_ascii_lowercase(), lit.to_ascii_uppercase()]
        } else {
            vec![lit]
        };
        Some((var, lits))
    }

    fn extract_eq_allowlist_chain(
        &self,
        expr: &HirExpr,
        negated_chain: bool,
    ) -> Option<(u16, Vec<String>)> {
        if negated_chain {
            return match expr {
                HirExpr::Binary {
                    op: BinOp::Ne | BinOp::IsNot,
                    left,
                    right,
                    ..
                } => {
                    let (v, s) = self.extract_single_eq_str(left, right)?;
                    Some((v, vec![s]))
                }
                HirExpr::Unary {
                    op: UnaryOp::Not,
                    operand,
                    ..
                } => self.extract_eq_allowlist_chain(operand, false),
                HirExpr::Binary {
                    op: BinOp::And,
                    left,
                    right,
                    ..
                } => {
                    let (v1, mut l1) = self.extract_eq_allowlist_chain(left, true)?;
                    let (v2, l2) = self.extract_eq_allowlist_chain(right, true)?;
                    (v1 == v2).then(|| {
                        l1.extend(l2);
                        (v1, l1)
                    })
                }
                _ => None,
            };
        }
        match expr {
            HirExpr::Binary {
                op: BinOp::Eq | BinOp::Is,
                left,
                right,
                ..
            } => {
                let (v, s) = self.extract_single_eq_str(left, right)?;
                Some((v, vec![s]))
            }
            HirExpr::Call { callee, args, .. } => self.extract_single_str_eq_call(callee, args),
            HirExpr::Binary {
                op: BinOp::Or,
                left,
                right,
                ..
            } => {
                let (v1, mut l1) = self.extract_eq_allowlist_chain(left, false)?;
                let (v2, l2) = self.extract_eq_allowlist_chain(right, false)?;
                (v1 == v2).then(|| {
                    l1.extend(l2);
                    (v1, l1)
                })
            }
            _ => None,
        }
    }
}

// -----------------------------------------------------------------------------
// Pure Helper Functions
// -----------------------------------------------------------------------------

fn join_const_paths(base: &str, seg: &str) -> String {
    if base.ends_with('/') || base.ends_with('\\') {
        format!("{base}{seg}")
    } else {
        format!("{base}/{seg}")
    }
}

fn eval_str_char_at(s: &str, idx: i64, allow_negative: bool) -> Option<char> {
    let char_len = s.chars().count();
    let pos = if idx < 0 {
        if !allow_negative {
            return None;
        }
        let adjusted = char_len as i64 + idx;
        if adjusted < 0 {
            return None;
        }
        adjusted as usize
    } else {
        idx as usize
    };
    s.chars().nth(pos)
}

fn eval_str_slice(
    s: &str,
    start: i64,
    end: Option<i64>,
    allow_negative: bool,
    swap_if_reversed: bool,
) -> Option<String> {
    let char_len = s.chars().count() as i64;
    let norm = |idx: i64| -> usize {
        let v = if idx < 0 && allow_negative {
            (char_len + idx).max(0)
        } else {
            idx.max(0)
        };
        v.min(char_len) as usize
    };
    let mut a = norm(start);
    let mut b = end.map_or(char_len as usize, norm);
    if a > b {
        if swap_if_reversed {
            std::mem::swap(&mut a, &mut b);
        } else {
            return Some(String::new());
        }
    }
    Some(s.chars().skip(a).take(b - a).collect())
}

fn base64_encode_str(input: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(input.len().div_ceil(3) * 4);
    for chunk in input.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
        let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
        let triple = (b0 << 16) | (b1 << 8) | b2;
        out.push(TABLE[((triple >> 18) & 0x3F) as usize] as char);
        out.push(TABLE[((triple >> 12) & 0x3F) as usize] as char);
        if chunk.len() > 1 {
            out.push(TABLE[((triple >> 6) & 0x3F) as usize] as char);
        } else {
            out.push('=');
        }
        if chunk.len() > 2 {
            out.push(TABLE[(triple & 0x3F) as usize] as char);
        } else {
            out.push('=');
        }
    }
    out
}

fn base64_decode_str(input: &str) -> Option<String> {
    let mut vals = Vec::with_capacity(input.len());
    let mut pad = 0usize;
    for &b in input.as_bytes() {
        if b.is_ascii_whitespace() {
            continue;
        }
        if b == b'=' {
            pad += 1;
            vals.push(0u8);
            continue;
        }
        if pad > 0 {
            return None;
        }
        let v = match b {
            b'A'..=b'Z' => b - b'A',
            b'a'..=b'z' => b - b'a' + 26,
            b'0'..=b'9' => b - b'0' + 52,
            b'+' | b'-' => 62,
            b'/' | b'_' => 63,
            _ => return None,
        };
        vals.push(v);
    }
    if vals.is_empty() || !vals.len().is_multiple_of(4) || pad > 2 {
        return None;
    }
    let mut bytes = Vec::with_capacity((vals.len() / 4) * 3);
    for (ci, chunk) in vals.chunks_exact(4).enumerate() {
        let is_last = (ci + 1) * 4 == vals.len();
        let n = ((chunk[0] as u32) << 18)
            | ((chunk[1] as u32) << 12)
            | ((chunk[2] as u32) << 6)
            | (chunk[3] as u32);
        bytes.push(((n >> 16) & 0xFF) as u8);
        if !is_last || pad < 2 {
            bytes.push(((n >> 8) & 0xFF) as u8);
        }
        if !is_last || pad == 0 {
            bytes.push((n & 0xFF) as u8);
        }
    }
    String::from_utf8(bytes).ok()
}

fn format_regex_with_flags(pattern: &str, flags: &str) -> String {
    if flags.is_empty() {
        pattern.to_string()
    } else {
        format!("/{pattern}/{flags}")
    }
}

fn expr_ident_name(expr: &HirExpr) -> Option<&str> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.as_str()),
        HirExpr::Raw { text, .. } => Some(text.trim()),
        _ => None,
    }
}

fn expr_dotted_path(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.clone()),
        HirExpr::Raw { text, .. } => {
            let t = text.trim();
            (!t.is_empty()).then(|| t.to_string())
        }
        HirExpr::Field { base, field, .. } => {
            let mut prefix = expr_dotted_path(base)?;
            prefix.push('.');
            prefix.push_str(field);
            Some(prefix)
        }
        HirExpr::Call { callee, .. } => expr_dotted_path(callee),
        _ => None,
    }
}

fn decompose_callee(callee: &HirExpr) -> (String, String, Option<&HirExpr>) {
    match callee {
        HirExpr::Ident { name, .. } => {
            let no_gen = name.split('<').next().unwrap_or(name).trim();
            let leaf = no_gen
                .rsplit(['.', ':', '>'])
                .next()
                .unwrap_or(no_gen)
                .to_string();
            (name.clone(), leaf, None)
        }
        HirExpr::Field { base, field, .. } => {
            let full = expr_dotted_path(callee).unwrap_or_else(|| field.clone());
            (full, field.clone(), Some(base.as_ref()))
        }
        HirExpr::Raw { text, .. } => {
            let clean = text.trim().trim_start_matches('\\');
            let no_gen = clean.split('<').next().unwrap_or(clean).trim();
            let leaf = no_gen
                .rsplit(['.', ':', '>', '\\'])
                .next()
                .unwrap_or(no_gen)
                .to_string();
            (clean.to_string(), leaf, None)
        }
        _ => (String::new(), String::new(), None),
    }
}

fn parse_c_array_capacity(ty: &str) -> Option<i64> {
    let open = ty.find('[')?;
    let close = ty[open + 1..].find(']')?;
    ty[open + 1..open + 1 + close]
        .trim()
        .parse::<i64>()
        .ok()
        .filter(|&n| n > 0)
}

fn is_safe_containment_base(base: &str, require_trailing_sep: bool) -> bool {
    let b = base.trim();
    if b.is_empty() || matches!(b, "/" | "\\" | "." | "./" | ".\\" | ".." | "../" | "..\\") {
        return false;
    }
    let bytes = b.as_bytes();
    if bytes.len() == 3
        && bytes[0].is_ascii_alphabetic()
        && bytes[1] == b':'
        && matches!(bytes[2], b'/' | b'\\')
    {
        return false;
    }
    !require_trailing_sep || b.ends_with('/') || b.ends_with('\\')
}

/// Reconstructs a [`TemplateVal`] from a printf / brace format string and returns
/// `(template, used_non_numeric_vars)`. Numeric format specifiers (`%d`, `%ld`, `%zu`, `%f`,
/// `{:d}`, etc.) coerce values to digits and do NOT create injection holes or taint edges.
fn build_printf_template(
    fmt: &str,
    arg_vars: &[u16],
    const_strs: &HashMap<u16, String>,
) -> (TemplateVal, Vec<u16>) {
    let mut out = TemplateVal::from_literal(String::new());
    let mut used_vars = Vec::new();
    let mut arg_idx = 0usize;
    let bytes = fmt.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'%' {
                out.text.push('%');
                i += 2;
                continue;
            }
            // Parse optional printf flags, width, precision, and length modifiers (`%[-+#0 ]*[0-9*]*(\.[0-9*]*)?[hljztL]*[conv]`)
            let mut j = i + 1;
            while j < bytes.len() && matches!(bytes[j], b'-' | b'+' | b' ' | b'#' | b'0') {
                j += 1;
            }
            while j < bytes.len() && (bytes[j].is_ascii_digit() || bytes[j] == b'*') {
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'.' {
                j += 1;
                while j < bytes.len() && (bytes[j].is_ascii_digit() || bytes[j] == b'*') {
                    j += 1;
                }
            }
            while j < bytes.len() && matches!(bytes[j], b'h' | b'l' | b'j' | b'z' | b't' | b'L') {
                j += 1;
            }
            if j < bytes.len() {
                match bytes[j] {
                    b's' | b'S' | b'v' | b'q' | b'r' | b'c' => {
                        if let Some(&av) = arg_vars.get(arg_idx) {
                            if let Some(cs) = const_strs.get(&av) {
                                out.text.push_str(cs);
                            } else {
                                out = out.concat(&TemplateVal::from_var(av));
                                used_vars.push(av);
                            }
                            arg_idx += 1;
                        }
                        i = j + 1;
                        continue;
                    }
                    b'd' | b'i' | b'u' | b'f' | b'F' | b'e' | b'E' | b'g' | b'G' | b'x' | b'X'
                    | b'o' | b'p' => {
                        out.text.push('0');
                        arg_idx += 1;
                        i = j + 1;
                        continue;
                    }
                    _ => {}
                }
            }
        }
        if bytes[i] == b'{' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'{' {
                out.text.push('{');
                i += 2;
                continue;
            }
            if let Some(rel_close) = fmt[i + 1..].find('}') {
                let inner = &fmt[i + 1..i + 1 + rel_close];
                let (key_part, spec_part) = inner.split_once(':').unwrap_or((inner, ""));
                let is_numeric_spec = spec_part.as_bytes().last().is_some_and(|&b| {
                    matches!(b, b'd' | b'i' | b'u' | b'f' | b'x' | b'X' | b'o' | b'b')
                });
                let target_idx = if key_part.is_empty() {
                    let cur = arg_idx;
                    arg_idx += 1;
                    Some(cur)
                } else {
                    key_part.parse::<usize>().ok()
                };
                if is_numeric_spec {
                    out.text.push('0');
                } else if let Some(idx) = target_idx
                    && let Some(&av) = arg_vars.get(idx)
                {
                    if let Some(cs) = const_strs.get(&av) {
                        out.text.push_str(cs);
                    } else {
                        out = out.concat(&TemplateVal::from_var(av));
                        used_vars.push(av);
                    }
                }
                i += rel_close + 2;
                continue;
            }
        }
        let ch = fmt[i..].chars().next().unwrap_or(' ');
        out.text.push(ch);
        i += ch.len_utf8();
    }
    (out, used_vars)
}

fn strip_hole_sentinels(template: &str) -> String {
    let mut s = template.to_string();
    for h in 0..MAX_HOLES {
        let needle = format!("__MAPLE_H{h}__");
        if s.contains(&needle) {
            s = s.replace(&needle, " ");
        }
    }
    s
}

fn is_rust_numeric_parse(full_low: &str, leaf_low: &str) -> bool {
    let check = if leaf_low.contains("::<") {
        leaf_low
    } else {
        full_low
    };
    let Some(start) = check.find("::<") else {
        return false;
    };
    let rest = &check[start + 3..];
    let ty = rest.split('>').next().unwrap_or("").trim();
    matches!(
        ty,
        "i8" | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "f32"
            | "f64"
            | "bool"
    )
}

fn php_xml_args_safe_nonet(flag_args: &[HirArg]) -> bool {
    let mut has_nonet = false;
    let mut has_noent = false;
    for a in flag_args {
        scan_xml_flag_expr(&a.value, &mut has_nonet, &mut has_noent);
    }
    has_nonet && !has_noent
}

fn scan_xml_flag_expr(expr: &HirExpr, has_nonet: &mut bool, has_noent: &mut bool) {
    match expr {
        HirExpr::Ident { name, .. } => {
            if name.eq_ignore_ascii_case("LIBXML_NONET") {
                *has_nonet = true;
            } else if name.eq_ignore_ascii_case("LIBXML_NOENT")
                || name.eq_ignore_ascii_case("LIBXML_DTDLOAD")
            {
                *has_noent = true;
            }
        }
        HirExpr::Binary { left, right, .. } => {
            scan_xml_flag_expr(left, has_nonet, has_noent);
            scan_xml_flag_expr(right, has_nonet, has_noent);
        }
        _ => {}
    }
}

fn is_php_allowed_classes_false(expr: &HirExpr) -> bool {
    let HirExpr::Map { entries, .. } = expr else {
        return false;
    };
    entries.iter().any(|(k, v)| {
        matches!(
            k,
            Some(HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            }) if s.eq_ignore_ascii_case("allowed_classes")
        ) && matches!(
            v,
            HirExpr::Lit {
                value: HirLiteral::Bool(false),
                ..
            }
        )
    })
}

fn map_enables_shell(expr: &HirExpr) -> bool {
    let HirExpr::Map { entries, .. } = expr else {
        return false;
    };
    entries.iter().any(|(k, v)| {
        let is_shell = match k {
            Some(HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            })
            | Some(HirExpr::Ident { name: s, .. }) => s.eq_ignore_ascii_case("shell"),
            _ => false,
        };
        is_shell
            && !matches!(
                v,
                HirExpr::Lit {
                    value: HirLiteral::Bool(false),
                    ..
                }
            )
    })
}

fn expr_contains_wildcard_str(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } => matches!(s.trim(), "**" | "*" | ".*" | ".+" | "^.*$"),
        HirExpr::List { elements, .. } => elements.iter().any(expr_contains_wildcard_str),
        HirExpr::Call { args, .. } => args.iter().any(|a| expr_contains_wildcard_str(&a.value)),
        _ => false,
    }
}

fn collect_free_idents_stmts(stmts: &[HirStmt], bound: &HashSet<&str>, out: &mut Vec<String>) {
    for s in stmts {
        match s {
            HirStmt::VarDecl { init: Some(e), .. }
            | HirStmt::Assign { value: e, .. }
            | HirStmt::Expr { expr: e, .. }
            | HirStmt::Return { value: Some(e), .. }
            | HirStmt::Throw { value: Some(e), .. } => collect_free_idents_expr(e, bound, out),
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_free_idents_expr(cond, bound, out);
                collect_free_idents_stmts(then_body, bound, out);
                collect_free_idents_stmts(else_body, bound, out);
            }
            HirStmt::Loop {
                cond,
                iter_expr,
                body,
                ..
            } => {
                if let Some(c) = cond {
                    collect_free_idents_expr(c, bound, out);
                }
                if let Some(ie) = iter_expr {
                    collect_free_idents_expr(ie, bound, out);
                }
                collect_free_idents_stmts(body, bound, out);
            }
            HirStmt::Block { stmts, .. } => collect_free_idents_stmts(stmts, bound, out),
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                collect_free_idents_stmts(body, bound, out);
                for c in catches {
                    collect_free_idents_stmts(&c.body, bound, out);
                }
                collect_free_idents_stmts(finally, bound, out);
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                collect_free_idents_expr(scrutinee, bound, out);
                for a in arms {
                    collect_free_idents_stmts(&a.body, bound, out);
                }
                collect_free_idents_stmts(default, bound, out);
            }
            _ => {}
        }
    }
}

fn collect_free_idents_expr(expr: &HirExpr, bound: &HashSet<&str>, out: &mut Vec<String>) {
    match expr {
        HirExpr::Ident { name, .. } => {
            if !bound.contains(name.as_str()) && !out.contains(name) {
                out.push(name.clone());
            }
        }
        HirExpr::Field { base, .. }
        | HirExpr::Unary { operand: base, .. }
        | HirExpr::Cast { expr: base, .. }
        | HirExpr::AddressOf { expr: base, .. }
        | HirExpr::Deref { expr: base, .. } => collect_free_idents_expr(base, bound, out),
        HirExpr::Index { base, index, .. } => {
            collect_free_idents_expr(base, bound, out);
            collect_free_idents_expr(index, bound, out);
        }
        HirExpr::Binary { left, right, .. } => {
            collect_free_idents_expr(left, bound, out);
            collect_free_idents_expr(right, bound, out);
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_free_idents_expr(cond, bound, out);
            collect_free_idents_expr(then_expr, bound, out);
            collect_free_idents_expr(else_expr, bound, out);
        }
        HirExpr::Call { callee, args, .. } => {
            collect_free_idents_expr(callee, bound, out);
            for a in args {
                collect_free_idents_expr(&a.value, bound, out);
            }
        }
        HirExpr::Template { parts, .. } => {
            for p in parts {
                if let HirTemplatePart::Expr(e) = p {
                    collect_free_idents_expr(e, bound, out);
                }
            }
        }
        HirExpr::List { elements, .. } => {
            for e in elements {
                collect_free_idents_expr(e, bound, out);
            }
        }
        HirExpr::Map { entries, .. } => {
            for (k, v) in entries {
                if let Some(ke) = k {
                    collect_free_idents_expr(ke, bound, out);
                }
                collect_free_idents_expr(v, bound, out);
            }
        }
        HirExpr::AssignExpr { value, .. } => collect_free_idents_expr(value, bound, out),
        _ => {}
    }
}

fn split_callee_recv_method(full: &str) -> (&str, &str) {
    if let Some((r, m)) = full.rsplit_once('.') {
        (r, m)
    } else if let Some((r, m)) = full.rsplit_once("::") {
        (r, m)
    } else if let Some((r, m)) = full.rsplit_once("->") {
        (r, m)
    } else {
        ("", full)
    }
}

/// Exact PHP `ext/filter/sanitizing_filters.c` & `logical_filters.c` character sets.
/// Returns `(surviving_charset, clear_hazards, mark_html_escaped)`.
fn php_filter_var_spec(flag_up: &str) -> Option<(MapleCharSet128, u64, bool)> {
    match flag_up {
        "FILTER_SANITIZE_NUMBER_INT" | "FILTER_VALIDATE_INT" | "FILTER_VALIDATE_BOOLEAN" => Some((
            MapleCharSet128::digits().with_byte(b'+').with_byte(b'-'),
            ALL_INJECTION_HAZ,
            false,
        )),
        "FILTER_SANITIZE_NUMBER_FLOAT" | "FILTER_VALIDATE_FLOAT" => Some((
            MapleCharSet128::digits()
                .with_byte(b'+')
                .with_byte(b'-')
                .with_byte(b'.')
                .with_byte(b'e')
                .with_byte(b'E'),
            ALL_INJECTION_HAZ,
            false,
        )),
        "FILTER_SANITIZE_SPECIAL_CHARS" | "FILTER_SANITIZE_FULL_SPECIAL_CHARS" => {
            Some((MapleCharSet128::after_html_escape(), HAZ_XSS, true))
        }
        // PHP `ext/filter/sanitizing_filters.c`: `php_filter_email` allows
        // `[a-zA-Z0-9!#$%&'*+-=?^_`{|}~@.[]]` (strips `< > " ; ( )` so body HTML is safe,
        // while preserving `'`, `` ` ``, `{`, `}` which still allow JS/SQL/LDAP/XPath breakout!).
        "FILTER_SANITIZE_EMAIL" | "FILTER_VALIDATE_EMAIL" => {
            let cs = MapleCharSet128::alnum()
                .union(MapleCharSet128::from_bytes(b"!#$%&'*+-=?^_`{|}~@.[]"));
            Some((cs, HAZ_XSS, false))
        }
        "FILTER_SANITIZE_URL" => {
            // PHP `php_filter_url` allows RFC-3986 + `$-_.+!*'(),{}|\\^~[]`<>#%";/?:@&=`.
            // Note: `< > ' "` survive, so it does NOT clear HTML/SQL/JS/URL hazards!
            let cs = MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(
                b"$-_.+!*'(),{}|\\^~[]`<>#%\";/?:@&=",
            ));
            Some((cs, 0, false))
        }
        "FILTER_VALIDATE_IP" => Some((
            MapleCharSet128::alnum().with_byte(b'.').with_byte(b':'),
            ALL_INJECTION_HAZ,
            false,
        )),
        _ => None,
    }
}
