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
    AssignOp, BinOp, HirArg, HirClass, HirExpr, HirFile, HirFn, HirImport, HirLiteral, HirParam,
    HirStmt, HirTarget, HirTemplatePart, Span, UnaryOp,
};
use maple_abi::{
    ALL_INJECTION_HAZ, BIN_ADD, BIN_AND, BIN_DIV, BIN_EQ, BIN_GE, BIN_GT, BIN_LE, BIN_LT, BIN_MOD,
    BIN_MUL, BIN_NE, BIN_OR, BIN_SUB, BIN_XOR, BIT_CLI_ARG, BIT_HTTP_BODY, BIT_HTTP_PARAM,
    CONST_TOP_VAL, HAZ_MEM_OOB, HAZ_PATH, HAZ_REDIRECT, HAZ_SSRF, HAZ_XSS, INT_CHECK_IN_BOUNDS,
    INT_CHECK_NONZERO, INT_CHECK_SIZE_LE, MAPLE_MAX_PARAMS, MAPLE_NO_BLOCK, MERGE_STR_CONCAT,
    MapleBlock, MapleCharSet128, MapleInst, OP_ARG, OP_BRANCH_CONST, OP_CALL_SUMMARY,
    OP_CHARSET_GUARD, OP_CHARSET_INTERSECT, OP_CONST_BINOP, OP_COPY, OP_GUARD_SANITIZE,
    OP_INT_CHECK, OP_KILL, OP_LOAD_KEY, OP_MERGE, OP_RETURN, OP_SANITIZE, OP_SINK, OP_SOURCE,
    OP_STORE_FIELD_SUMMARY, OP_STORE_KEY, OP_TYPESTATE, TS_ALLOCATED, TS_DESER_SAFE, TS_FIXED_BUF,
    TS_FREED, TS_MAYBE_NULL, TS_OP_CHECK, TS_OP_CLEAR, TS_OP_SET, TS_PTR_OFFSET, TS_URL_VALIDATED,
    TS_XML_UNSAFE, fnv1a_56, pack_const_int, pack_const_str, param_tag_bit,
};
use maple_verify::{SinkVerdict, verify_template_xss};

use crate::catalog::{
    CharsetEffect, SinkRule, TypestateAction, is_entrypoint_fn, is_hardcoded_secret_assignment,
    is_request_param, is_tls_disable_kv, is_typed_scalar_safe, lookup_direct_call,
    lookup_sanitizer, lookup_sink, lookup_source_call, lookup_source_expr, lookup_template_rule,
    lookup_typestate,
};
use crate::charset::{
    charset_for_literal_allowlist, charset_for_php_html_escape, charset_for_regex_strip_for_lang,
    charset_for_removed_substring, compile_anchored_regex_charset_for_lang,
    hazards_cleared_by_charset, regex_newline_is_trailing_only_for_lang,
};

const MAX_FUNC_VARS: u16 = 4096;
const MAX_HOLES: usize = 8;
const NUMERIC_CHARSET: MapleCharSet128 = MapleCharSet128::digits().with_byte(b'-').with_byte(b'.');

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
    pub span: (u32, u32),
    pub num_params: u32,
    pub num_vars: u16,
    pub param_names: Vec<String>,
    pub blocks: Vec<MapleBlock>,
    pub insts: Vec<MapleInst>,
    pub inst_spans: Vec<(u32, u32)>,
    pub charset_masks: Vec<MapleCharSet128>,
    pub call_sites: Vec<PendingCallSite>,
    pub sink_meta: HashMap<u32, SinkMeta>,
    pub direct_findings: Vec<DirectFinding>,
    pub has_leak_check_vars: Vec<(u16, (u32, u32))>,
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
    let module_consts = collect_unique_module_consts(&hir.consts);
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
            &module_consts,
            &mut functions,
        );
    }

    for cls in &hir.classes {
        compile_class_into(file_id, hir.language, cls, &module_consts, &mut functions);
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
            is_script_entry,
            &module_consts,
        );
        compiler.compile_body(&module_fn.body);
        let (main_fn, nested) = compiler.finish();
        functions.push(main_fn);
        functions.extend(nested);
    }

    LoweredFile {
        file_id,
        language: hir.language,
        path: path.to_string(),
        imports: hir.imports.clone(),
        functions,
        direct_findings,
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

fn compile_class_into(
    file_id: u32,
    language: &'static str,
    cls: &HirClass,
    module_consts: &HashMap<String, HirLiteral>,
    out: &mut Vec<LoweredFunction>,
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
        compile_fn_into(file_id, language, &m, Some(&cls.name), module_consts, out);
    }
}

fn compile_fn_into(
    file_id: u32,
    language: &'static str,
    func: &HirFn,
    class_name: Option<&str>,
    module_consts: &HashMap<String, HirLiteral>,
    out: &mut Vec<LoweredFunction>,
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
    let is_entry = is_entrypoint_fn(language, &func.name, &func.annotations, &param_meta);

    let mut compiler = FnCompiler::new(
        file_id,
        language,
        func,
        qname,
        cls.map(str::to_string),
        is_entry,
        module_consts,
    );
    compiler.compile_body(&func.body);
    let (lowered, nested) = compiler.finish();
    out.push(lowered);
    out.extend(nested);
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
    var_templates: HashMap<u16, TemplateVal>,
    var_types: HashMap<u16, String>,
    copy_alias: HashMap<u16, u16>,
    var_pre_strip_var: HashMap<u16, u16>,
    var_stripped_chars: HashMap<u16, MapleCharSet128>,
    var_html_escaped: HashSet<u16>,
    var_trailing_nl: HashSet<u16>,
    var_canonical_path_src: HashMap<u16, u16>,
    var_url_parsed_from: HashMap<u16, u16>,
    buf_cap_vars: HashMap<u16, u16>,
    /// Dual-lattice typestate: MUST-safe bits (AND-joined across branches).
    ts_must_safe: HashMap<u16, u64>,
    /// Dual-lattice typestate: MAY-unsafe bits (OR-joined across branches).
    ts_may_unsafe: HashMap<u16, u64>,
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
        self.var_templates.remove(&v);
        self.copy_alias.remove(&v);
        self.var_pre_strip_var.remove(&v);
        self.var_stripped_chars.remove(&v);
        self.var_html_escaped.remove(&v);
        self.var_trailing_nl.remove(&v);
        self.var_canonical_path_src.remove(&v);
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
        copy_entry(&mut self.var_templates, src, dst);
        copy_entry(&mut self.var_types, src, dst);
        copy_entry(&mut self.var_pre_strip_var, src, dst);
        copy_entry(&mut self.var_stripped_chars, src, dst);
        copy_entry(&mut self.var_canonical_path_src, src, dst);
        copy_entry(&mut self.var_url_parsed_from, src, dst);
        copy_entry(&mut self.buf_cap_vars, src, dst);
        copy_entry(&mut self.ts_must_safe, src, dst);
        copy_entry(&mut self.ts_may_unsafe, src, dst);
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
        var_url_parsed_from: intersect_map(&a.var_url_parsed_from, &b.var_url_parsed_from),
        buf_cap_vars: intersect_map(&a.buf_cap_vars, &b.buf_cap_vars),
        ts_must_safe,
        ts_may_unsafe,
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

struct FnCompiler<'a> {
    file_id: u32,
    language: &'static str,
    name: String,
    qualified_name: String,
    class_name: Option<String>,
    is_entrypoint: bool,
    is_test: bool,
    span: (u32, u32),
    num_params: u32,
    param_names: Vec<String>,
    blocks: Vec<BlockBuf>,
    cur_block: u32,
    var_table: HashMap<String, u16>,
    next_var: u16,
    charset_masks: Vec<MapleCharSet128>,
    pending_calls: Vec<(u32, u32, PendingCallSite)>,
    pending_sinks: Vec<(u32, u32, SinkMeta)>,
    direct_findings: Vec<DirectFinding>,
    alloc_vars: Vec<(u16, (u32, u32))>,
    escaped_allocs: HashSet<u16>,
    state: FlowState,
    loop_stack: Vec<(u32, u32)>,
    nested_fns: Vec<LoweredFunction>,
    closure_counter: u32,
    module_consts: &'a HashMap<String, HirLiteral>,
}

impl<'a> FnCompiler<'a> {
    fn new(
        file_id: u32,
        language: &'static str,
        func: &HirFn,
        qualified_name: String,
        class_name: Option<String>,
        is_entrypoint: bool,
        module_consts: &'a HashMap<String, HirLiteral>,
    ) -> Self {
        let mut compiler = Self {
            file_id,
            language,
            name: func.name.clone(),
            qualified_name,
            class_name,
            is_entrypoint,
            is_test: func.is_test,
            span: (func.span.start, func.span.end),
            num_params: func.params.len() as u32,
            param_names: func.params.iter().map(|p| p.name.clone()).collect(),
            blocks: vec![BlockBuf::new()],
            cur_block: 0,
            var_table: HashMap::new(),
            next_var: 0,
            charset_masks: Vec::new(),
            pending_calls: Vec::new(),
            pending_sinks: Vec::new(),
            direct_findings: Vec::new(),
            alloc_vars: Vec::new(),
            escaped_allocs: HashSet::new(),
            state: FlowState::default(),
            loop_stack: Vec::new(),
            nested_fns: Vec::new(),
            closure_counter: 0,
            module_consts,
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
                || is_request_param(param.ty.as_deref(), &param.annotations)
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

    fn finish(self) -> (LoweredFunction, Vec<LoweredFunction>) {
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
            span: self.span,
            num_params: self.num_params,
            num_vars: self.next_var.max(1),
            param_names: self.param_names,
            blocks: flat_blocks,
            insts: flat_insts,
            inst_spans: flat_spans,
            charset_masks: self.charset_masks,
            call_sites,
            sink_meta,
            direct_findings: self.direct_findings,
            has_leak_check_vars,
        };
        (func, self.nested_fns)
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
                    self.escaped_allocs.insert(v);
                    self.escaped_allocs.insert(self.state.resolve_alias(v));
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
                if let Some(&(_, exit_blk)) = self.loop_stack.last() {
                    self.set_jump(exit_blk);
                } else {
                    self.blocks[self.cur_block as usize].terminated = true;
                }
            }
            HirStmt::Continue { .. } => {
                if let Some(&(header_blk, _)) = self.loop_stack.last() {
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
                    false,
                    self.module_consts,
                );
                sub.compile_body(&local_fn.body);
                let (lfn, nested) = sub.finish();
                self.nested_fns.push(lfn);
                self.nested_fns.extend(nested);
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
                self.store_index(base_v, idx_v, src, sp);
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
                self.store_index(base_v, idx_v, rhs_v, sp);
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
        let flow = field.to_ascii_lowercase();
        if matches!(
            flow.as_str(),
            "innerhtml" | "outerhtml" | "dangerouslysetinnerhtml"
        ) {
            self.emit_sink_with_meta(3, HAZ_XSS, Some("html"), val_v, sp);
        }
        self.escaped_allocs.insert(val_v);
        self.escaped_allocs.insert(self.state.resolve_alias(val_v));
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

    fn store_index(&mut self, base_v: u16, idx_v: u16, val_v: u16, sp: (u32, u32)) {
        self.state.const_allowlists.remove(&base_v);
        self.escaped_allocs.insert(val_v);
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
        if let Some(ks) = self.state.const_strs.get(&idx_v).cloned() {
            self.emit_op(
                OP_STORE_KEY,
                1,
                base_v,
                0,
                val_v,
                fnv1a_56(ks.as_bytes()),
                sp,
            );
        } else {
            self.emit_op(OP_STORE_KEY, 0, base_v, idx_v, val_v, 0, sp);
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
        let entry_state = self.state.clone();
        let join_blk = self.new_block();
        let mut reachable = Vec::new();
        let mut prev_dispatch = self.cur_block;

        for arm in arms {
            let arm_blk = self.new_block();
            let next_dispatch = self.new_block();
            self.switch_to(prev_dispatch);
            let cmp_v = self.alloc_clean(CONST_TOP_VAL, sp);
            self.set_branch(cmp_v, arm_blk, next_dispatch, sp);

            self.state = entry_state.clone();
            self.switch_to(arm_blk);
            let pat_lits: Vec<String> = arm
                .patterns
                .iter()
                .filter_map(|p| match p {
                    HirExpr::Lit {
                        value: HirLiteral::Str(s),
                        ..
                    } => Some(s.clone()),
                    _ => None,
                })
                .collect();
            if !pat_lits.is_empty()
                && pat_lits.len() == arm.patterns.len()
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
            self.compile_body(&arm.body);
            if !self.is_cur_terminated() {
                self.set_jump(join_blk);
                reachable.push(self.state.clone());
            }
            prev_dispatch = next_dispatch;
        }

        self.state = entry_state;
        self.switch_to(prev_dispatch);
        self.compile_body(default);
        if !self.is_cur_terminated() {
            self.set_jump(join_blk);
            reachable.push(self.state.clone());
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
        self.loop_stack.push((header_blk, exit_blk));
        self.compile_body(body);
        if let Some(upd) = update
            && !self.is_cur_terminated()
        {
            self.lower_stmt(upd);
        }
        self.loop_stack.pop();
        let body_state = self.state.clone();
        if !self.is_cur_terminated() {
            self.set_jump(header_blk);
        }

        self.switch_to(exit_blk);
        self.state = merge_snapshots(&pre_loop, &body_state);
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
                dst
            }
            HirExpr::Index { base, index, .. } => {
                if let Some(path) = expr_dotted_path(base)
                    && let Some(mask) = lookup_source_expr(self.language, &path)
                {
                    let _ = self.lower_expr(index);
                    let v = self.alloc_var();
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
                if let Some(ks) = self.state.const_strs.get(&idx_v).cloned() {
                    self.emit_op(OP_LOAD_KEY, 1, dst, base_v, 0, fnv1a_56(ks.as_bytes()), sp);
                } else {
                    self.emit_op(OP_LOAD_KEY, 0, dst, base_v, idx_v, 0, sp);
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
                            self.state.const_bools.insert(dst, !b);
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
                            self.state
                                .const_ints
                                .insert(dst, if *op == UnaryOp::BitNot { !i } else { i });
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
                let mut all_const = !elements.is_empty();
                for el in elements {
                    let ev = self.lower_expr(el);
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

        if op == BinOp::Mod && self.state.const_strs.contains_key(&lv) {
            let fmt = self.state.const_strs[&lv].clone();
            let tpl = build_printf_template(&fmt, &[rv], &self.state.const_strs);
            self.emit_merge(MERGE_STR_CONCAT, dst, lv, rv, sp);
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
            if let (Some(&a), Some(&b)) = (
                self.state.const_ints.get(&lv),
                self.state.const_ints.get(&rv),
            ) {
                match op {
                    BinOp::Add => {
                        self.state.const_ints.insert(dst, a.wrapping_add(b));
                    }
                    BinOp::Sub => {
                        self.state.const_ints.insert(dst, a.wrapping_sub(b));
                    }
                    BinOp::Mul => {
                        self.state.const_ints.insert(dst, a.wrapping_mul(b));
                    }
                    BinOp::Div if b != 0 => {
                        self.state.const_ints.insert(dst, a / b);
                    }
                    BinOp::Mod if b != 0 => {
                        self.state.const_ints.insert(dst, a % b);
                    }
                    BinOp::Eq => {
                        self.state.const_bools.insert(dst, a == b);
                    }
                    BinOp::Ne => {
                        self.state.const_bools.insert(dst, a != b);
                    }
                    BinOp::Lt => {
                        self.state.const_bools.insert(dst, a < b);
                    }
                    BinOp::Le => {
                        self.state.const_bools.insert(dst, a <= b);
                    }
                    BinOp::Gt => {
                        self.state.const_bools.insert(dst, a > b);
                    }
                    BinOp::Ge => {
                        self.state.const_bools.insert(dst, a >= b);
                    }
                    _ => {}
                }
            }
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
            false,
            self.module_consts,
        );
        sub.compile_body(&closure_fn.body);
        let (lfn, nested) = sub.finish();
        self.nested_fns.push(lfn);
        self.nested_fns.extend(nested);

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
        for a in args {
            let av = self.lower_expr(&a.value);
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

        // 1. Container mutators invalidate immutable constant allowlists
        if matches!(
            leaf_low.as_str(),
            "append"
                | "push"
                | "add"
                | "extend"
                | "insert"
                | "unshift"
                | "splice"
                | "put"
                | "set"
                | "array_push"
                | "array_unshift"
                | "array_splice"
        ) {
            if let Some(rv) = recv_var {
                self.state.const_allowlists.remove(&rv);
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

        // 3. Compiled regex tracking
        if matches!(
            full_low.as_str(),
            "re.compile"
                | "pattern.compile"
                | "regex::new"
                | "regexp.mustcompile"
                | "regexp.compile"
                | "regexp"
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
            if leaf_low != "clean" {
                self.state
                    .var_canonical_path_src
                    .insert(dst, self.state.resolve_alias(sv));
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

        // 5. String formatting & path joining
        if let Some(fmt_dst) =
            self.try_lower_string_format(&full_low, &leaf_low, recv_var, &arg_vars, sp)
        {
            return fmt_dst;
        }

        // 6. C/C++ format string & memory-copy bounds checks
        if matches!(self.language, "c" | "cpp") {
            self.check_c_memory_and_format_calls(&leaf_low, &arg_vars, &const_arg_strs, sp);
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

        // 11. PHP `file_get_contents("php://input")` is an HTTP body source
        if leaf_low == "file_get_contents"
            && const_arg_strs
                .first()
                .and_then(|s| s.as_deref())
                .is_some_and(|s| s.eq_ignore_ascii_case("php://input"))
        {
            let dst = self.alloc_var();
            self.emit_source(dst, BIT_HTTP_BODY | ALL_INJECTION_HAZ, sp);
            return dst;
        }

        // 12. Source calls (`catalog::lookup_source_call`)
        if let Some(src_mask) = lookup_source_call(self.language, &full_callee, &method_leaf) {
            let dst = self.alloc_var();
            self.emit_source(dst, src_mask, sp);
            if matches!(leaf_low.as_str(), "gets" | "fgets")
                && let Some(&buf_v) = arg_vars.first()
            {
                self.emit_source(buf_v, src_mask, sp);
            }
            return dst;
        }

        // 13. Declarative Sink calls (`catalog::lookup_sink`) — MUST run before generic `dict.get(k)`!
        let matched_sink = if let Some(sink_rule) = lookup_sink(
            self.language,
            &full_callee,
            &method_leaf,
            recv_expr_lower.as_deref(),
            recv_type_lower.as_deref(),
        ) {
            self.lower_sink_call(
                sink_rule, &full_low, &leaf_low, recv_var, args, &arg_vars, sp,
            );
            true
        } else {
            false
        };

        // Single-arg dictionary `.get(key)` may return None/null -> TS_MAYBE_NULL
        if !matched_sink
            && leaf_low == "get"
            && let Some(rv) = recv_var
            && arg_vars.len() == 1
        {
            let dst = self.alloc_var();
            self.emit_op(OP_LOAD_KEY, 0, dst, rv, arg_vars[0], 0, sp);
            self.emit_ts(TS_OP_SET, dst, 0, TS_MAYBE_NULL, sp);
            *self.state.ts_may_unsafe.entry(dst).or_insert(0) |= TS_MAYBE_NULL;
            return dst;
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
            return self.emit_user_call(&closure_qname, None, None, &cb_args, sp);
        }

        // 15. User-defined / inter-procedural call site (or direct local closure call)
        if let HirExpr::Ident { name, .. } = callee
            && let Some(&fn_var) = self.var_table.get(name)
            && let Some((closure_qname, captured)) =
                self.state.closure_bindings.get(&fn_var).cloned()
        {
            let mut all_args = arg_vars;
            all_args.extend(captured);
            return self.emit_user_call(&closure_qname, None, None, &all_args, sp);
        }

        let dst = self.emit_user_call(&full_callee, recv_var, recv_type_lower, &arg_vars, sp);
        if is_new && !method_leaf.is_empty() {
            self.state.var_types.insert(dst, method_leaf);
        }
        dst
    }

    fn emit_user_call(
        &mut self,
        callee_name: &str,
        recv_var: Option<u16>,
        receiver_type: Option<String>,
        arg_vars: &[u16],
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
                receiver_type,
                arg_vars: arg_vars.to_vec(),
                dst_var: dst,
                span: sp,
            },
        ));
        dst
    }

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
    ) {
        if rule.rule_id == 1
            && let Some(param_idx) = rule.param_sql_arg
            && arg_vars.len() > param_idx
            && let Some(&sql_v) = arg_vars.first()
            && self.state.const_strs.contains_key(&sql_v)
        {
            return;
        }
        if rule.rule_id == 2
            && rule.array_execve_safe
            && self.is_execve_call_safe(full_low, args, arg_vars)
        {
            return;
        }
        if rule.rule_id == 6 {
            if let Some(rv) = recv_var
                && (self.state.ts_must_safe.get(&rv).copied().unwrap_or(0) & TS_DESER_SAFE) != 0
            {
                return;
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
                return;
            }
            if leaf_low == "unserialize"
                && let Some(opt_arg) = args.get(1)
                && is_php_allowed_classes_false(&opt_arg.value)
            {
                return;
            }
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
        let Some(a0) = args.first() else {
            return false;
        };
        let (bin_str, second_str) = match &a0.value {
            HirExpr::List { elements, .. } => (
                elements.first().and_then(|e| self.const_str_of_expr(e)),
                elements.get(1).and_then(|e| self.const_str_of_expr(e)),
            ),
            _ => {
                if full_low.contains("subprocess") {
                    return false;
                }
                (
                    self.state.const_strs.get(&arg_vars[0]).cloned(),
                    arg_vars
                        .get(1)
                        .and_then(|v| self.state.const_strs.get(v).cloned()),
                )
            }
        };
        let Some(bin) = bin_str else {
            return false;
        };
        let bin_leaf = bin
            .rsplit(['/', '\\'])
            .next()
            .unwrap_or(&bin)
            .to_ascii_lowercase();
        if matches!(
            bin_leaf.as_str(),
            "sh" | "bash"
                | "zsh"
                | "dash"
                | "ksh"
                | "csh"
                | "cmd"
                | "cmd.exe"
                | "powershell"
                | "pwsh"
                | "python"
                | "python3"
                | "perl"
                | "ruby"
                | "node"
                | "php"
        ) {
            return false;
        }
        !(bin_leaf == "env" && second_str.as_deref().is_some_and(|s| s.starts_with("-S")))
    }

    fn emit_sink_with_meta(
        &mut self,
        rule_id: u32,
        hazard_mask: u64,
        secondary_lang: Option<&'static str>,
        payload_var: u16,
        sp: (u32, u32),
    ) {
        let (blk_id, local_idx) =
            self.emit_op(OP_SINK, 0, rule_id as u16, payload_var, 0, hazard_mask, sp);
        let (template, holes) = match self.state.var_templates.get(&payload_var).cloned() {
            Some(t) => (Some(t.text), t.holes),
            None => (None, Vec::new()),
        };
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
                let dst = self.alloc_clean(CONST_TOP_VAL, sp);
                self.emit_ts(TS_OP_SET, dst, 0, bits, sp);
                if (bits & TS_ALLOCATED) != 0 {
                    self.emit_ts(TS_OP_CLEAR, dst, 0, TS_FREED | TS_PTR_OFFSET, sp);
                    self.alloc_vars.push((dst, sp));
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
                    for v in [ptr_v, root] {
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
                if let (Some(rv), Some(feat)) =
                    (recv_var, const_arg_strs.first().and_then(|s| s.as_deref()))
                {
                    let fl = feat.to_ascii_lowercase();
                    let val_bool = arg_vars
                        .get(1)
                        .and_then(|v| self.state.const_bools.get(v).copied());
                    let val_str = const_arg_strs.get(1).and_then(|s| s.as_deref());
                    let ext_ent = fl.contains("external-general-entities")
                        || fl.contains("external-parameter-entities")
                        || fl.contains("support_dtd")
                        || fl.contains("is_supporting_external_entities");
                    let hardens = (fl.contains("disallow-doctype-decl") && val_bool == Some(true))
                        || (ext_ent && val_bool == Some(false))
                        || ((fl.contains("access_external_dtd")
                            || fl.contains("access_external_stylesheet")
                            || fl.contains("access_external_schema"))
                            && val_str == Some(""));
                    let re_enables = (fl.contains("disallow-doctype-decl")
                        && val_bool == Some(false))
                        || (ext_ent && val_bool == Some(true));
                    if hardens {
                        self.emit_ts(TS_OP_CLEAR, rv, 0, TS_XML_UNSAFE, sp);
                        if let Some(e) = self.state.ts_may_unsafe.get_mut(&rv) {
                            *e &= !TS_XML_UNSAFE;
                        }
                    } else if re_enables {
                        self.emit_ts(TS_OP_SET, rv, 0, TS_XML_UNSAFE, sp);
                        *self.state.ts_may_unsafe.entry(rv).or_insert(0) |= TS_XML_UNSAFE;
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

    fn try_lower_string_format(
        &mut self,
        full_low: &str,
        leaf_low: &str,
        recv_var: Option<u16>,
        arg_vars: &[u16],
        sp: (u32, u32),
    ) -> Option<u16> {
        let is_printf_fmt = matches!(
            full_low,
            "fmt.sprintf" | "string.format" | "sprintf" | "format!" | "format"
        ) && recv_var.is_none();
        if is_printf_fmt && let Some(&fmt_v) = arg_vars.first() {
            let dst = self.alloc_var();
            self.emit_copy(dst, fmt_v, sp);
            for &av in &arg_vars[1..] {
                self.emit_merge(MERGE_STR_CONCAT, dst, dst, av, sp);
            }
            if let Some(fmt_str) = self.state.const_strs.get(&fmt_v).cloned() {
                self.state.var_templates.insert(
                    dst,
                    build_printf_template(&fmt_str, &arg_vars[1..], &self.state.const_strs),
                );
            }
            return Some(dst);
        }
        if leaf_low == "format"
            && let Some(rv) = recv_var
        {
            let dst = self.alloc_var();
            self.emit_copy(dst, rv, sp);
            for &av in arg_vars {
                self.emit_merge(MERGE_STR_CONCAT, dst, dst, av, sp);
            }
            if let Some(fmt_str) = self.state.const_strs.get(&rv).cloned() {
                self.state.var_templates.insert(
                    dst,
                    build_printf_template(&fmt_str, arg_vars, &self.state.const_strs),
                );
            }
            return Some(dst);
        }
        if matches!(
            full_low,
            "os.path.join" | "path.join" | "filepath.join" | "path.combine" | "file.join"
        ) && !arg_vars.is_empty()
        {
            let dst = self.alloc_var();
            self.emit_copy(dst, arg_vars[0], sp);
            let mut tpl = self
                .state
                .var_templates
                .get(&arg_vars[0])
                .cloned()
                .unwrap_or_else(|| TemplateVal::from_var(arg_vars[0]));
            for &av in &arg_vars[1..] {
                self.emit_merge(MERGE_STR_CONCAT, dst, dst, av, sp);
                let seg = self
                    .state
                    .var_templates
                    .get(&av)
                    .cloned()
                    .unwrap_or_else(|| TemplateVal::from_var(av));
                tpl = tpl
                    .concat(&TemplateVal::from_literal("/".to_string()))
                    .concat(&seg);
            }
            self.state.var_templates.insert(dst, tpl);
            return Some(dst);
        }
        None
    }

    fn check_c_memory_and_format_calls(
        &mut self,
        leaf_low: &str,
        arg_vars: &[u16],
        const_arg_strs: &[Option<String>],
        sp: (u32, u32),
    ) {
        let fmt_idx = match leaf_low {
            "printf" | "vprintf" => Some(0),
            "fprintf" | "vfprintf" | "sprintf" | "vsprintf" | "syslog" => Some(1),
            "snprintf" | "vsnprintf" => Some(2),
            _ => None,
        };
        if let Some(idx) = fmt_idx
            && let Some(&fv) = arg_vars.get(idx)
            && const_arg_strs.get(idx).and_then(|s| s.as_ref()).is_none()
        {
            self.emit_sink_with_meta(25, ALL_INJECTION_HAZ, None, fv, sp);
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
                if let Some((var, lits)) = self.extract_eq_allowlist_chain(cond)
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
            HirExpr::Binary { op: BinOp::And, .. } if negated => Vec::new(),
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
                if ((*op == BinOp::In) ^ negated)
                    && let Some(target_v) = self.resolve_expr_var(left)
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
                op: BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge,
                left,
                right,
                ..
            } if !negated => [self.resolve_expr_var(left), self.resolve_expr_var(right)]
                .into_iter()
                .flatten()
                .map(|var| GuardAction::Sanitize {
                    var,
                    clear_hazards: HAZ_MEM_OOB,
                })
                .collect(),
            HirExpr::Call { callee, args, .. } if !negated => self.extract_call_guard(callee, args),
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
        if let HirExpr::Call { callee, args, .. } = left {
            let (full, leaf, _) = decompose_callee(callee);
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
                let req_sep = leaf_low != "is_relative_to";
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

        Vec::new()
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
                        self.emit_merge(0, var, var, bv, sp);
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

    fn extract_eq_allowlist_chain(&self, expr: &HirExpr) -> Option<(u16, Vec<String>)> {
        match expr {
            HirExpr::Binary {
                op: BinOp::Eq,
                left,
                right,
                ..
            } => {
                let (v, s) = self.extract_single_eq_str(left, right)?;
                Some((v, vec![s]))
            }
            HirExpr::Binary {
                op: BinOp::Or,
                left,
                right,
                ..
            } => {
                let (v1, mut l1) = self.extract_eq_allowlist_chain(left)?;
                let (v2, l2) = self.extract_eq_allowlist_chain(right)?;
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
        _ => None,
    }
}

fn decompose_callee(callee: &HirExpr) -> (String, String, Option<&HirExpr>) {
    match callee {
        HirExpr::Ident { name, .. } => {
            let leaf = name
                .rsplit(['.', ':', '>'])
                .next()
                .unwrap_or(name)
                .to_string();
            (name.clone(), leaf, None)
        }
        HirExpr::Field { base, field, .. } => {
            let full = expr_dotted_path(callee).unwrap_or_else(|| field.clone());
            (full, field.clone(), Some(base.as_ref()))
        }
        HirExpr::Raw { text, .. } => {
            let clean = text.trim().trim_start_matches('\\');
            let leaf = clean
                .rsplit(['.', ':', '>', '\\'])
                .next()
                .unwrap_or(clean)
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

fn build_printf_template(
    fmt: &str,
    arg_vars: &[u16],
    const_strs: &HashMap<u16, String>,
) -> TemplateVal {
    let mut out = TemplateVal::from_literal(String::new());
    let mut arg_idx = 0usize;
    let bytes = fmt.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'%' && i + 1 < bytes.len() {
            match bytes[i + 1] {
                b'%' => {
                    out.text.push('%');
                    i += 2;
                    continue;
                }
                b's' | b'v' | b'q' | b'r' => {
                    if let Some(&av) = arg_vars.get(arg_idx) {
                        if let Some(cs) = const_strs.get(&av) {
                            out.text.push_str(cs);
                        } else {
                            out = out.concat(&TemplateVal::from_var(av));
                        }
                        arg_idx += 1;
                    }
                    i += 2;
                    continue;
                }
                b'd' | b'i' | b'u' | b'f' | b'x' | b'X' => {
                    out.text.push('0');
                    arg_idx += 1;
                    i += 2;
                    continue;
                }
                _ => {}
            }
        }
        if bytes[i] == b'{' && i + 1 < bytes.len() && bytes[i + 1] == b'}' {
            if let Some(&av) = arg_vars.get(arg_idx) {
                if let Some(cs) = const_strs.get(&av) {
                    out.text.push_str(cs);
                } else {
                    out = out.concat(&TemplateVal::from_var(av));
                }
                arg_idx += 1;
            }
            i += 2;
            continue;
        }
        let ch = fmt[i..].chars().next().unwrap_or(' ');
        out.text.push(ch);
        i += ch.len_utf8();
    }
    out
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
