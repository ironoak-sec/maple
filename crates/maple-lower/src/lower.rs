//! Direct Ironoak CST to Maple Micro-IR (`MapleBlock[]` + `MapleInst[]`) lowerer.
//!
//! ## Micro-IR Instruction Operand Conventions
//!
//! Every emitted [`MapleInst`] follows the canonical `maple-abi` v1 encoding:
//! - `OP_NOP`: no-op.
//! - `OP_SOURCE`: `dst = var_id`, `imm = taint_mask`.
//! - `OP_COPY`: `dst = target_var`, `src1 = source_var`.
//! - `OP_MERGE`: `dst = target_var`, `src1 = lhs_var`, `src2 = rhs_var`.
//! - `OP_SANITIZE`: `dst = target_var`, `src1 = input_var`, `imm = clear_hazard_mask`.
//! - `OP_KILL`: `dst = target_var`, `imm = packed_lane1_const as u64`.
//! - `OP_CONST_BINOP`: `aux = BIN_*`, `dst = target_var`, `src1 = lhs_var`, `src2 = rhs_var`.
//! - `OP_BRANCH_CONST`: `src1 = cond_var` (block terminator; nonzero -> `succ_true`, zero -> `succ_false`).
//! - `OP_GUARD_SANITIZE`: `dst = var_id`, `src1 = var_id`, `imm = clear_hazard_mask`.
//! - `OP_STORE_KEY`: `dst = obj_var`, `src2 = val_var`, `aux = 1` (`src1 = 0`, `imm = fnv1a_56(key)`) or `aux = 0` (`src1 = key_var`, `imm = 0`).
//! - `OP_LOAD_KEY`: `dst = result_var`, `src1 = obj_var`, `aux = 1` (`src2 = 0`, `imm = fnv1a_56(key)`) or `aux = 0` (`src2 = key_var`, `imm = 0`).
//! - `OP_SINK`: `dst = rule_id as u16`, `src1 = arg_var`, `imm = hazard_mask`.
//! - `OP_ARG`: `aux = arg_index`, `src1 = arg_var`.
//! - `OP_CALL_SUMMARY`: `dst = ret_var`, `src1 = receiver_var` (or `u16::MAX`), `aux = num_args`, `imm = target_func_id` (initially `u32::MAX`).
//! - `OP_RETURN`: `src1 = ret_var`.
//! - `OP_STORE_FIELD_SUMMARY`: `dst = 0`, `src1 = receiver_var`, `src2 = rhs_var`, `imm = 0`.

use std::collections::{HashMap, HashSet};

use ironoak::{NodeRef, Tree};
use maple_abi::{
    ALL_INJECTION_HAZ, BIN_ADD, BIN_AND, BIN_DIV, BIN_EQ, BIN_GE, BIN_GT, BIN_LE, BIN_LT, BIN_MOD,
    BIN_MUL, BIN_NE, BIN_OR, BIN_SUB, BIN_XOR, CONST_TOP_VAL, HAZ_CMDI, HAZ_PATH, HAZ_REDIRECT,
    HAZ_SQLI, HAZ_SSRF, MAPLE_ARG_NONE, MAPLE_MAX_PARAMS, MAPLE_NO_BLOCK, MapleBlock, MapleInst,
    OP_ARG, OP_BRANCH_CONST, OP_CALL_SUMMARY, OP_CONST_BINOP, OP_COPY, OP_GUARD_SANITIZE, OP_KILL,
    OP_LOAD_KEY, OP_MERGE, OP_NOP, OP_RETURN, OP_SANITIZE, OP_SINK, OP_SOURCE,
    OP_STORE_FIELD_SUMMARY, OP_STORE_KEY, fnv1a_56, pack_const_int, pack_const_str, param_tag_bit,
};

use crate::catalog;

/// Sentinel injected into reconstructed sink templates wherever a dynamic/tainted value appears.
pub const TAINT_SENTINEL: &str = "__MAPLE_TAINT__";

// -----------------------------------------------------------------------------
// Public Output Types
// -----------------------------------------------------------------------------

/// A lowered source file containing imports, types, functions, and direct AST findings.
#[derive(Clone, Debug)]
pub struct LoweredFile {
    pub file_id: u32,
    pub path: String,
    pub language: &'static str,
    pub package_or_module: Option<String>,
    pub imports: Vec<FileImport>,
    pub classes: Vec<String>,
    pub functions: Vec<LoweredFunction>,
    pub direct_findings: Vec<DirectFinding>,
}

/// An extracted import / include / use / require statement.
#[derive(Clone, Debug)]
pub struct FileImport {
    pub module_path: String,
    /// Pairs of `(original_name, optional_local_alias)`.
    pub imported_names: Vec<(String, Option<String>)>,
    pub is_wildcard: bool,
    pub start_byte: u32,
    pub end_byte: u32,
}

/// One lowered function, method, or synthetic `<top_level>` module entry.
#[derive(Clone, Debug)]
pub struct LoweredFunction {
    pub func_id: u32,
    pub file_id: u32,
    pub name: String,
    pub qualified_name: String,
    pub class_name: Option<String>,
    pub start_byte: u32,
    pub end_byte: u32,
    pub param_names: Vec<String>,
    pub num_params: u32,
    pub num_vars: u32,
    pub is_entrypoint: bool,
    pub decorators: Vec<String>,
    pub blocks: Vec<MapleBlock>,
    pub insts: Vec<MapleInst>,
    /// Exact `(start_byte, end_byte)` in source for every instruction in `insts`.
    pub inst_spans: Vec<(u32, u32)>,
    /// Reconstructed sink templates for secondary assembly parsing (SQL/Bash/HTML).
    pub sink_templates: Vec<SinkTemplate>,
    /// Inter-procedural call sites awaiting resolution by `link_workspace`.
    pub call_sites: Vec<PendingCallSite>,
}

/// Captured string template at a SQL, Bash, or HTML sink for secondary parsing.
#[derive(Clone, Debug)]
pub struct SinkTemplate {
    pub inst_idx: u32,
    pub rule_id: u32,
    pub secondary_lang: &'static str,
    pub template: String,
    pub start_byte: u32,
    pub end_byte: u32,
}

/// Call site emitted with `OP_CALL_SUMMARY.imm = u32::MAX` pending cross-file linking.
#[derive(Clone, Debug)]
pub struct PendingCallSite {
    pub inst_idx: u32,
    pub callee_raw: String,
    pub receiver_name: Option<String>,
    pub method_name: String,
    pub receiver_var: Option<u16>,
    pub arg_vars: Vec<u16>,
    pub ret_var: u16,
    pub arg_param_map: [u8; MAPLE_MAX_PARAMS],
    pub arg_sanitize_mask: u64,
    pub ret_reaches_caller_ret: bool,
    pub start_byte: u32,
    pub end_byte: u32,
}

/// High-precision non-taint security finding detected directly during CST lowering.
#[derive(Clone, Debug)]
pub struct DirectFinding {
    pub rule_id: u32,
    pub file_id: u32,
    pub function_name: String,
    pub start_byte: u32,
    pub end_byte: u32,
    pub message: String,
    pub matched_text: String,
}

// -----------------------------------------------------------------------------
// Public Entrypoint
// -----------------------------------------------------------------------------

/// Directly lowers an Ironoak CST [`Tree`] into a [`LoweredFile`] of Maple Micro-IR CFGs.
pub fn lower_file(
    file_id: u32,
    path: impl Into<String>,
    language: &'static str,
    tree: &Tree<'_>,
) -> LoweredFile {
    let path = path.into();
    let source = tree.source();
    let root = tree.root();

    let mut file = LoweredFile {
        file_id,
        path,
        language,
        package_or_module: None,
        imports: Vec::new(),
        classes: Vec::new(),
        functions: Vec::new(),
        direct_findings: Vec::new(),
    };

    let mut route_handlers: HashSet<String> = HashSet::new();
    let mut top_builder = FnBuilder::new(
        source,
        language,
        file_id,
        "<top_level>".to_string(),
        "<top_level>".to_string(),
        None,
        (0, source.len() as u32),
        false,
        Vec::new(),
    );

    match language {
        "kotlin" => lower_flat_file(&mut file, &mut top_builder, root, FlatLang::Kotlin),
        "swift" => lower_flat_file(&mut file, &mut top_builder, root, FlatLang::Swift),
        "ruby" => lower_flat_file(&mut file, &mut top_builder, root, FlatLang::Ruby),
        _ => {
            let mut class_stack = Vec::new();
            walk_top_level(
                &mut file,
                &mut top_builder,
                &mut route_handlers,
                &mut class_stack,
                root,
                &[],
                0,
            );
        }
    }

    // Apply route handler inferences collected from `app.get("/...", handler)` / `http.HandleFunc`.
    if !route_handlers.is_empty() {
        for func in &mut file.functions {
            if !func.is_entrypoint
                && (route_handlers.contains(&func.name)
                    || route_handlers.contains(&func.qualified_name))
            {
                promote_to_entrypoint(func);
            }
        }
    }

    // Emit synthetic `<top_level>` function if top-level code produced any instructions.
    if top_builder.has_instructions() {
        let (top_fn, direct) = top_builder.finish(file.functions.len() as u32);
        file.direct_findings.extend(direct);
        file.functions.push(top_fn);
    } else {
        file.direct_findings.extend(top_builder.direct_findings);
    }

    // Assign local function indices cleanly.
    for (idx, func) in file.functions.iter_mut().enumerate() {
        func.func_id = idx as u32;
    }

    file
}

fn promote_to_entrypoint(func: &mut LoweredFunction) {
    func.is_entrypoint = true;
    for (idx, pname) in func.param_names.iter().enumerate() {
        if !catalog::is_framework_param(pname, "") && !catalog::is_request_handle_param(pname, "") {
            let bit = param_tag_bit(idx as u8);
            for inst in &mut func.insts {
                if inst.op == OP_SOURCE && (inst.imm & bit) != 0 {
                    inst.imm |= maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ;
                }
            }
        }
    }
}

// -----------------------------------------------------------------------------
// Function CFG Builder (`FnBuilder`)
// -----------------------------------------------------------------------------

struct GuardSpec {
    var_id: u16,
    clear_mask: u64,
    on_true: bool,
}

struct FnBuilder<'s> {
    source: &'s str,
    language: &'static str,
    file_id: u32,
    name: String,
    qualified_name: String,
    class_name: Option<String>,
    fn_span: (u32, u32),
    is_entrypoint: bool,
    decorators: Vec<String>,
    param_names: Vec<String>,
    blocks: Vec<MapleBlock>,
    block_insts: Vec<Vec<(MapleInst, (u32, u32))>>,
    terminated: Vec<bool>,
    cur_block: u32,
    var_ids: HashMap<String, u16>,
    var_param_origin: HashMap<u16, u8>,
    var_sanitize_mask: HashMap<u16, u64>,
    var_const_str: HashMap<u16, String>,
    var_template_str: HashMap<u16, String>,
    var_from_call: HashMap<u16, usize>,
    next_var: u16,
    sink_templates: Vec<SinkTemplate>,
    call_sites: Vec<PendingCallSite>,
    direct_findings: Vec<DirectFinding>,
    template_locs: Vec<(usize, u32, usize)>,
    call_locs: Vec<(usize, u32, usize)>,
}

/// Maximum valid SSA/local variable ID, capped strictly below `u16::MAX - 1` so `var_id < num_vars`
/// always holds and `u16::MAX` remains reserved as the "no receiver" sentinel.
const MAX_VAR_ID: u16 = 65_530;

impl<'s> FnBuilder<'s> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        source: &'s str,
        language: &'static str,
        file_id: u32,
        name: String,
        qualified_name: String,
        class_name: Option<String>,
        fn_span: (u32, u32),
        is_entrypoint: bool,
        decorators: Vec<String>,
    ) -> Self {
        Self {
            source,
            language,
            file_id,
            name,
            qualified_name,
            class_name,
            fn_span,
            is_entrypoint,
            decorators,
            param_names: Vec::new(),
            blocks: vec![MapleBlock::default()],
            block_insts: vec![Vec::new()],
            terminated: vec![false],
            cur_block: 0,
            var_ids: HashMap::new(),
            var_param_origin: HashMap::new(),
            var_sanitize_mask: HashMap::new(),
            var_const_str: HashMap::new(),
            var_template_str: HashMap::new(),
            var_from_call: HashMap::new(),
            next_var: 0,
            sink_templates: Vec::new(),
            call_sites: Vec::new(),
            direct_findings: Vec::new(),
            template_locs: Vec::new(),
            call_locs: Vec::new(),
        }
    }

    fn has_instructions(&self) -> bool {
        self.block_insts.iter().any(|v| !v.is_empty())
    }

    fn new_block(&mut self) -> u32 {
        let id = self.blocks.len() as u32;
        self.blocks.push(MapleBlock::default());
        self.block_insts.push(Vec::new());
        self.terminated.push(false);
        id
    }

    fn switch_to(&mut self, block: u32) {
        self.cur_block = block;
    }

    fn is_cur_terminated(&self) -> bool {
        self.terminated
            .get(self.cur_block as usize)
            .copied()
            .unwrap_or(false)
    }

    fn mark_terminated(&mut self) {
        if let Some(t) = self.terminated.get_mut(self.cur_block as usize) {
            *t = true;
        }
    }

    fn connect_fallthrough(&mut self, from: u32, to: u32) {
        if !self.terminated[from as usize] {
            let blk = &mut self.blocks[from as usize];
            if blk.succ_true == MAPLE_NO_BLOCK {
                blk.succ_true = to;
            }
        }
    }

    fn set_branch_edges(&mut self, from: u32, succ_true: u32, succ_false: u32) {
        let blk = &mut self.blocks[from as usize];
        blk.succ_true = succ_true;
        blk.succ_false = succ_false;
    }

    fn alloc_tmp(&mut self) -> u16 {
        let id = self.next_var.min(MAX_VAR_ID);
        if self.next_var <= MAX_VAR_ID {
            self.next_var += 1;
        }
        id
    }

    fn get_or_alloc_var(&mut self, name: &str) -> u16 {
        let norm = normalize_var_name(self.language, name);
        if let Some(&id) = self.var_ids.get(&norm) {
            id
        } else {
            let id = self.alloc_tmp();
            self.var_ids.insert(norm, id);
            id
        }
    }

    fn emit(&mut self, inst: MapleInst, span: (u32, u32)) -> (u32, usize) {
        let blk = self.cur_block;
        let list = &mut self.block_insts[blk as usize];
        let local_idx = list.len();
        list.push((inst, span));
        (blk, local_idx)
    }

    fn emit_const_int(&mut self, val: i64, span: (u32, u32)) -> u16 {
        let dst = self.alloc_tmp();
        self.emit(
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: pack_const_int(val) as u64,
            },
            span,
        );
        dst
    }

    fn emit_const_str(&mut self, val: &str, span: (u32, u32)) -> u16 {
        let dst = self.alloc_tmp();
        let hash = fnv1a_56(val.as_bytes());
        self.emit(
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: pack_const_str(hash) as u64,
            },
            span,
        );
        self.var_const_str.insert(dst, val.to_string());
        self.var_template_str.insert(dst, val.to_string());
        if let Some(m) = catalog::check_secret_literal_value(val) {
            self.push_direct(m.rule_id, span, m.message, val);
        }
        dst
    }

    fn emit_unknown_clean(&mut self, span: (u32, u32)) -> u16 {
        let dst = self.alloc_tmp();
        self.emit(
            MapleInst {
                op: OP_KILL,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: CONST_TOP_VAL as u64,
            },
            span,
        );
        dst
    }

    fn emit_copy_metadata(&mut self, dst: u16, src: u16) {
        if let Some(&p) = self.var_param_origin.get(&src) {
            self.var_param_origin.insert(dst, p);
        } else {
            self.var_param_origin.remove(&dst);
        }
        if let Some(&m) = self.var_sanitize_mask.get(&src) {
            self.var_sanitize_mask.insert(dst, m);
        } else {
            self.var_sanitize_mask.remove(&dst);
        }
        if let Some(s) = self.var_const_str.get(&src).cloned() {
            self.var_const_str.insert(dst, s);
        } else {
            self.var_const_str.remove(&dst);
        }
        if let Some(t) = self.var_template_str.get(&src).cloned() {
            self.var_template_str.insert(dst, t);
        } else {
            self.var_template_str.remove(&dst);
        }
        if let Some(&cs) = self.var_from_call.get(&src) {
            self.var_from_call.insert(dst, cs);
        } else {
            self.var_from_call.remove(&dst);
        }
    }

    fn emit_merge_metadata(&mut self, dst: u16, lhs: u16, rhs: u16) {
        if let Some(&p) = self
            .var_param_origin
            .get(&lhs)
            .or_else(|| self.var_param_origin.get(&rhs))
        {
            self.var_param_origin.insert(dst, p);
        }
        self.var_const_str.remove(&dst);
        let lhs_tpl = self
            .var_template_str
            .get(&lhs)
            .cloned()
            .unwrap_or_else(|| TAINT_SENTINEL.to_string());
        let rhs_tpl = self
            .var_template_str
            .get(&rhs)
            .cloned()
            .unwrap_or_else(|| TAINT_SENTINEL.to_string());
        self.var_template_str
            .insert(dst, format!("{lhs_tpl}{rhs_tpl}"));
    }

    fn seed_params(&mut self, params: &[(String, String)], has_route_decorator: bool) {
        let mut p_idx: u8 = 0;
        for (pname, ptype) in params {
            let norm = normalize_var_name(self.language, pname);
            if norm.is_empty() {
                continue;
            }
            // Receiver pseudo-parameters (`self`, `cls`, `this`) are allocated as clean local
            // variables and do NOT consume a `param_tag_bit` slot so `obj.method(x)` (`OP_ARG aux=0`)
            // aligns 1:1 with the callee's `param_tag_bit(0)`.
            if matches!(norm.as_str(), "self" | "cls" | "this") {
                let _ = self.get_or_alloc_var(&norm);
                continue;
            }
            self.param_names.push(norm.clone());
            let v = self.get_or_alloc_var(&norm);
            let cur_p = p_idx;
            p_idx = p_idx.saturating_add(1);
            if (cur_p as usize) < MAPLE_MAX_PARAMS {
                self.var_param_origin.insert(v, cur_p);
            }
            let tag_bit = param_tag_bit(cur_p);
            let mask = if self.is_entrypoint {
                let entry_taint = catalog::entrypoint_param_taint(
                    self.language,
                    &self.name,
                    &norm,
                    ptype,
                    has_route_decorator,
                );
                tag_bit | entry_taint
            } else if tag_bit != 0 {
                // Non-entrypoint helper params carry symbolic hazards + param tag bit (without
                // `ALL_SOURCE_BITS`) so Pass 1 extracts non-zero `param_to_ret` / `param_to_sink` /
                // `param_to_receiver` summaries while Pass 3 distinguishes true attacker-sourced hits.
                ALL_INJECTION_HAZ | tag_bit
            } else {
                0
            };
            if mask != 0 {
                self.emit(
                    MapleInst {
                        op: OP_SOURCE,
                        aux: 0,
                        dst: v,
                        src1: 0,
                        src2: 0,
                        imm: mask,
                    },
                    self.fn_span,
                );
            }
        }
    }

    fn push_direct(&mut self, rule_id: u32, span: (u32, u32), message: String, matched: &str) {
        let already = self
            .direct_findings
            .iter()
            .any(|f| f.rule_id == rule_id && f.start_byte == span.0 && f.end_byte == span.1);
        if !already {
            self.direct_findings.push(DirectFinding {
                rule_id,
                file_id: self.file_id,
                function_name: self.qualified_name.clone(),
                start_byte: span.0,
                end_byte: span.1,
                message,
                matched_text: truncate_text(matched, 160),
            });
        }
    }

    fn finish(mut self, func_id: u32) -> (LoweredFunction, Vec<DirectFinding>) {
        let mut block_offsets = Vec::with_capacity(self.blocks.len());
        let mut insts = Vec::new();
        let mut inst_spans = Vec::new();

        for (b_idx, b_insts) in self.block_insts.into_iter().enumerate() {
            let start = insts.len() as u32;
            block_offsets.push(start as usize);
            let len = b_insts.len() as u32;
            self.blocks[b_idx].inst_start = start;
            self.blocks[b_idx].inst_len = len;
            for (inst, span) in b_insts {
                insts.push(inst);
                inst_spans.push(span);
            }
        }

        for (tpl_idx, blk, local_off) in self.template_locs {
            if let Some(&base) = block_offsets.get(blk as usize) {
                self.sink_templates[tpl_idx].inst_idx = (base + local_off) as u32;
            }
        }
        for (cs_idx, blk, local_off) in self.call_locs {
            if let Some(&base) = block_offsets.get(blk as usize) {
                self.call_sites[cs_idx].inst_idx = (base + local_off) as u32;
            }
        }

        let num_vars = (self.next_var as u32).max(1);
        let num_params = self.param_names.len() as u32;

        let func = LoweredFunction {
            func_id,
            file_id: self.file_id,
            name: self.name,
            qualified_name: self.qualified_name,
            class_name: self.class_name,
            start_byte: self.fn_span.0,
            end_byte: self.fn_span.1,
            param_names: self.param_names,
            num_params,
            num_vars,
            is_entrypoint: self.is_entrypoint,
            decorators: self.decorators,
            blocks: self.blocks,
            insts,
            inst_spans,
            sink_templates: self.sink_templates,
            call_sites: self.call_sites,
        };
        (func, self.direct_findings)
    }
}

// -----------------------------------------------------------------------------
// Top-Level Structural CST Walker (Python, Java, C#, TS/JS, Go, Rust, PHP, C/C++, Bash)
// -----------------------------------------------------------------------------

fn walk_top_level<'t, 'g>(
    file: &mut LoweredFile,
    top: &mut FnBuilder<'_>,
    route_handlers: &mut HashSet<String>,
    class_stack: &mut Vec<String>,
    node: NodeRef<'t, 'g>,
    pending_decs: &[String],
    depth: u32,
) {
    if depth > 256 {
        return;
    }
    let kind = node.kind();
    if is_list_spine(kind) {
        for child in flatten_spine(node) {
            walk_top_level(
                file,
                top,
                route_handlers,
                class_stack,
                child,
                &[],
                depth + 1,
            );
        }
        return;
    }

    let text = node_text(node);

    // Package / Namespace declarations
    if matches!(
        kind,
        "package_declaration" | "package_clause" | "namespace_declaration" | "namespace_definition"
    ) {
        extract_package_or_namespace(file, node);
        if matches!(kind, "namespace_declaration" | "namespace_definition") {
            for child in node.children() {
                walk_top_level(
                    file,
                    top,
                    route_handlers,
                    class_stack,
                    child,
                    &[],
                    depth + 1,
                );
            }
        }
        return;
    }

    // Imports / Includes / Uses
    if matches!(
        kind,
        "import_declaration"
            | "import_spec"
            | "using_directive"
            | "use_item"
            | "preproc_include"
            | "preprocessor_include"
    ) {
        extract_import_node(file, node);
        return;
    }
    if kind == "simple_statement" && file.language == "python" {
        let trimmed = text.trim();
        if trimmed.starts_with("import ") || trimmed.starts_with("from ") {
            extract_python_import(file, node);
            return;
        }
    }

    // Decorators / Attributes / Modifiers wrapping declarations
    if matches!(
        kind,
        "decorated_definition"
            | "item"
            | "type_declaration"
            | "class_member"
            | "member_declaration"
    ) {
        let decs = extract_decorators_from_wrapper(node);
        let merged_decs = if decs.is_empty() {
            pending_decs.to_vec()
        } else {
            let mut m = pending_decs.to_vec();
            m.extend(decs);
            m
        };
        // TS `class_member` with `runtime_parameters` IS a method directly!
        if kind == "class_member"
            && matches!(file.language, "typescript" | "javascript")
            && find_first(node, |n| n.kind() == "runtime_parameters").is_some()
        {
            lower_function_node(file, route_handlers, class_stack, node, &merged_decs);
            return;
        }
        for child in node.children() {
            if !child.kind().contains("decorator")
                && child.kind() != "outer_attributes"
                && !child.kind().contains("modifier")
            {
                walk_top_level(
                    file,
                    top,
                    route_handlers,
                    class_stack,
                    child,
                    &merged_decs,
                    depth + 1,
                );
            }
        }
        return;
    }

    // Type / Class / Struct / Impl scopes
    if matches!(
        kind,
        "class_definition"
            | "class_declaration"
            | "class_expression"
            | "interface_declaration"
            | "struct_declaration"
            | "record_declaration"
            | "type_declaration_bare"
            | "struct_specifier"
            | "class_specifier"
            | "impl_item"
            | "trait_declaration"
    ) && let Some(cname) = extract_type_name(file.language, node)
    {
        if !file.classes.contains(&cname) {
            file.classes.push(cname.clone());
        }
        class_stack.push(cname);
        for child in node.children() {
            walk_top_level(
                file,
                top,
                route_handlers,
                class_stack,
                child,
                &[],
                depth + 1,
            );
        }
        class_stack.pop();
        return;
    }

    // Functions / Methods
    if is_function_node(file.language, node) {
        lower_function_node(file, route_handlers, class_stack, node, pending_decs);
        return;
    }

    // CommonJS `const db = require("./db")` / `const { run } = require("./db")`
    if matches!(file.language, "typescript" | "javascript")
        && kind == "variable_declarator"
        && text.contains("require(")
    {
        extract_commonjs_require(file, node);
    }

    // Top-level statements lowered into `<top_level>`!
    if is_executable_statement_kind(file.language, kind) || is_php_echo_node(node) {
        scan_route_registration(node, route_handlers);
        lower_stmt(top, node, 0);
        return;
    }

    for child in node.children() {
        walk_top_level(
            file,
            top,
            route_handlers,
            class_stack,
            child,
            pending_decs,
            depth + 1,
        );
    }
}

fn is_function_node(language: &str, node: NodeRef<'_, '_>) -> bool {
    match node.kind() {
        "function_definition"
        | "async_function_definition"
        | "function_declaration"
        | "method_declaration"
        | "constructor_declaration"
        | "function_item"
        | "block_function_item"
        | "trait_method"
        | "const_function" => true,
        "function_expression" if matches!(language, "typescript" | "javascript") => {
            find_first(node, |n| n.kind() == "identifier_token").is_some()
        }
        _ => false,
    }
}

fn is_executable_statement_kind(language: &str, kind: &str) -> bool {
    match kind {
        "if_statement"
        | "if_expression"
        | "matched_if_statement"
        | "unmatched_if_statement"
        | "selection_statement"
        | "switch_statement"
        | "match_expression"
        | "while_statement"
        | "while_expression"
        | "for_statement"
        | "for_expression"
        | "unmatched_for_statement"
        | "foreach_statement"
        | "iteration_statement"
        | "do_statement"
        | "loop_expression"
        | "return_statement"
        | "return_stmt"
        | "assignment"
        | "annotated_assignment"
        | "augmented_assignment"
        | "assignment_expression"
        | "assigned_operand"
        | "statement_assignment"
        | "statement_assignment_expression"
        | "short_var_declaration"
        | "assignment_statement"
        | "variable_declarator"
        | "var_decl"
        | "let_statement"
        | "init_declarator"
        | "variable_assignment"
        | "call_expression"
        | "statement_call_expression"
        | "echo_statement"
        | "short_echo_statement"
        | "simple_command" => true,
        "postfix"
        | "stmt_postfix"
        | "call_postfix"
        | "soft_stmt_postfix"
        | "postfix_expression"
        | "expr_postfix"
        | "s_postfix"
        | "s_nq_postfix"
        | "statement_postfix_expression" => {
            let _ = language;
            true
        }
        _ => false,
    }
}

fn lower_function_node<'t, 'g>(
    file: &mut LoweredFile,
    route_handlers: &mut HashSet<String>,
    class_stack: &[String],
    node: NodeRef<'t, 'g>,
    decorators: &[String],
) {
    let Some((name, params, body_opt)) = extract_function_parts(file.language, node) else {
        return;
    };
    let class_name = class_stack.last().cloned();
    let qualified_name = match &class_name {
        Some(c) => format!("{c}.{name}"),
        None => name.clone(),
    };
    let mut all_decorators = decorators.to_vec();
    for d in extract_decorators_from_wrapper(node) {
        if !all_decorators.contains(&d) {
            all_decorators.push(d);
        }
    }
    let has_route_dec = all_decorators
        .iter()
        .any(|d| catalog::is_entrypoint_decorator(d));
    let is_entry = catalog::is_entrypoint_signature(file.language, &name, &params, &all_decorators);

    let span = node_span(node);
    let mut fb = FnBuilder::new(
        file.language_source_placeholder(),
        file.language,
        file.file_id,
        name,
        qualified_name,
        class_name,
        span,
        is_entry,
        all_decorators,
    );
    // Re-bind source slice accurately from node's underlying tree? We don't need full source inside FnBuilder except for slicing if we use `node_text`.
    fb.source = "";
    fb.seed_params(&params, has_route_dec);

    if let Some(body) = body_opt {
        scan_route_registration(body, route_handlers);
        lower_stmt(&mut fb, body, 0);
    }

    let (func, direct) = fb.finish(file.functions.len() as u32);
    file.direct_findings.extend(direct);
    file.functions.push(func);
}

impl LoweredFile {
    fn language_source_placeholder(&self) -> &'static str {
        ""
    }
}

// -----------------------------------------------------------------------------
// Function Signature, Decorator, Class, and Import Extraction Helpers
// -----------------------------------------------------------------------------

fn extract_decorators_from_wrapper(node: NodeRef<'_, '_>) -> Vec<String> {
    let mut out = Vec::new();
    for child in node.children() {
        let ck = child.kind();
        if ck.contains("decorator") || ck.contains("annotation") || ck.contains("modifier") {
            let txt = node_text(child);
            for line in txt.lines() {
                let t = line.trim();
                if t.starts_with('@') || t.starts_with('[') {
                    out.push(t.to_string());
                }
            }
        } else if ck == "outer_attributes" {
            let txt = node_text(child).trim();
            if txt.starts_with("#[") {
                out.push(txt.to_string());
            }
        }
    }
    out
}

fn extract_type_name(language: &str, node: NodeRef<'_, '_>) -> Option<String> {
    if node.kind() == "impl_item" {
        // `impl Foo { ... }` or `impl Trait for Foo { ... }`
        let txt = node_text(node);
        let head = txt.split('{').next().unwrap_or(txt).trim();
        let after_for = head.rsplit(" for ").next().unwrap_or(head);
        let cleaned = after_for
            .trim()
            .trim_start_matches("impl")
            .trim()
            .split('<')
            .next()
            .unwrap_or("")
            .trim();
        let leaf = cleaned.rsplit("::").next().unwrap_or(cleaned).trim();
        return (!leaf.is_empty()).then(|| leaf.to_string());
    }
    if matches!(language, "c" | "cpp") && !node_text(node).contains('{') {
        return None;
    }
    let name_node = child_of_kind(node, "name")
        .and_then(|n| find_first(n, is_ident_node))
        .or_else(|| child_of_kind(node, "identifier").and_then(|n| find_first(n, is_ident_node)))
        .or_else(|| find_first(node, is_ident_node))?;
    let name = node_text(name_node).trim();
    (!name.is_empty()).then(|| name.to_string())
}

type FunctionParts<'t, 'g> = (String, Vec<(String, String)>, Option<NodeRef<'t, 'g>>);

fn extract_function_parts<'t, 'g>(
    language: &str,
    node: NodeRef<'t, 'g>,
) -> Option<FunctionParts<'t, 'g>> {
    match language {
        "python" => {
            let name_node = child_of_kind(node, "name")
                .and_then(|n| find_first(n, |c| c.kind() == "identifier"))
                .or_else(|| find_first(node, |c| c.kind() == "identifier"))?;
            let name = node_text(name_node).trim().to_string();
            let mut params = Vec::new();
            if let Some(pnode) = find_first(node, |n| n.kind() == "parameters") {
                let mut stack = vec![pnode];
                while let Some(cur) = stack.pop() {
                    let k = cur.kind();
                    if k.ends_with("parameter")
                        || k == "typed_parameter"
                        || k == "default_parameter"
                    {
                        if let Some(id) = find_first(cur, |n| n.kind() == "identifier") {
                            let pn = node_text(id).trim().to_string();
                            let pt = node_text(cur).trim().to_string();
                            if !params.iter().any(|(n, _)| n == &pn) {
                                params.push((pn, pt));
                            }
                        }
                        continue;
                    }
                    push_children_rev(&mut stack, cur);
                }
            }
            let body = find_first(node, |n| n.kind() == "suite");
            Some((name, params, body))
        }
        "typescript" | "javascript" => {
            let name_node = find_first(node, |n| n.kind() == "identifier_token")?;
            let name = node_text(name_node).trim().to_string();
            let mut params = Vec::new();
            if let Some(pnode) = find_first(node, |n| n.kind() == "runtime_parameters") {
                let mut stack = vec![pnode];
                while let Some(cur) = stack.pop() {
                    if cur.kind() == "parameter" {
                        if let Some(id) = find_first(cur, |n| n.kind() == "identifier_token") {
                            let pn = node_text(id).trim().to_string();
                            let pt = node_text(cur).trim().to_string();
                            params.push((pn, pt));
                        }
                        continue;
                    }
                    push_children_rev(&mut stack, cur);
                }
            }
            let body = find_first(node, |n| n.kind() == "statement_block");
            Some((name, params, body))
        }
        "java" | "csharp" => {
            let params_node = find_first(node, |n| n.kind() == "parameters");
            let params_start = params_node
                .or_else(|| find_first(node, |n| node_text(n).trim() == "("))
                .or_else(|| {
                    find_first(node, |n| {
                        matches!(n.kind(), "block" | "method_body" | "member_body")
                    })
                })
                .map_or(usize::MAX, |p| p.byte_range().start);
            let mut name_node = None;
            let mut stack = vec![node];
            while let Some(cur) = stack.pop() {
                if cur.byte_range().start >= params_start {
                    continue;
                }
                if cur.kind() == "identifier" {
                    name_node = Some(cur);
                } else {
                    push_children_rev(&mut stack, cur);
                }
            }
            let name = node_text(name_node?).trim().to_string();
            let mut params = Vec::new();
            if let Some(pnode) = params_node {
                let mut pstack = vec![pnode];
                while let Some(cur) = pstack.pop() {
                    if cur.kind() == "parameter" {
                        let ids = collect_identifiers_vec(cur);
                        if let Some(pn) = ids.last().cloned() {
                            params.push((pn, node_text(cur).trim().to_string()));
                        }
                        continue;
                    }
                    push_children_rev(&mut pstack, cur);
                }
            }
            let body = find_first(node, |n| {
                matches!(n.kind(), "block" | "method_body" | "member_body")
            });
            Some((name, params, body))
        }
        "go" => {
            let name_node = child_of_kind(node, "identifier")?;
            let name = node_text(name_node).trim().to_string();
            let mut params = Vec::new();
            if let Some(plist) = child_of_kind(node, "parameter_list") {
                let mut stack = vec![plist];
                while let Some(cur) = stack.pop() {
                    if cur.kind() == "parameter_declaration" {
                        let pt = node_text(cur).trim().to_string();
                        for ch in cur.children() {
                            if ch.kind() == "identifier" {
                                params.push((node_text(ch).trim().to_string(), pt.clone()));
                            }
                        }
                        continue;
                    }
                    push_children_rev(&mut stack, cur);
                }
            }
            let body = child_of_kind(node, "block");
            Some((name, params, body))
        }
        "rust" => {
            let name_node = node
                .children()
                .find(|c| matches!(c.kind(), "identifier" | "ident"))
                .or_else(|| find_first(node, |n| matches!(n.kind(), "identifier" | "ident")))?;
            let name = node_text(name_node).trim().to_string();
            let mut params = Vec::new();
            if let Some(pnode) = find_first(node, |n| {
                matches!(n.kind(), "parameters" | "function_parameters")
            }) {
                let mut stack = vec![pnode];
                while let Some(cur) = stack.pop() {
                    if matches!(cur.kind(), "parameter" | "self_parameter" | "param") {
                        let pt = node_text(cur).trim().to_string();
                        if let Some(id) = find_first(cur, |n| {
                            matches!(n.kind(), "identifier" | "ident" | "keyword_self")
                        }) {
                            let pn = node_text(id).trim().to_string();
                            params.push((pn, pt));
                        }
                        continue;
                    }
                    push_children_rev(&mut stack, cur);
                }
            }
            let body = find_first(node, |n| matches!(n.kind(), "block" | "block_expression"));
            Some((name, params, body))
        }
        "php" | "php_only" => {
            let name_node = find_first(node, |n| n.kind() == "identifier")?;
            let name = node_text(name_node).trim().to_string();
            let mut params = Vec::new();
            if let Some(pnode) = find_first(node, |n| n.kind() == "parameters") {
                let mut stack = vec![pnode];
                while let Some(cur) = stack.pop() {
                    if matches!(cur.kind(), "parameter_variable" | "variable_name") {
                        let pn = node_text(cur).trim().trim_start_matches('$').to_string();
                        params.push((pn, String::new()));
                        continue;
                    }
                    push_children_rev(&mut stack, cur);
                }
            }
            let body = find_first(node, |n| n.kind() == "block");
            Some((name, params, body))
        }
        "c" | "cpp" => {
            let decl = find_first(node, |n| n.kind() == "function_declarator").unwrap_or(node);
            let name_node = find_first(decl, |n| n.kind() == "identifier")?;
            let name = node_text(name_node).trim().to_string();
            let mut params = Vec::new();
            if let Some(plist) = find_first(decl, |n| n.kind() == "parameter_list") {
                let mut stack = vec![plist];
                while let Some(cur) = stack.pop() {
                    if matches!(cur.kind(), "parameter_declaration" | "formal_parameter") {
                        let ids = collect_identifiers_vec(cur);
                        if let Some(pn) = ids.last().cloned()
                            && pn != "void"
                        {
                            params.push((pn, node_text(cur).trim().to_string()));
                        }
                        continue;
                    }
                    push_children_rev(&mut stack, cur);
                }
            }
            let body = find_first(node, |n| n.kind() == "compound_statement");
            Some((name, params, body))
        }
        "bash" => {
            let raw = node_text(node);
            let head = raw.split('(').next().unwrap_or(raw).trim();
            let name = head
                .strip_prefix("function")
                .unwrap_or(head)
                .trim()
                .to_string();
            if name.is_empty() {
                return None;
            }
            let body = find_first(node, |n| matches!(n.kind(), "brace_group" | "block"));
            Some((name, Vec::new(), body))
        }
        _ => None,
    }
}

fn extract_package_or_namespace(file: &mut LoweredFile, node: NodeRef<'_, '_>) {
    let raw = node_text(node).trim();
    let cleaned = raw
        .strip_prefix("package ")
        .or_else(|| raw.strip_prefix("namespace "))
        .unwrap_or(raw)
        .split([';', '{', '\n'])
        .next()
        .unwrap_or("")
        .trim();
    if !cleaned.is_empty() {
        file.package_or_module = Some(cleaned.to_string());
    }
}

fn extract_python_import(file: &mut LoweredFile, node: NodeRef<'_, '_>) {
    let raw = node_text(node).trim();
    let span = node_span(node);
    if let Some(rest) = raw.strip_prefix("from ") {
        if let Some((mod_part, names_part)) = rest.split_once(" import ") {
            let module_path = mod_part.trim().to_string();
            let inner = names_part
                .trim()
                .trim_start_matches('(')
                .trim_end_matches(')');
            let mut imported_names = Vec::new();
            let mut is_wildcard = false;
            for part in inner.split(',') {
                let p = part.trim();
                if p.is_empty() {
                    continue;
                }
                if p == "*" {
                    is_wildcard = true;
                } else if let Some((n, a)) = p.split_once(" as ") {
                    imported_names.push((n.trim().to_string(), Some(a.trim().to_string())));
                } else {
                    imported_names.push((p.to_string(), None));
                }
            }
            file.imports.push(FileImport {
                module_path,
                imported_names,
                is_wildcard,
                start_byte: span.0,
                end_byte: span.1,
            });
        }
    } else if let Some(rest) = raw.strip_prefix("import ") {
        for part in rest.split(',') {
            let p = part.trim();
            if p.is_empty() {
                continue;
            }
            let (module_path, alias) = match p.split_once(" as ") {
                Some((m, a)) => (m.trim().to_string(), Some(a.trim().to_string())),
                None => (p.to_string(), None),
            };
            let leaf = module_path
                .rsplit('.')
                .next()
                .unwrap_or(&module_path)
                .to_string();
            file.imports.push(FileImport {
                module_path,
                imported_names: vec![(leaf, alias)],
                is_wildcard: false,
                start_byte: span.0,
                end_byte: span.1,
            });
        }
    }
}

fn extract_import_node(file: &mut LoweredFile, node: NodeRef<'_, '_>) {
    let raw = node_text(node).trim();
    let span = node_span(node);
    match file.language {
        "typescript" | "javascript" => {
            let module_path = find_first(node, |n| n.kind() == "string")
                .map(|s| unquote_string(node_text(s)))
                .unwrap_or_default();
            if module_path.is_empty() {
                return;
            }
            let mut imported_names = Vec::new();
            let mut is_wildcard = false;
            // Named imports `{ a, b as c }`
            let mut stack = vec![node];
            while let Some(cur) = stack.pop() {
                if cur.kind() == "import_name" {
                    let t = node_text(cur).trim();
                    if let Some((n, a)) = t.split_once(" as ") {
                        imported_names.push((n.trim().to_string(), Some(a.trim().to_string())));
                    } else if !t.is_empty() {
                        imported_names.push((t.to_string(), None));
                    }
                    continue;
                }
                push_children_rev(&mut stack, cur);
            }
            // Namespace import `import * as ns from '...'`
            if let Some(after_star) = raw.split("* as ").nth(1) {
                let alias = after_star.split_whitespace().next().unwrap_or("").trim();
                if !alias.is_empty() {
                    is_wildcard = true;
                    imported_names.push(("*".to_string(), Some(alias.to_string())));
                }
            }
            // Default import `import foo from '...'`
            if imported_names.is_empty()
                && let Some(rest) = raw.strip_prefix("import ")
            {
                let first = rest
                    .split_whitespace()
                    .next()
                    .unwrap_or("")
                    .trim_end_matches(',');
                if !first.is_empty()
                    && !first.starts_with('{')
                    && !first.starts_with('*')
                    && !first.starts_with('\'')
                    && !first.starts_with('"')
                {
                    imported_names.push((first.to_string(), None));
                }
            }
            file.imports.push(FileImport {
                module_path,
                imported_names,
                is_wildcard,
                start_byte: span.0,
                end_byte: span.1,
            });
        }
        "go" => {
            if let Some(str_node) = find_first(node, |n| n.kind() == "string") {
                let module_path = unquote_string(node_text(str_node));
                let alias =
                    child_of_kind(node, "identifier").map(|n| node_text(n).trim().to_string());
                let is_wildcard = raw.starts_with('.');
                let leaf = module_path
                    .rsplit('/')
                    .next()
                    .unwrap_or(&module_path)
                    .to_string();
                file.imports.push(FileImport {
                    module_path,
                    imported_names: vec![(leaf, alias)],
                    is_wildcard,
                    start_byte: span.0,
                    end_byte: span.1,
                });
            }
        }
        "rust" => {
            let cleaned = raw
                .trim_start_matches("pub(crate)")
                .trim_start_matches("pub(super)")
                .trim_start_matches("pub")
                .trim()
                .trim_start_matches("use")
                .trim()
                .trim_end_matches(';')
                .trim();
            if cleaned.is_empty() {
                return;
            }
            let is_wildcard = cleaned.ends_with("::*");
            // Handle `use crate::db::{a, b};`
            if let Some((prefix, group)) = cleaned.split_once("::{") {
                let inner = group.trim_end_matches('}');
                let mut names = Vec::new();
                for part in inner.split(',') {
                    let p = part.trim();
                    if p.is_empty() {
                        continue;
                    }
                    if let Some((n, a)) = p.split_once(" as ") {
                        names.push((n.trim().to_string(), Some(a.trim().to_string())));
                    } else {
                        names.push((p.to_string(), None));
                    }
                }
                file.imports.push(FileImport {
                    module_path: prefix.trim().to_string(),
                    imported_names: names,
                    is_wildcard,
                    start_byte: span.0,
                    end_byte: span.1,
                });
            } else {
                let (path_part, alias) = match cleaned.split_once(" as ") {
                    Some((p, a)) => (p.trim(), Some(a.trim().to_string())),
                    None => (cleaned, None),
                };
                let (module_path, leaf) = match path_part.rsplit_once("::") {
                    Some((m, l)) => (m.to_string(), l.to_string()),
                    None => (path_part.to_string(), path_part.to_string()),
                };
                file.imports.push(FileImport {
                    module_path,
                    imported_names: vec![(leaf, alias)],
                    is_wildcard,
                    start_byte: span.0,
                    end_byte: span.1,
                });
            }
        }
        "java" | "csharp" => {
            let cleaned = raw
                .trim_end_matches(';')
                .trim()
                .trim_start_matches("using ")
                .trim_start_matches("import ")
                .trim_start_matches("static ")
                .trim();
            if cleaned.is_empty() {
                return;
            }
            let is_wildcard = cleaned.ends_with(".*");
            let leaf = cleaned.rsplit('.').next().unwrap_or(cleaned).to_string();
            file.imports.push(FileImport {
                module_path: cleaned.trim_end_matches(".*").to_string(),
                imported_names: vec![(leaf, None)],
                is_wildcard,
                start_byte: span.0,
                end_byte: span.1,
            });
        }
        "php" | "php_only" => {
            let cleaned = raw.trim_start_matches("use ").trim_end_matches(';').trim();
            if cleaned.is_empty() {
                return;
            }
            let (path_part, alias) = match cleaned.split_once(" as ") {
                Some((p, a)) => (p.trim(), Some(a.trim().to_string())),
                None => (cleaned, None),
            };
            let leaf = path_part
                .rsplit('\\')
                .next()
                .unwrap_or(path_part)
                .to_string();
            file.imports.push(FileImport {
                module_path: path_part.to_string(),
                imported_names: vec![(leaf, alias)],
                is_wildcard: false,
                start_byte: span.0,
                end_byte: span.1,
            });
        }
        "c" | "cpp" => {
            let target = raw
                .trim_start_matches('#')
                .trim()
                .trim_start_matches("include")
                .trim();
            let module_path = unquote_string(target.trim_start_matches('<').trim_end_matches('>'));
            if !module_path.is_empty() {
                file.imports.push(FileImport {
                    module_path,
                    imported_names: Vec::new(),
                    is_wildcard: true,
                    start_byte: span.0,
                    end_byte: span.1,
                });
            }
        }
        _ => {}
    }
}

fn extract_commonjs_require(file: &mut LoweredFile, node: NodeRef<'_, '_>) {
    let text = node_text(node);
    let Some(req_pos) = text.find("require(") else {
        return;
    };
    let after = &text[req_pos + "require(".len()..];
    let raw_mod = after.split(')').next().unwrap_or("").trim();
    let module_path = unquote_string(raw_mod);
    if module_path.is_empty() {
        return;
    }
    let lhs = text[..req_pos].trim().trim_end_matches('=').trim();
    let mut imported_names = Vec::new();
    if lhs.starts_with('{') && lhs.ends_with('}') {
        for part in lhs[1..lhs.len() - 1].split(',') {
            let p = part.trim();
            if p.is_empty() {
                continue;
            }
            if let Some((orig, alias)) = p.split_once(':') {
                imported_names.push((orig.trim().to_string(), Some(alias.trim().to_string())));
            } else {
                imported_names.push((p.to_string(), None));
            }
        }
    } else if !lhs.is_empty() {
        imported_names.push(("*".to_string(), Some(lhs.to_string())));
    }
    let span = node_span(node);
    file.imports.push(FileImport {
        module_path,
        imported_names,
        is_wildcard: false,
        start_byte: span.0,
        end_byte: span.1,
    });
}

fn scan_route_registration(node: NodeRef<'_, '_>, route_handlers: &mut HashSet<String>) {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if let Some((callee, args)) = decompose_call(cur)
            && catalog::is_route_registration_call(&callee)
        {
            for arg in args {
                let t = node_text(arg).trim();
                if is_simple_ident(t) {
                    route_handlers.insert(t.to_string());
                } else {
                    let (recv, leaf) = split_callee(t);
                    if recv.is_some() && is_simple_ident(&leaf) {
                        route_handlers.insert(t.to_string());
                        route_handlers.insert(leaf);
                    }
                }
            }
        }
        push_children_rev(&mut stack, cur);
    }
}

// -----------------------------------------------------------------------------
// Statement Lowering (CFG Construction)
// -----------------------------------------------------------------------------

fn lower_stmt(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    if depth > 128 || fb.is_cur_terminated() {
        return;
    }
    let kind = node.kind();

    // Unwrap block/statement wrapper spines iteratively
    if is_stmt_wrapper_kind(kind)
        && !is_return_node(node)
        && !is_if_node(node)
        && !is_switch_node(node)
        && !is_loop_node(node)
        && !is_php_echo_node(node)
        && !is_py_assignment_wrapper(node)
    {
        for child in flatten_stmt_wrappers(node) {
            if fb.is_cur_terminated() {
                break;
            }
            lower_stmt(fb, child, depth + 1);
        }
        return;
    }

    // Return statements
    if is_return_node(node) {
        lower_return(fb, node, depth);
        return;
    }

    // Branch statements (`if` / `elif` / `else`)
    if is_if_node(node) {
        lower_if(fb, node, depth);
        return;
    }

    // Switch / Match statements
    if is_switch_node(node) {
        lower_switch(fb, node, depth);
        return;
    }

    // Loops (`while`, `for`, `do`, `loop`)
    if is_loop_node(node) {
        lower_loop(fb, node, depth);
        return;
    }

    // Try / Catch / Finally: lower catch and finally blocks even when try ends in return.
    if matches!(kind, "try_statement" | "try_expression") {
        lower_try_stmt(fb, node, depth);
        return;
    }

    // Variable declarations & assignments
    if lower_assignment_or_decl(fb, node, depth) {
        return;
    }

    // PHP echo statement
    if is_php_echo_node(node) {
        lower_php_echo(fb, node, depth);
        return;
    }

    // Bash simple_command
    if fb.language == "bash" && kind == "simple_command" {
        if node.parent().is_none_or(|p| p.kind() != "simple_command") {
            lower_bash_command(fb, node);
        }
        return;
    }

    // Standalone expression / call statement
    if decompose_call(node).is_some() {
        let _ = lower_expr(fb, node, depth + 1);
        return;
    }

    // Recurse into children for unrecognized statement wrappers (e.g. `expression_statement`)
    for child in node.children() {
        if fb.is_cur_terminated() {
            break;
        }
        if is_punct_or_keyword_leaf(child) {
            continue;
        }
        lower_stmt(fb, child, depth + 1);
    }
}

fn is_py_assignment_wrapper(node: NodeRef<'_, '_>) -> bool {
    node.kind() == "simple_statement"
        && node.children().any(|c| {
            matches!(
                c.kind(),
                "assignment" | "annotated_assignment" | "augmented_assignment"
            )
        })
}

fn lower_return(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let span = node_span(node);
    // Find the expression child after the `return` keyword
    let mut expr_node = None;
    let mut saw_return = false;
    for child in node.children() {
        let t = node_text(child).trim();
        if t == "return" || child.kind() == "return" || child.kind() == "keyword_return" {
            saw_return = true;
            continue;
        }
        if saw_return && !matches!(t, ";" | "" | "\n") {
            expr_node = Some(child);
            break;
        }
    }
    let ret_var = match expr_node {
        Some(e) => lower_expr(fb, e, depth + 1),
        None => fb.emit_unknown_clean(span),
    };
    if let Some(&cs_idx) = fb.var_from_call.get(&ret_var)
        && let Some(cs) = fb.call_sites.get_mut(cs_idx)
    {
        cs.ret_reaches_caller_ret = true;
    }
    fb.emit(
        MapleInst {
            op: OP_RETURN,
            aux: 0,
            dst: 0,
            src1: ret_var,
            src2: 0,
            imm: 0,
        },
        span,
    );
    fb.mark_terminated();
}

fn lower_if(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let span = node_span(node);
    let kids: Vec<_> = node.children().collect();

    // Extract condition, then_body, and optional elif/else branches across all Ironoak grammars.
    let mut cond_node = None;
    let mut then_body = None;
    let mut else_nodes = Vec::new();

    for (i, &ch) in kids.iter().enumerate() {
        let ck = ch.kind();
        let ct = node_text(ch).trim();
        if matches!(ct, "if" | "elif" | "else" | ":" | "(" | ")" | "then" | "fi") {
            continue;
        }
        if ck.contains("elif") || ck.contains("else") {
            else_nodes.push(ch);
            continue;
        }
        if cond_node.is_none() {
            cond_node = Some(ch);
        } else if then_body.is_none() {
            then_body = Some(ch);
        } else {
            // C/Java `if (cond) stmt else stmt` where `else` was skipped above
            let prev_is_else = i > 0 && node_text(kids[i - 1]).trim() == "else";
            if prev_is_else || !else_nodes.is_empty() {
                else_nodes.push(ch);
            }
        }
    }

    let cond_var = match cond_node {
        Some(c) => lower_expr(fb, c, depth + 1),
        None => fb.emit_unknown_clean(span),
    };
    let guards = cond_node
        .map(|c| extract_guard_sanitizers(fb, c))
        .unwrap_or_default();

    let cond_blk = fb.cur_block;
    fb.emit(
        MapleInst {
            op: OP_BRANCH_CONST,
            aux: 0,
            dst: 0,
            src1: cond_var,
            src2: 0,
            imm: 0,
        },
        span,
    );

    let then_blk = fb.new_block();
    let else_blk = fb.new_block();
    let merge_blk = fb.new_block();
    fb.set_branch_edges(cond_blk, then_blk, else_blk);

    // True branch
    fb.switch_to(then_blk);
    for g in &guards {
        if g.on_true {
            fb.emit(
                MapleInst {
                    op: OP_GUARD_SANITIZE,
                    aux: 0,
                    dst: g.var_id,
                    src1: g.var_id,
                    src2: 0,
                    imm: g.clear_mask,
                },
                span,
            );
        }
    }
    if let Some(tb) = then_body {
        lower_stmt(fb, tb, depth + 1);
    }
    let then_tail = fb.cur_block;
    fb.connect_fallthrough(then_tail, merge_blk);

    // False branch (elif / else)
    fb.switch_to(else_blk);
    for g in &guards {
        if !g.on_true {
            fb.emit(
                MapleInst {
                    op: OP_GUARD_SANITIZE,
                    aux: 0,
                    dst: g.var_id,
                    src1: g.var_id,
                    src2: 0,
                    imm: g.clear_mask,
                },
                span,
            );
        }
    }
    lower_else_chain(fb, &else_nodes, depth + 1);
    let else_tail = fb.cur_block;
    fb.connect_fallthrough(else_tail, merge_blk);

    fb.switch_to(merge_blk);
}

fn lower_else_chain(fb: &mut FnBuilder<'_>, else_nodes: &[NodeRef<'_, '_>], depth: u32) {
    if else_nodes.is_empty() {
        return;
    }
    let mut flat = Vec::new();
    for &n in else_nodes {
        if n.kind() == "elif_clauses" {
            let mut stack = vec![n];
            while let Some(cur) = stack.pop() {
                if cur.kind() == "elif_clauses" {
                    push_children_rev(&mut stack, cur);
                } else {
                    flat.push(cur);
                }
            }
        } else {
            flat.push(n);
        }
    }

    let mut idx = 0;
    while idx < flat.len() {
        let cur = flat[idx];
        if cur.kind() == "elif_clause" {
            // Lower `elif cond: body` as nested if with remaining clauses as else!
            let span = node_span(cur);
            let mut cond_node = None;
            let mut body_node = None;
            for ch in cur.children() {
                let t = node_text(ch).trim();
                if matches!(t, "elif" | ":") {
                    continue;
                }
                if cond_node.is_none() {
                    cond_node = Some(ch);
                } else if body_node.is_none() {
                    body_node = Some(ch);
                }
            }
            let cond_var = match cond_node {
                Some(c) => lower_expr(fb, c, depth + 1),
                None => fb.emit_unknown_clean(span),
            };
            let guards = cond_node
                .map(|c| extract_guard_sanitizers(fb, c))
                .unwrap_or_default();
            let cblk = fb.cur_block;
            fb.emit(
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: cond_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            let tblk = fb.new_block();
            let fblk = fb.new_block();
            let mblk = fb.new_block();
            fb.set_branch_edges(cblk, tblk, fblk);

            fb.switch_to(tblk);
            for g in &guards {
                if g.on_true {
                    fb.emit(
                        MapleInst {
                            op: OP_GUARD_SANITIZE,
                            aux: 0,
                            dst: g.var_id,
                            src1: g.var_id,
                            src2: 0,
                            imm: g.clear_mask,
                        },
                        span,
                    );
                }
            }
            if let Some(b) = body_node {
                lower_stmt(fb, b, depth + 1);
            }
            let ttail = fb.cur_block;
            fb.connect_fallthrough(ttail, mblk);

            fb.switch_to(fblk);
            for g in &guards {
                if !g.on_true {
                    fb.emit(
                        MapleInst {
                            op: OP_GUARD_SANITIZE,
                            aux: 0,
                            dst: g.var_id,
                            src1: g.var_id,
                            src2: 0,
                            imm: g.clear_mask,
                        },
                        span,
                    );
                }
            }
            lower_else_chain(fb, &flat[idx + 1..], depth + 1);
            let ftail = fb.cur_block;
            fb.connect_fallthrough(ftail, mblk);

            fb.switch_to(mblk);
            return;
        }
        // `else_clause` or bare else body
        for ch in cur.children() {
            let t = node_text(ch).trim();
            if matches!(t, "else" | ":") {
                continue;
            }
            lower_stmt(fb, ch, depth + 1);
        }
        if cur.children().next().is_none() {
            lower_stmt(fb, cur, depth + 1);
        }
        idx += 1;
    }
}

fn lower_switch(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let span = node_span(node);
    // Find scrutinee expression and case clauses/groups/arms.
    let mut scrut_node = None;
    let mut cases = Vec::new();

    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if matches!(
            ck,
            "switch_clause"
                | "switch_group"
                | "switch_case"
                | "case_clause"
                | "default_clause"
                | "match_arm"
                | "expr_case_clause"
        ) {
            cases.push(cur);
            continue;
        }
        if cur.byte_range() == node.byte_range() {
            let mut to_push = Vec::new();
            for ch in cur.children() {
                let t = node_text(ch).trim();
                if matches!(t, "switch" | "match" | "(" | ")" | "{" | "}") {
                    continue;
                }
                if scrut_node.is_none()
                    && !ch.kind().contains("block")
                    && !ch.kind().contains("body")
                    && !ch.kind().contains("clauses")
                    && !ch.kind().contains("arms")
                {
                    scrut_node = Some(ch);
                } else {
                    to_push.push(ch);
                }
            }
            // Reverse before pushing onto LIFO stack so switch cases are visited in source order.
            to_push.reverse();
            stack.extend(to_push);
            continue;
        }
        push_children_rev(&mut stack, cur);
    }

    let scrut_var = match scrut_node {
        Some(s) => lower_expr(fb, s, depth + 1),
        None => fb.emit_unknown_clean(span),
    };

    if cases.is_empty() {
        return;
    }

    let merge_blk = fb.new_block();
    let mut default_case = None;
    let mut normal_cases = Vec::new();
    for c in cases {
        let ct = node_text(c).trim();
        if ct.starts_with("default") || ct.starts_with("_ =>") || ct.starts_with("_=>") {
            default_case = Some(c);
        } else {
            normal_cases.push(c);
        }
    }

    for case_node in normal_cases {
        let cspan = node_span(case_node);
        // Extract case literal/pattern value and body statements
        let mut pat_node = None;
        let mut body_nodes = Vec::new();
        let mut saw_colon = false;
        for ch in case_node.children() {
            let t = node_text(ch).trim();
            if matches!(t, "case" | "when") {
                continue;
            }
            if matches!(t, ":" | "=>") {
                saw_colon = true;
                continue;
            }
            if !saw_colon && pat_node.is_none() {
                pat_node = Some(ch);
            } else {
                body_nodes.push(ch);
            }
        }
        let pat_var = match pat_node {
            Some(p) => lower_expr(fb, p, depth + 1),
            None => fb.emit_unknown_clean(cspan),
        };
        let cmp_var = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_CONST_BINOP,
                aux: BIN_EQ,
                dst: cmp_var,
                src1: scrut_var,
                src2: pat_var,
                imm: 0,
            },
            cspan,
        );
        let test_blk = fb.cur_block;
        fb.emit(
            MapleInst {
                op: OP_BRANCH_CONST,
                aux: 0,
                dst: 0,
                src1: cmp_var,
                src2: 0,
                imm: 0,
            },
            cspan,
        );
        let body_blk = fb.new_block();
        let next_blk = fb.new_block();
        fb.set_branch_edges(test_blk, body_blk, next_blk);

        fb.switch_to(body_blk);
        for b in body_nodes {
            if fb.is_cur_terminated() {
                break;
            }
            lower_stmt(fb, b, depth + 1);
        }
        let btail = fb.cur_block;
        fb.connect_fallthrough(btail, merge_blk);

        fb.switch_to(next_blk);
    }

    if let Some(def) = default_case {
        for ch in def.children() {
            let t = node_text(ch).trim();
            if matches!(t, "default" | ":" | "=>" | "_") {
                continue;
            }
            if fb.is_cur_terminated() {
                break;
            }
            lower_stmt(fb, ch, depth + 1);
        }
    }
    let tail = fb.cur_block;
    fb.connect_fallthrough(tail, merge_blk);
    fb.switch_to(merge_blk);
}

fn lower_try_stmt(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let mut try_nodes = Vec::new();
    let mut catch_nodes = Vec::new();
    let mut else_nodes = Vec::new();
    let mut finally_nodes = Vec::new();

    for ch in node.children() {
        let ck = ch.kind();
        let ct = node_text(ch).trim();
        if matches!(ct, "" | "try" | ":") {
            continue;
        }
        if ck.contains("finally") || ct.starts_with("finally") {
            finally_nodes.push(ch);
        } else if ck.contains("catch")
            || ck.contains("except")
            || ct.starts_with("catch")
            || ct.starts_with("except")
        {
            catch_nodes.push(ch);
        } else if ck.contains("else") || ct.starts_with("else") {
            else_nodes.push(ch);
        } else {
            try_nodes.push(ch);
        }
    }

    let pre_blk = fb.cur_block;
    let try_blk = fb.new_block();
    let merge_blk = fb.new_block();

    // Branch from entry to try block (and first catch block if present, modeling possible throw).
    if catch_nodes.is_empty() {
        fb.connect_fallthrough(pre_blk, try_blk);
    } else {
        let first_catch_blk = fb.new_block();
        fb.set_branch_edges(pre_blk, try_blk, first_catch_blk);

        // Lower try body
        fb.switch_to(try_blk);
        for tn in try_nodes {
            if !fb.is_cur_terminated() {
                lower_stmt(fb, tn, depth + 1);
            }
        }
        let try_tail = fb.cur_block;
        if !else_nodes.is_empty() && !fb.is_cur_terminated() {
            for en in else_nodes {
                if !fb.is_cur_terminated() {
                    lower_stmt(fb, en, depth + 1);
                }
            }
            let else_tail = fb.cur_block;
            fb.connect_fallthrough(else_tail, merge_blk);
        } else {
            fb.connect_fallthrough(try_tail, merge_blk);
        }

        // Lower every catch/except handler in its own reachable non-terminated block!
        for (idx, cn) in catch_nodes.into_iter().enumerate() {
            let cblk = if idx == 0 {
                first_catch_blk
            } else {
                let nb = fb.new_block();
                if fb.blocks[try_blk as usize].succ_false == MAPLE_NO_BLOCK {
                    fb.blocks[try_blk as usize].succ_false = nb;
                }
                nb
            };
            fb.switch_to(cblk);
            lower_stmt(fb, cn, depth + 1);
            let ctail = fb.cur_block;
            fb.connect_fallthrough(ctail, merge_blk);
        }

        // Switch to fresh merge_blk and always lower `finally` even if try/catch returned!
        fb.switch_to(merge_blk);
        for fn_node in finally_nodes {
            if !fb.is_cur_terminated() {
                lower_stmt(fb, fn_node, depth + 1);
            }
        }
        return;
    }

    // No catch clauses (e.g. `try { return x; } finally { sink(x); }`)
    fb.switch_to(try_blk);
    for tn in try_nodes {
        if !fb.is_cur_terminated() {
            lower_stmt(fb, tn, depth + 1);
        }
    }
    let try_tail = fb.cur_block;
    fb.connect_fallthrough(try_tail, merge_blk);
    if !finally_nodes.is_empty() && fb.blocks[pre_blk as usize].succ_false == MAPLE_NO_BLOCK {
        // Ensure finally block is always reachable from pre_blk even if try terminated in return.
        fb.blocks[pre_blk as usize].succ_false = merge_blk;
    }

    fb.switch_to(merge_blk);
    for fn_node in finally_nodes {
        if !fb.is_cur_terminated() {
            lower_stmt(fb, fn_node, depth + 1);
        }
    }
}

fn lower_loop(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let span = node_span(node);
    let kids: Vec<_> = node
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();

    // Locate loop body (the last block container or final child).
    let body_idx = kids
        .iter()
        .rposition(|c| is_block_container(c.kind()))
        .or_else(|| (kids.len() >= 2).then_some(kids.len() - 1));
    let body_node = body_idx.map(|idx| kids[idx]);
    let header_nodes: Vec<NodeRef<'_, '_>> = match body_idx {
        Some(idx) => kids[..idx].to_vec(),
        None => kids.clone(),
    };

    // Detect for-each loops (`for target in iterable`, `for (T target : iterable)`,
    // `for (const target of iterable)`, `foreach ($arr as $item)`).
    let mut foreach_target: Option<String> = None;
    let mut foreach_iter: Option<NodeRef<'_, '_>> = None;
    let mut init_node: Option<NodeRef<'_, '_>> = None;
    let mut cond_node: Option<NodeRef<'_, '_>> = None;
    let mut update_node: Option<NodeRef<'_, '_>> = None;

    // Flatten a single parenthesized header group if present (e.g. C/Java/JS `for (...)`)
    let mut flat_hdr = Vec::new();
    for h in &header_nodes {
        let ht = node_text(*h).trim();
        if matches!(
            ht,
            "while" | "for" | "foreach" | "do" | "loop" | "(" | ")" | ":"
        ) {
            continue;
        }
        if ht.starts_with('(') && ht.ends_with(')') && h.children().count() > 2 {
            for ch in h.children() {
                let ct = node_text(ch).trim();
                if !ct.is_empty() && !matches!(ct, "(" | ")") {
                    flat_hdr.push(ch);
                }
            }
        } else {
            flat_hdr.push(*h);
        }
    }

    if let Some(sep_pos) = flat_hdr
        .iter()
        .position(|n| matches!(node_text(*n).trim(), "in" | "of" | ":" | "as"))
    {
        let sep_tok = node_text(flat_hdr[sep_pos]).trim();
        if sep_tok == "as" {
            // PHP `foreach ($iterable as $item)`
            if sep_pos > 0 {
                foreach_iter = Some(flat_hdr[sep_pos - 1]);
            }
            if let Some(&tgt) = flat_hdr.get(sep_pos + 1) {
                let ids = collect_identifiers_vec(tgt);
                foreach_target = ids.last().cloned();
            }
        } else {
            // Python / Rust / JS / Java / C# `for item in/: /of iterable`
            if sep_pos > 0 {
                let ids = collect_identifiers_vec(flat_hdr[sep_pos - 1]);
                foreach_target = ids.last().cloned();
            }
            if let Some(&it) = flat_hdr.get(sep_pos + 1) {
                foreach_iter = Some(it);
            }
        }
    } else if flat_hdr.iter().any(|n| node_text(*n).trim() == ";") {
        // C-style 3-part `for (init; cond; update)`
        let mut parts: Vec<Vec<NodeRef<'_, '_>>> = vec![Vec::new()];
        for n in flat_hdr {
            if node_text(n).trim() == ";" {
                parts.push(Vec::new());
            } else {
                parts.last_mut().unwrap().push(n);
            }
        }
        init_node = parts.first().and_then(|p| p.first().copied());
        cond_node = parts.get(1).and_then(|p| p.first().copied());
        update_node = parts.get(2).and_then(|p| p.first().copied());
    } else {
        // `while (cond)` or single-condition `for cond`
        cond_node = flat_hdr.first().copied();
    }

    // Lower `init` statement or `iterable` expression BEFORE entering loop header.
    if let Some(init) = init_node {
        lower_stmt(fb, init, depth + 1);
    }
    let iter_var = foreach_iter.map(|it| lower_expr(fb, it, depth + 1));

    let entry_tail = fb.cur_block;
    let hdr_blk = fb.new_block();
    let body_blk = fb.new_block();
    let exit_blk = fb.new_block();

    fb.connect_fallthrough(entry_tail, hdr_blk);

    fb.switch_to(hdr_blk);
    if let Some(c) = cond_node {
        let cond_var = lower_expr(fb, c, depth + 1);
        fb.emit(
            MapleInst {
                op: OP_BRANCH_CONST,
                aux: 0,
                dst: 0,
                src1: cond_var,
                src2: 0,
                imm: 0,
            },
            span,
        );
    } else {
        fb.emit(
            MapleInst {
                op: OP_NOP,
                aux: 0,
                dst: 0,
                src1: 0,
                src2: 0,
                imm: 0,
            },
            span,
        );
    }
    let hdr_tail = fb.cur_block;
    fb.set_branch_edges(hdr_tail, body_blk, exit_blk);

    fb.switch_to(body_blk);
    // Propagate iterable taint into the loop variable (`for item in iterable`)!
    if let (Some(tgt_name), Some(iv)) = (foreach_target, iter_var) {
        let tgt_var = fb.get_or_alloc_var(&tgt_name);
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: tgt_var,
                src1: iv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(tgt_var, iv);
    }
    if let Some(b) = body_node {
        lower_stmt(fb, b, depth + 1);
    }
    if let Some(upd) = update_node
        && !fb.is_cur_terminated()
    {
        lower_stmt(fb, upd, depth + 1);
    }
    let body_tail = fb.cur_block;
    // Back-edge to loop header!
    fb.connect_fallthrough(body_tail, hdr_blk);

    fb.switch_to(exit_blk);
}

fn lower_php_echo(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let span = node_span(node);
    for ch in node.children() {
        let t = node_text(ch).trim();
        if matches!(t, "" | "echo" | "<?=" | ";" | "," | "?>") {
            continue;
        }
        let v = lower_expr(fb, ch, depth + 1);
        emit_sink_inst(fb, 3, maple_abi::HAZ_XSS, Some("html"), v, span);
    }
}

fn lower_bash_command(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>) {
    let span = node_span(node);
    let mut words = Vec::new();
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "word" {
            words.push(cur);
            continue;
        }
        if matches!(
            cur.kind(),
            "command_substitution" | "subshell" | "brace_group"
        ) {
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    if words.is_empty() {
        return;
    }
    let cmd = node_text(words[0]).trim();
    if cmd == "read" && words.len() >= 2 {
        let target = node_text(*words.last().unwrap()).trim();
        if is_simple_ident(target) {
            let v = fb.get_or_alloc_var(target);
            fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: v,
                    src1: 0,
                    src2: 0,
                    imm: maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ,
                },
                span,
            );
        }
        return;
    }
    if matches!(cmd, "eval" | "sh" | "bash") && words.len() >= 2 {
        for &w in &words[1..] {
            let v = lower_bash_word(fb, w);
            emit_sink_inst(fb, 2, HAZ_CMDI, Some("bash"), v, span);
        }
    }
}

fn lower_bash_word(fb: &mut FnBuilder<'_>, word: NodeRef<'_, '_>) -> u16 {
    let txt = node_text(word).trim();
    let span = node_span(word);
    if let Some(mask) = catalog::classify_source_expr("bash", txt) {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: mask,
            },
            span,
        );
        return dst;
    }
    if let Some(var) = txt.strip_prefix('$') {
        let clean = var.trim_matches(['{', '}', '"', '\'']);
        if !clean.is_empty() {
            return fb.get_or_alloc_var(clean);
        }
    }
    fb.emit_const_str(&unquote_string(txt), span)
}

// -----------------------------------------------------------------------------
// Assignments, Declarations, and Map/Field Stores
// -----------------------------------------------------------------------------

fn lower_assignment_or_decl(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) -> bool {
    let kind = node.kind();
    let span = node_span(node);

    // Unwrap Python `simple_statement` wrapping an assignment
    if kind == "simple_statement" && is_py_assignment_wrapper(node) {
        for ch in node.children() {
            if matches!(
                ch.kind(),
                "assignment" | "annotated_assignment" | "augmented_assignment"
            ) {
                return lower_assignment_or_decl(fb, ch, depth + 1);
            }
        }
        return false;
    }

    match kind {
        "assignment" | "annotated_assignment" | "augmented_assignment" => {
            let kids: Vec<_> = node.children().collect();
            if kids.len() < 2 {
                return false;
            }
            let lhs = kids[0];
            let rhs = *kids.last().unwrap();
            let op_text = kids
                .iter()
                .skip(1)
                .take(kids.len().saturating_sub(2))
                .map(|k| node_text(*k).trim())
                .find(|s| s.ends_with('='))
                .unwrap_or("=");
            lower_assign_pair(fb, lhs, op_text, rhs, span, depth);
            true
        }
        "assignment_expression"
        | "assigned_operand"
        | "statement_assignment"
        | "statement_assignment_expression"
        | "short_var_declaration"
        | "assignment_statement" => {
            let kids: Vec<_> = node.children().collect();
            if kids.len() < 3 {
                return false;
            }
            let op = node_text(kids[1]).trim();
            if !op.ends_with('=') || matches!(op, "==" | "===" | "!=" | "!==" | "<=" | ">=") {
                return false;
            }
            lower_assign_pair(fb, kids[0], op, kids[2], span, depth);
            true
        }
        "variable_declarator" | "var_decl" => {
            let kids: Vec<_> = node.children().collect();
            // TypeScript uses `optional_initializer`; Java/C# uses `"=" rhs`
            let id_node = find_first(node, is_ident_node);
            let rhs_opt = child_of_kind(node, "optional_initializer")
                .and_then(|init| {
                    find_first(init, |n| n.kind() == "expression")
                        .or_else(|| init.children().find(|c| node_text(*c).trim() != "="))
                })
                .or_else(|| {
                    kids.iter()
                        .position(|k| node_text(*k).trim() == "=")
                        .and_then(|idx| kids.get(idx + 1).copied())
                });
            if let (Some(lhs), Some(rhs)) = (id_node, rhs_opt) {
                lower_assign_pair(fb, lhs, "=", rhs, span, depth);
                return true;
            }
            false
        }
        "let_statement" => {
            let kids: Vec<_> = node.children().collect();
            let eq_pos = kids.iter().position(|k| node_text(*k).trim() == "=");
            let rhs = eq_pos.and_then(|i| kids.get(i + 1).copied());
            let lhs = kids
                .iter()
                .take(eq_pos.unwrap_or(kids.len()))
                .copied()
                .find(|k| !matches!(node_text(*k).trim(), "let" | "mut" | ":"))
                .and_then(|k| find_first(k, is_ident_node));
            if let (Some(l), Some(r)) = (lhs, rhs) {
                lower_assign_pair(fb, l, "=", r, span, depth);
                return true;
            }
            false
        }
        "init_declarator" => {
            let kids: Vec<_> = node.children().collect();
            if kids.len() >= 3 && node_text(kids[1]).trim() == "=" {
                if let Some(id) = find_first(kids[0], is_ident_node) {
                    lower_assign_pair(fb, id, "=", kids[2], span, depth);
                    return true;
                }
            } else if let Some(opt_init) = child_of_kind(node, "optional_initializer") {
                let rhs = child_of_kind(opt_init, "initializer_value")
                    .or_else(|| opt_init.children().nth(1));
                if let (Some(id), Some(r)) = (find_first(kids[0], is_ident_node), rhs) {
                    lower_assign_pair(fb, id, "=", r, span, depth);
                    return true;
                }
            }
            false
        }
        "variable_assignment" => {
            let raw = node_text(node).trim();
            if let Some((lhs, rhs)) = raw.split_once('=') {
                let lhs_var = fb.get_or_alloc_var(lhs.trim());
                let rhs_clean = rhs.trim();
                let val_var = if let Some(mask) = catalog::classify_source_expr("bash", rhs_clean) {
                    let tmp = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_SOURCE,
                            aux: 0,
                            dst: tmp,
                            src1: 0,
                            src2: 0,
                            imm: mask,
                        },
                        span,
                    );
                    tmp
                } else {
                    fb.emit_const_str(&unquote_string(rhs_clean), span)
                };
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst: lhs_var,
                        src1: val_var,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                return true;
            }
            false
        }
        _ => false,
    }
}

fn lower_assign_pair(
    fb: &mut FnBuilder<'_>,
    lhs: NodeRef<'_, '_>,
    op: &str,
    rhs: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) {
    // Strip leading `=` if Python wrapped `= expr` inside rhs
    let rhs_expr = if node_text(rhs).trim().starts_with('=') && rhs.children().count() >= 2 {
        rhs.children()
            .find(|c| node_text(*c).trim() != "=")
            .unwrap_or(rhs)
    } else {
        rhs
    };
    let rhs_var = lower_expr(fb, rhs_expr, depth + 1);
    let lhs_text = node_text(lhs).trim();

    // Direct semantic check on literal assignments (hardcoded secrets, TLS bypass)
    let rhs_lit_for_check = fb
        .var_const_str
        .get(&rhs_var)
        .cloned()
        .unwrap_or_else(|| node_text(rhs_expr).trim().to_string());
    if let Some(m) = catalog::check_direct_assignment(lhs_text, &rhs_lit_for_check) {
        fb.push_direct(m.rule_id, span, m.message, lhs_text);
    }

    // 1. Subscript assignment: `d["a"] = x` / `map[k] = x` -> `OP_STORE_KEY`
    if let Some((obj_node, key_node)) = decompose_subscript(lhs) {
        let obj_var = lower_container_target(fb, obj_node, depth + 1);
        emit_store_key_node(fb, obj_var, key_node, rhs_var, span, depth + 1);
        return;
    }

    // 2. Field assignment: `obj.field = x` / `self.field = x` -> `OP_STORE_KEY` (+ `OP_STORE_FIELD_SUMMARY` + DOM XSS check)
    if let Some((obj_text, field_name)) = decompose_field_lhs(lhs_text) {
        if matches!(
            field_name.as_str(),
            "innerHTML" | "outerHTML" | "dangerouslySetInnerHTML"
        ) {
            emit_sink_inst(fb, 3, maple_abi::HAZ_XSS, Some("html"), rhs_var, span);
        }
        let obj_var = fb.get_or_alloc_var(&obj_text);
        let khash = fnv1a_56(field_name.as_bytes());
        fb.emit(
            MapleInst {
                op: OP_STORE_KEY,
                aux: 1,
                dst: obj_var,
                src1: 0,
                src2: rhs_var,
                imm: khash,
            },
            span,
        );
        if matches!(obj_text.as_str(), "self" | "this" | "$this") {
            fb.emit(
                MapleInst {
                    op: OP_STORE_FIELD_SUMMARY,
                    aux: 0,
                    dst: 0,
                    src1: obj_var,
                    src2: rhs_var,
                    imm: 0,
                },
                span,
            );
        }
        return;
    }

    // 3. Simple variable assignment (or augmented `+=`, `.=`)
    let var_name = lhs_text.split(':').next().unwrap_or(lhs_text).trim();
    if var_name.is_empty() {
        return;
    }
    let dst = fb.get_or_alloc_var(var_name);
    if matches!(op, "+=" | ".=") {
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst,
                src1: dst,
                src2: rhs_var,
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(dst, dst, rhs_var);
    } else if matches!(op, "-=" | "*=" | "/=" | "%=") {
        let aux = match op {
            "-=" => BIN_SUB,
            "*=" => BIN_MUL,
            "/=" => BIN_DIV,
            _ => BIN_MOD,
        };
        fb.emit(
            MapleInst {
                op: OP_CONST_BINOP,
                aux,
                dst,
                src1: dst,
                src2: rhs_var,
                imm: 0,
            },
            span,
        );
    } else {
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: rhs_var,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, rhs_var);
    }
}

fn lower_container_target(fb: &mut FnBuilder<'_>, obj_node: NodeRef<'_, '_>, depth: u32) -> u16 {
    let txt = node_text(obj_node).trim();
    if is_simple_ident(txt.trim_start_matches('$')) {
        fb.get_or_alloc_var(txt)
    } else {
        lower_expr(fb, obj_node, depth)
    }
}

fn emit_store_key_node(
    fb: &mut FnBuilder<'_>,
    obj_var: u16,
    key_node: NodeRef<'_, '_>,
    val_var: u16,
    span: (u32, u32),
    depth: u32,
) {
    if let Some(static_key) = extract_static_key_bytes(key_node) {
        let hash = fnv1a_56(static_key.as_bytes());
        fb.emit(
            MapleInst {
                op: OP_STORE_KEY,
                aux: 1,
                dst: obj_var,
                src1: 0,
                src2: val_var,
                imm: hash,
            },
            span,
        );
    } else {
        let key_var = lower_expr(fb, key_node, depth);
        fb.emit(
            MapleInst {
                op: OP_STORE_KEY,
                aux: 0,
                dst: obj_var,
                src1: key_var,
                src2: val_var,
                imm: 0,
            },
            span,
        );
    }
}

fn emit_load_key_node(
    fb: &mut FnBuilder<'_>,
    obj_var: u16,
    key_node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let dst = fb.alloc_tmp();
    if let Some(static_key) = extract_static_key_bytes(key_node) {
        let hash = fnv1a_56(static_key.as_bytes());
        fb.emit(
            MapleInst {
                op: OP_LOAD_KEY,
                aux: 1,
                dst,
                src1: obj_var,
                src2: 0,
                imm: hash,
            },
            span,
        );
    } else {
        let key_var = lower_expr(fb, key_node, depth);
        fb.emit(
            MapleInst {
                op: OP_LOAD_KEY,
                aux: 0,
                dst,
                src1: obj_var,
                src2: key_var,
                imm: 0,
            },
            span,
        );
    }
    dst
}

// -----------------------------------------------------------------------------
// Expression Lowering (Literals, BinOps, Calls, Subscripts, Interpolation)
// -----------------------------------------------------------------------------

fn lower_expr(fb: &mut FnBuilder<'_>, mut node: NodeRef<'_, '_>, depth: u32) -> u16 {
    if depth > 128 {
        return fb.emit_unknown_clean(node_span(node));
    }

    // Iteratively unwrap transparent single-child wrappers (ignoring empty epsilon nodes) and `(expr)`.
    for _ in 0..64 {
        let kind = node.kind();
        if is_literal_kind(kind) || is_ident_kind(kind) {
            break;
        }
        let kids: Vec<_> = node
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if kids.len() == 1 {
            node = kids[0];
            continue;
        }
        if kids.len() == 3 && node_text(kids[0]).trim() == "(" && node_text(kids[2]).trim() == ")" {
            node = kids[1];
            continue;
        }
        break;
    }

    let kind = node.kind();
    let txt = node_text(node).trim();
    let span = node_span(node);

    // 1. Source expression check FIRST (e.g., `request.args["id"]`, `$_GET['q']`, `req.query.name`, `process.env.X`)
    if let Some(mask) = catalog::classify_source_expr(fb.language, txt)
        && decompose_call(node).is_none()
    {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: mask,
            },
            span,
        );
        return dst;
    }

    // 2. Integer / Boolean literals
    if let Some(n) = parse_int_or_bool_literal(kind, txt) {
        return fb.emit_const_int(n, span);
    }

    // 3. String / Template literals (only when the CST node itself is a string kind or leaf!)
    if is_string_kind(kind)
        || (node.children().next().is_none()
            && txt.len() >= 2
            && ((txt.starts_with('"') && txt.ends_with('"'))
                || (txt.starts_with('\'') && txt.ends_with('\''))
                || (txt.starts_with('`') && txt.ends_with('`'))
                || (txt.starts_with("f\"") && txt.ends_with('"'))
                || (txt.starts_with("f'") && txt.ends_with('\''))))
    {
        return lower_string_expr(fb, node, span, depth);
    }

    // 4. Function / Method Call
    if let Some((callee_raw, arg_nodes)) = decompose_call(node) {
        return lower_call_expr(fb, node, &callee_raw, &arg_nodes, span, depth);
    }

    // 5. Subscript / Map Read: `d["b"]`, `map[k]`
    if let Some((obj_node, key_node)) = decompose_subscript(node) {
        let obj_var = lower_container_target(fb, obj_node, depth + 1);
        return emit_load_key_node(fb, obj_var, key_node, span, depth + 1);
    }

    // 6. Binary expression (arithmetic, comparisons, logical, string concat)
    if let Some(res) = try_lower_binary_expr(fb, node, span, depth) {
        return res;
    }

    // 7. Unary expression (`-x`, `!x`, `not x`)
    if let Some(res) = try_lower_unary_expr(fb, node, span, depth) {
        return res;
    }

    // 8. Dictionary / Object literal (`{"a": x, "b": "safe"}`)
    if matches!(
        kind,
        "dict" | "dictionary" | "object" | "object_literal" | "map_literal"
    ) || (txt.starts_with('{') && txt.ends_with('}') && txt.contains(':'))
    {
        return lower_dict_literal(fb, node, span, depth);
    }

    // 9. Simple identifier
    if is_ident_kind(kind) || is_simple_ident(txt.trim_start_matches('$')) {
        return fb.get_or_alloc_var(txt);
    }

    // 10. Field / Member read (`obj.field`, `self.field`, `this.field`)
    if let Some((obj_text, field_name)) = decompose_field_lhs(txt) {
        let obj_var = fb.get_or_alloc_var(&obj_text);
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_LOAD_KEY,
                aux: 1,
                dst,
                src1: obj_var,
                src2: 0,
                imm: fnv1a_56(field_name.as_bytes()),
            },
            span,
        );
        return dst;
    }

    // Fallback: merge all referenced identifiers inside complex expressions so taint is never dropped.
    let ids = collect_identifiers_vec(node);
    if ids.is_empty() {
        fb.emit_unknown_clean(span)
    } else {
        let mut acc = fb.get_or_alloc_var(&ids[0]);
        for id in &ids[1..] {
            let next = fb.get_or_alloc_var(id);
            let tmp = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: tmp,
                    src1: acc,
                    src2: next,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(tmp, acc, next);
            acc = tmp;
        }
        acc
    }
}

fn try_lower_binary_expr(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> Option<u16> {
    let kids: Vec<_> = node.children().collect();
    if kids.len() < 3 {
        return None;
    }

    // Find binary operator tokens among direct children (handles both 3-child `[a, op, b]`
    // and flattened left-associative spines `[a, op1, b, op2, c]`).
    let mut ops: Vec<(usize, &str)> = Vec::new();
    for (idx, &k) in kids.iter().enumerate() {
        if idx == 0 || idx + 1 == kids.len() {
            continue;
        }
        let op = node_text(k).trim();
        if is_binary_op(fb.language, op) {
            ops.push((idx, op));
        }
    }
    if ops.is_empty() {
        return None;
    }

    // Lower leftmost operand
    let mut acc = lower_expr(fb, kids[0], depth + 1);
    for &(op_idx, op_str) in &ops {
        let rhs_node = kids[op_idx + 1];
        let rhs = lower_expr(fb, rhs_node, depth + 1);
        let dst = fb.alloc_tmp();

        let is_str_concat = (op_str == "+"
            && (fb.var_const_str.contains_key(&acc)
                || fb.var_const_str.contains_key(&rhs)
                || fb.var_template_str.contains_key(&acc)
                || fb.var_template_str.contains_key(&rhs)))
            || (op_str == "." && matches!(fb.language, "php" | "php_only"));

        if is_str_concat {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: acc,
                    src2: rhs,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, acc, rhs);
        } else if let Some(bin_aux) = map_binary_op(op_str) {
            fb.emit(
                MapleInst {
                    op: OP_CONST_BINOP,
                    aux: bin_aux,
                    dst,
                    src1: acc,
                    src2: rhs,
                    imm: 0,
                },
                span,
            );
            if let Some(&p) = fb
                .var_param_origin
                .get(&acc)
                .or_else(|| fb.var_param_origin.get(&rhs))
            {
                fb.var_param_origin.insert(dst, p);
            }
        } else {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: acc,
                    src2: rhs,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, acc, rhs);
        }
        acc = dst;
    }

    Some(acc)
}

fn try_lower_unary_expr(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> Option<u16> {
    let kids: Vec<_> = node.children().collect();
    if kids.len() != 2 {
        return None;
    }
    let op = node_text(kids[0]).trim();
    match op {
        "-" => {
            if let Some(n) = parse_int_or_bool_literal(kids[1].kind(), node_text(kids[1]).trim()) {
                return Some(fb.emit_const_int(n.wrapping_neg(), span));
            }
            let zero = fb.emit_const_int(0, span);
            let inner = lower_expr(fb, kids[1], depth + 1);
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CONST_BINOP,
                    aux: BIN_SUB,
                    dst,
                    src1: zero,
                    src2: inner,
                    imm: 0,
                },
                span,
            );
            Some(dst)
        }
        "+" => Some(lower_expr(fb, kids[1], depth + 1)),
        "!" | "not" => {
            let inner = lower_expr(fb, kids[1], depth + 1);
            let zero = fb.emit_const_int(0, span);
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CONST_BINOP,
                    aux: BIN_EQ,
                    dst,
                    src1: inner,
                    src2: zero,
                    imm: 0,
                },
                span,
            );
            Some(dst)
        }
        _ => None,
    }
}

fn lower_string_expr(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let raw = node_text(node).trim();
    let is_py_fstring = fb.language == "python"
        && (raw.starts_with("f\"")
            || raw.starts_with("f'")
            || raw.starts_with("F\"")
            || raw.starts_with("F'")
            || raw.starts_with("rf\"")
            || raw.starts_with("fr\""));
    let is_ts_template = raw.starts_with('`') && raw.contains("${");
    let is_php_interp =
        matches!(fb.language, "php" | "php_only") && raw.starts_with('"') && raw.contains('$');

    if is_py_fstring || is_ts_template || is_php_interp {
        let inner = unquote_string(raw);
        let (template, expr_names) = if is_ts_template {
            extract_braced_interpolations(&inner, "${", "}")
        } else if is_py_fstring {
            extract_braced_interpolations(&inner, "{", "}")
        } else {
            extract_php_interpolations(&inner)
        };
        if !expr_names.is_empty() {
            let mut acc = fb.emit_const_str(&template, span);
            for ename in &expr_names {
                let ev = fb.get_or_alloc_var(ename);
                let tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: tmp,
                        src1: acc,
                        src2: ev,
                        imm: 0,
                    },
                    span,
                );
                if let Some(&p) = fb.var_param_origin.get(&ev) {
                    fb.var_param_origin.insert(tmp, p);
                }
                acc = tmp;
            }
            fb.var_const_str.remove(&acc);
            fb.var_template_str.insert(acc, template);
            return acc;
        }
    }

    let _ = depth;
    let unquoted = unquote_string(raw);
    fb.emit_const_str(&unquoted, span)
}

fn lower_dict_literal(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let obj_var = fb.emit_unknown_clean(span);
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if matches!(
            ck,
            "pair" | "key_value_pair" | "property_assignment" | "dict_entry"
        ) {
            let kids: Vec<_> = cur.children().collect();
            if let Some(colon_pos) = kids.iter().position(|k| node_text(*k).trim() == ":")
                && colon_pos > 0
                && colon_pos + 1 < kids.len()
            {
                let key_node = kids[colon_pos - 1];
                let val_node = kids[colon_pos + 1];
                let val_var = lower_expr(fb, val_node, depth + 1);
                emit_store_key_node(fb, obj_var, key_node, val_var, span, depth + 1);
                continue;
            }
        }
        push_children_rev(&mut stack, cur);
    }
    obj_var
}

fn lower_call_expr(
    fb: &mut FnBuilder<'_>,
    _node: NodeRef<'_, '_>,
    callee_raw: &str,
    arg_nodes: &[NodeRef<'_, '_>],
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let (receiver_opt, method_name) = split_callee(callee_raw);
    let recv_str = receiver_opt.as_deref();

    // Lower all argument expressions first (preserving nested call ordering!).
    let mut arg_vars = Vec::with_capacity(arg_nodes.len());
    let mut arg_texts = Vec::with_capacity(arg_nodes.len());
    let mut arg_const_strs = Vec::with_capacity(arg_nodes.len());
    for &arg_node in arg_nodes {
        let av = lower_expr(fb, arg_node, depth + 1);
        arg_texts.push(node_text(arg_node).trim().to_string());
        arg_const_strs.push(fb.var_const_str.get(&av).cloned());
        arg_vars.push(av);
    }

    // 1. Direct semantic checks (Weak Cipher, Weak Hash, Weak PRNG, TLS Bypass, Insecure Cookie)
    if let Some(m) =
        catalog::check_direct_call(callee_raw, &method_name, &arg_texts, &arg_const_strs)
    {
        fb.push_direct(m.rule_id, span, m.message, callee_raw);
    }

    // 2. Source calls (`request.args.get(...)`, `req.getParameter(...)`, `os.getenv(...)`, etc.)
    if let Some(source_mask) =
        catalog::classify_source_call(fb.language, callee_raw, recv_str, &method_name)
    {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: source_mask,
            },
            span,
        );
        return dst;
    }

    // 3. Bitmask Sanitizers (`html.escape`, `shlex.quote`, `int`, `Integer.parseInt`, etc.)
    if let Some(clear_mask) =
        catalog::classify_sanitizer(fb.language, callee_raw, &method_name, &arg_texts)
    {
        let input_var = if let Some(&first_arg) = arg_vars.first() {
            first_arg
        } else if let Some(recv) = recv_str {
            fb.get_or_alloc_var(recv)
        } else {
            fb.emit_unknown_clean(span)
        };
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst,
                src1: input_var,
                src2: 0,
                imm: clear_mask,
            },
            span,
        );
        if let Some(&p) = fb.var_param_origin.get(&input_var) {
            fb.var_param_origin.insert(dst, p);
        }
        let prev = fb.var_sanitize_mask.get(&input_var).copied().unwrap_or(0);
        fb.var_sanitize_mask.insert(dst, prev | clear_mask);
        return dst;
    }

    // 4. String formatting / builder helpers (`fmt.Sprintf`, `String.format`, `format!`, `.format(...)`, `concat`)
    if matches!(
        method_name.as_str(),
        "format" | "Sprintf" | "sprintf" | "concat" | "join" | "toString" | "to_string" | "trim"
    ) || matches!(callee_raw, "format!" | "fmt.Sprintf" | "String.format")
    {
        let mut acc = if let Some(recv) = recv_str
            && !matches!(recv, "String" | "fmt" | "str")
        {
            fb.get_or_alloc_var(recv)
        } else if let Some(&first) = arg_vars.first() {
            first
        } else {
            return fb.emit_unknown_clean(span);
        };
        let start_idx = if recv_str.is_some_and(|r| !matches!(r, "String" | "fmt" | "str")) {
            0
        } else {
            1
        };
        let fmt_str = arg_const_strs.first().and_then(|o| o.as_deref());
        for &av in &arg_vars[start_idx..] {
            let tmp = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: tmp,
                    src1: acc,
                    src2: av,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(tmp, acc, av);
            acc = tmp;
        }
        if let Some(fs) = fmt_str {
            let tpl = fs
                .replace("%s", TAINT_SENTINEL)
                .replace("%v", TAINT_SENTINEL)
                .replace("{}", TAINT_SENTINEL);
            fb.var_template_str.insert(acc, tpl);
        }
        return acc;
    }

    // 5. Security Sinks (`SQLi`, `CMDi`, `XSS`, `Path`, `SSRF`, `Deser`, `XXE`, `LDAP`, `XPath`, `Eval`, etc.)
    // Evaluated BEFORE generic container `.get`/`.put`/`.set`/`.add` so `requests.get`, `axios.get`,
    // `httpx.get`, `http.get`, `Paths.get`, `headers.set`, etc. always emit `OP_SINK`!
    if let Some(spec) = catalog::classify_sink(
        fb.language,
        callee_raw,
        recv_str,
        &method_name,
        &arg_texts,
        &arg_const_strs,
    ) {
        if let Some(pidx) = spec.primary_arg {
            if let Some(&v) = arg_vars.get(pidx) {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    v,
                    span,
                );
            }
        } else {
            for &v in &arg_vars {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    v,
                    span,
                );
            }
        }
        return fb.emit_unknown_clean(span);
    }

    // 6. Container map/dict/list operations (`map.put("k", v)`, `map.get("k")`, `list.add(v)`)
    if let Some(recv) = recv_str
        && catalog::classify_source_expr(fb.language, recv).is_none()
        && is_simple_ident(recv.trim_start_matches('$'))
    {
        if matches!(
            method_name.as_str(),
            "put" | "set" | "setdefault" | "insert"
        ) && arg_nodes.len() >= 2
        {
            let obj_var = fb.get_or_alloc_var(recv);
            emit_store_key_node(fb, obj_var, arg_nodes[0], arg_vars[1], span, depth + 1);
            return obj_var;
        }
        if matches!(
            method_name.as_str(),
            "get" | "getOrDefault" | "remove" | "pop"
        ) && !arg_nodes.is_empty()
        {
            let obj_var = fb.get_or_alloc_var(recv);
            return emit_load_key_node(fb, obj_var, arg_nodes[0], span, depth + 1);
        }
        if matches!(method_name.as_str(), "add" | "append" | "push") && !arg_vars.is_empty() {
            let obj_var = fb.get_or_alloc_var(recv);
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: obj_var,
                    src1: obj_var,
                    src2: arg_vars[0],
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(obj_var, obj_var, arg_vars[0]);
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: obj_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            return dst;
        }
    }

    // 7. Regular / Inter-procedural Call (`OP_ARG` + `OP_CALL_SUMMARY` + `PendingCallSite`)
    let receiver_var = recv_str.and_then(|r| {
        if is_simple_ident(r.trim_start_matches('$')) {
            Some(fb.get_or_alloc_var(r))
        } else {
            None
        }
    });

    let mut arg_param_map = [MAPLE_ARG_NONE; MAPLE_MAX_PARAMS];
    let mut arg_sanitize_mask = 0u64;
    let capped_args = arg_vars.len().min(MAPLE_MAX_PARAMS);
    for (idx, &av) in arg_vars.iter().take(capped_args).enumerate() {
        fb.emit(
            MapleInst {
                op: OP_ARG,
                aux: idx as u8,
                dst: 0,
                src1: av,
                src2: 0,
                imm: 0,
            },
            span,
        );
        if let Some(&p) = fb.var_param_origin.get(&av) {
            arg_param_map[idx] = p;
        }
        if let Some(&sm) = fb.var_sanitize_mask.get(&av) {
            arg_sanitize_mask |= sm;
        }
    }

    let ret_var = fb.alloc_tmp();
    let (blk, local_off) = fb.emit(
        MapleInst {
            op: OP_CALL_SUMMARY,
            aux: capped_args as u8,
            dst: ret_var,
            src1: receiver_var.unwrap_or(u16::MAX),
            src2: 0,
            imm: u32::MAX as u64,
        },
        span,
    );

    let cs_idx = fb.call_sites.len();
    fb.call_sites.push(PendingCallSite {
        inst_idx: 0,
        callee_raw: callee_raw.to_string(),
        receiver_name: receiver_opt,
        method_name,
        receiver_var,
        arg_vars,
        ret_var,
        arg_param_map,
        arg_sanitize_mask,
        ret_reaches_caller_ret: false,
        start_byte: span.0,
        end_byte: span.1,
    });
    fb.call_locs.push((cs_idx, blk, local_off));
    fb.var_from_call.insert(ret_var, cs_idx);

    ret_var
}

fn emit_sink_inst(
    fb: &mut FnBuilder<'_>,
    rule_id: u32,
    hazard_mask: u64,
    secondary_lang: Option<&'static str>,
    arg_var: u16,
    span: (u32, u32),
) {
    let (blk, local_off) = fb.emit(
        MapleInst {
            op: OP_SINK,
            aux: 0,
            dst: rule_id as u16,
            src1: arg_var,
            src2: 0,
            imm: hazard_mask,
        },
        span,
    );
    if let Some(sec_lang) = secondary_lang {
        let template = fb
            .var_template_str
            .get(&arg_var)
            .cloned()
            .unwrap_or_else(|| TAINT_SENTINEL.to_string());
        let tpl_idx = fb.sink_templates.len();
        fb.sink_templates.push(SinkTemplate {
            inst_idx: 0,
            rule_id,
            secondary_lang: sec_lang,
            template,
            start_byte: span.0,
            end_byte: span.1,
        });
        fb.template_locs.push((tpl_idx, blk, local_off));
    }
}

// -----------------------------------------------------------------------------
// Guard Predicate Extraction for `OP_GUARD_SANITIZE`
// -----------------------------------------------------------------------------

fn extract_guard_sanitizers(fb: &mut FnBuilder<'_>, mut cond: NodeRef<'_, '_>) -> Vec<GuardSpec> {
    let mut negated = false;
    // Unwrap parentheses and leading unary `!` / `not`
    for _ in 0..16 {
        let kids: Vec<_> = cond.children().collect();
        if kids.len() == 1 {
            cond = kids[0];
            continue;
        }
        if kids.len() == 3 && node_text(kids[0]).trim() == "(" && node_text(kids[2]).trim() == ")" {
            cond = kids[1];
            continue;
        }
        if kids.len() == 2 && matches!(node_text(kids[0]).trim(), "!" | "not") {
            negated = !negated;
            cond = kids[1];
            continue;
        }
        break;
    }

    let mut guards = Vec::new();

    // 1. Boolean validator call: `isValid(x)`, `x.matches(...)`, `ALLOWED.contains(x)`, `x.isalnum()`
    if let Some((callee_raw, args)) = decompose_call(cond) {
        let (recv_opt, method) = split_callee(&callee_raw);
        if let Some(clear_mask) = catalog::classify_guard_predicate(&callee_raw, &method) {
            // Identify guarded variable: receiver (e.g. `x.isalnum()`, `x.startsWith(...)`) or first identifier arg (`isValid(x)`, `ALLOWED.contains(x)`)
            let mut target_names = Vec::new();
            if let Some(recv) = recv_opt
                && is_simple_ident(recv.trim_start_matches('$'))
                && !recv.chars().all(|c| c.is_uppercase() || c == '_')
            {
                target_names.push(recv);
            }
            for arg in args {
                let at = node_text(arg).trim();
                if is_simple_ident(at.trim_start_matches('$')) {
                    target_names.push(at.to_string());
                }
            }
            for tname in target_names {
                let v = fb.get_or_alloc_var(&tname);
                guards.push(GuardSpec {
                    var_id: v,
                    clear_mask,
                    on_true: !negated,
                });
            }
        }
        return guards;
    }

    // 2. Allowlist membership (`x in ALLOWED`) or Equality against a constant literal (`x == "safe"`)
    let kids: Vec<_> = cond.children().collect();
    if kids.len() >= 3 {
        let op = node_text(kids[1]).trim();
        let lhs_t = node_text(kids[0]).trim();
        let rhs_t = node_text(kids[2]).trim();
        if op == "in" && is_simple_ident(lhs_t) {
            let v = fb.get_or_alloc_var(lhs_t);
            guards.push(GuardSpec {
                var_id: v,
                clear_mask: HAZ_SSRF | HAZ_PATH | HAZ_REDIRECT | HAZ_CMDI | HAZ_SQLI,
                on_true: !negated,
            });
        } else if matches!(op, "==" | "===" | "!=" | "!==") {
            let is_eq = matches!(op, "==" | "===");
            let effective_on_true = if is_eq { !negated } else { negated };
            if is_simple_ident(lhs_t.trim_start_matches('$')) && is_const_literal_text(rhs_t) {
                let v = fb.get_or_alloc_var(lhs_t);
                guards.push(GuardSpec {
                    var_id: v,
                    clear_mask: ALL_INJECTION_HAZ,
                    on_true: effective_on_true,
                });
            } else if is_simple_ident(rhs_t.trim_start_matches('$')) && is_const_literal_text(lhs_t)
            {
                let v = fb.get_or_alloc_var(rhs_t);
                guards.push(GuardSpec {
                    var_id: v,
                    clear_mask: ALL_INJECTION_HAZ,
                    on_true: effective_on_true,
                });
            }
        }
    }

    guards
}

// -----------------------------------------------------------------------------
// Flat-Item Lowerer for Kotlin, Swift, and Ruby
// -----------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
enum FlatLang {
    Kotlin,
    Swift,
    Ruby,
}

fn lower_flat_file<'t, 'g>(
    file: &mut LoweredFile,
    top: &mut FnBuilder<'_>,
    root: NodeRef<'t, 'g>,
    lang: FlatLang,
) {
    let items = flatten_flat_items(root, lang);
    let mut class_stack = Vec::new();
    lower_flat_top_items(file, top, &mut class_stack, &items, lang);
}

fn flatten_flat_items<'t, 'g>(node: NodeRef<'t, 'g>, lang: FlatLang) -> Vec<NodeRef<'t, 'g>> {
    let mut out = Vec::new();
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let unwrap = match lang {
            FlatLang::Kotlin | FlatLang::Swift => {
                matches!(
                    cur.kind(),
                    "source_file" | "_items_opt" | "_items" | "_item"
                )
            }
            FlatLang::Ruby => matches!(
                cur.kind(),
                "_body_opt" | "_body_items" | "_body_item" | "program" | "method_parameters"
            ),
        };
        if unwrap {
            push_children_rev(&mut stack, cur);
        } else {
            out.push(cur);
        }
    }
    out
}

fn flat_block_inner<'t, 'g>(node: NodeRef<'t, 'g>, lang: FlatLang) -> Vec<NodeRef<'t, 'g>> {
    match lang {
        FlatLang::Kotlin | FlatLang::Swift => {
            if let Some(opt) = node.children().find(|c| c.kind() == "_items_opt") {
                flatten_flat_items(opt, lang)
            } else {
                Vec::new()
            }
        }
        FlatLang::Ruby => {
            if let Some(opt) = node.children().find(|c| c.kind() == "_body_opt") {
                flatten_flat_items(opt, lang)
            } else {
                flatten_flat_items(node, lang)
            }
        }
    }
}

fn lower_flat_top_items<'t, 'g>(
    file: &mut LoweredFile,
    top: &mut FnBuilder<'_>,
    class_stack: &mut Vec<String>,
    items: &[NodeRef<'t, 'g>],
    lang: FlatLang,
) {
    let mut i = 0;
    let mut pending_decs: Vec<String> = Vec::new();

    while i < items.len() {
        let node = items[i];
        let kind = node.kind();
        let txt = node_text(node).trim();

        // Package declaration (Kotlin)
        if kind == "package" && i + 1 < items.len() {
            let mut j = i + 1;
            let mut pkg = String::new();
            while j < items.len() && (items[j].kind() == "identifier" || items[j].kind() == ".") {
                pkg.push_str(node_text(items[j]).trim());
                j += 1;
            }
            if !pkg.is_empty() {
                file.package_or_module = Some(pkg);
            }
            i = j;
            continue;
        }

        // Annotations (`@GetMapping(...)` in Kotlin/Swift)
        if txt.starts_with('@') {
            pending_decs.push(txt.to_string());
            i += 1;
            continue;
        }

        // Imports (Kotlin / Swift)
        if kind == "import" {
            let mut j = i + 1;
            let mut path = String::new();
            while j < items.len()
                && (items[j].kind() == "identifier"
                    || items[j].kind() == "."
                    || node_text(items[j]).trim() == "*")
            {
                path.push_str(node_text(items[j]).trim());
                j += 1;
            }
            if !path.is_empty() {
                let is_wildcard = path.ends_with(".*");
                let leaf = path
                    .trim_end_matches(".*")
                    .rsplit('.')
                    .next()
                    .unwrap_or(&path)
                    .to_string();
                let span = node_span(node);
                file.imports.push(FileImport {
                    module_path: path.trim_end_matches(".*").to_string(),
                    imported_names: vec![(leaf, None)],
                    is_wildcard,
                    start_byte: span.0,
                    end_byte: span.1,
                });
            }
            i = j;
            continue;
        }

        // Ruby require / require_relative
        if lang == FlatLang::Ruby
            && matches!(txt, "require" | "require_relative")
            && i + 1 < items.len()
        {
            let target = unquote_string(
                node_text(items[i + 1])
                    .trim()
                    .trim_start_matches('(')
                    .trim_end_matches(')'),
            );
            if !target.is_empty() {
                let span = node_span(node);
                file.imports.push(FileImport {
                    module_path: target,
                    imported_names: Vec::new(),
                    is_wildcard: true,
                    start_byte: span.0,
                    end_byte: span.1,
                });
            }
            i += 2;
            continue;
        }

        // Ruby class/module/method
        if lang == FlatLang::Ruby {
            if matches!(kind, "class_definition" | "module_definition") {
                let inner = flat_block_inner(node, lang);
                let cname = inner
                    .first()
                    .map(|n| node_text(*n).trim().to_string())
                    .unwrap_or_default();
                if !cname.is_empty() {
                    if !file.classes.contains(&cname) {
                        file.classes.push(cname.clone());
                    }
                    class_stack.push(cname);
                    lower_flat_top_items(file, top, class_stack, &inner[1..], lang);
                    class_stack.pop();
                }
                i += 1;
                continue;
            }
            if kind == "method_definition" {
                let name = find_first(node, |n| n.kind() == "_def_target")
                    .map(|t| {
                        let s = node_text(t).trim();
                        s.rsplit('.').next().unwrap_or(s).to_string()
                    })
                    .unwrap_or_default();
                if !name.is_empty() {
                    let mut params = Vec::new();
                    if let Some(pnode) = find_first(node, |n| n.kind() == "method_parameters") {
                        for p in flatten_flat_items(pnode, lang) {
                            if p.kind() == "identifier" {
                                let pn = node_text(p).trim().to_string();
                                if !params.iter().any(|(x, _)| x == &pn) {
                                    params.push((pn, String::new()));
                                }
                            }
                        }
                    }
                    let class_name = class_stack.last().cloned();
                    let qualified_name = match &class_name {
                        Some(c) => format!("{c}.{name}"),
                        None => name.clone(),
                    };
                    let has_route = pending_decs
                        .iter()
                        .any(|d| catalog::is_entrypoint_decorator(d));
                    let is_entry =
                        catalog::is_entrypoint_signature("ruby", &name, &params, &pending_decs);
                    let mut fb = FnBuilder::new(
                        "",
                        "ruby",
                        file.file_id,
                        name,
                        qualified_name,
                        class_name,
                        node_span(node),
                        is_entry,
                        std::mem::take(&mut pending_decs),
                    );
                    fb.seed_params(&params, has_route);
                    let inner = flat_block_inner(node, lang);
                    lower_flat_stmts(&mut fb, &inner, lang, 0);
                    let (func, direct) = fb.finish(file.functions.len() as u32);
                    file.direct_findings.extend(direct);
                    file.functions.push(func);
                }
                i += 1;
                continue;
            }
        }

        // Kotlin / Swift class/struct/object
        if matches!(lang, FlatLang::Kotlin | FlatLang::Swift)
            && matches!(kind, "class" | "interface" | "object" | "struct" | "actor")
            && i + 1 < items.len()
            && items[i + 1].kind() == "identifier"
        {
            let cname = node_text(items[i + 1]).trim().to_string();
            if let Some(bidx) = find_flat_body(items, i + 2) {
                if !file.classes.contains(&cname) {
                    file.classes.push(cname.clone());
                }
                class_stack.push(cname);
                let inner = flat_block_inner(items[bidx], lang);
                lower_flat_top_items(file, top, class_stack, &inner, lang);
                class_stack.pop();
                pending_decs.clear();
                i = bidx + 1;
                continue;
            }
        }

        // Kotlin `fun` / Swift `func`
        if (lang == FlatLang::Kotlin && kind == "fun")
            || (lang == FlatLang::Swift && matches!(kind, "func" | "init"))
        {
            let mut k = i + 1;
            let mut fn_name = if kind == "init" {
                Some("init".to_string())
            } else {
                None
            };
            let mut paren_idx = None;
            while k < items.len() && k < i + 16 {
                if items[k].kind() == "parenthesized" {
                    paren_idx = Some(k);
                    break;
                }
                if items[k].kind() == "identifier" {
                    fn_name = Some(node_text(items[k]).trim().to_string());
                }
                if items[k].kind() == "block" {
                    break;
                }
                k += 1;
            }
            if let (Some(name), Some(pidx)) = (fn_name, paren_idx)
                && let Some(bidx) = find_flat_body(items, pidx + 1)
            {
                let params = extract_flat_colon_params(items[pidx], lang);
                let class_name = class_stack.last().cloned();
                let qualified_name = match &class_name {
                    Some(c) => format!("{c}.{name}"),
                    None => name.clone(),
                };
                let has_route = pending_decs
                    .iter()
                    .any(|d| catalog::is_entrypoint_decorator(d));
                let is_entry =
                    catalog::is_entrypoint_signature(file.language, &name, &params, &pending_decs);
                let mut fb = FnBuilder::new(
                    "",
                    file.language,
                    file.file_id,
                    name,
                    qualified_name,
                    class_name,
                    (node_span(node).0, node_span(items[bidx]).1),
                    is_entry,
                    std::mem::take(&mut pending_decs),
                );
                fb.seed_params(&params, has_route);
                let inner = flat_block_inner(items[bidx], lang);
                lower_flat_stmts(&mut fb, &inner, lang, 0);
                let (func, direct) = fb.finish(file.functions.len() as u32);
                file.direct_findings.extend(direct);
                file.functions.push(func);
                i = bidx + 1;
                continue;
            }
        }

        // Top-level statement fallback
        let consumed = lower_flat_one_stmt(top, items, i, lang, 0);
        i += consumed.max(1);
    }
}

fn lower_flat_stmts(fb: &mut FnBuilder<'_>, items: &[NodeRef<'_, '_>], lang: FlatLang, depth: u32) {
    if depth > 64 {
        return;
    }
    let mut i = 0;
    while i < items.len() && !fb.is_cur_terminated() {
        let consumed = lower_flat_one_stmt(fb, items, i, lang, depth);
        i += consumed.max(1);
    }
}

fn lower_flat_one_stmt(
    fb: &mut FnBuilder<'_>,
    items: &[NodeRef<'_, '_>],
    i: usize,
    lang: FlatLang,
    depth: u32,
) -> usize {
    let node = items[i];
    let kind = node.kind();
    let txt = node_text(node).trim();
    let span = node_span(node);

    // Ruby structured `if_expression` / `while_expression`
    if lang == FlatLang::Ruby && kind == "if_expression" {
        let inner = flat_block_inner(node, lang);
        // Split inner into condition (first line), then-branch, optional `else` branch
        let cond_end = find_flat_stmt_end(&inner, 0);
        let cond_var = lower_flat_expr(fb, &inner[..cond_end], lang, span, depth + 1);
        let else_pos = inner[cond_end..]
            .iter()
            .position(|n| node_text(*n).trim() == "else")
            .map(|p| p + cond_end);
        let cblk = fb.cur_block;
        fb.emit(
            MapleInst {
                op: OP_BRANCH_CONST,
                aux: 0,
                dst: 0,
                src1: cond_var,
                src2: 0,
                imm: 0,
            },
            span,
        );
        let tblk = fb.new_block();
        let fblk = fb.new_block();
        let mblk = fb.new_block();
        fb.set_branch_edges(cblk, tblk, fblk);

        fb.switch_to(tblk);
        let then_end = else_pos.unwrap_or(inner.len());
        lower_flat_stmts(fb, &inner[cond_end..then_end], lang, depth + 1);
        let ttail = fb.cur_block;
        fb.connect_fallthrough(ttail, mblk);

        fb.switch_to(fblk);
        if let Some(ep) = else_pos {
            lower_flat_stmts(fb, &inner[ep + 1..], lang, depth + 1);
        }
        let ftail = fb.cur_block;
        fb.connect_fallthrough(ftail, mblk);
        fb.switch_to(mblk);
        return 1;
    }

    // Kotlin / Swift `if (cond) { ... } else { ... }`
    if matches!(lang, FlatLang::Kotlin | FlatLang::Swift) && (kind == "if" || txt == "if") {
        let mut j = i + 1;
        let cond_start = j;
        while j < items.len() && items[j].kind() != "block" {
            j += 1;
        }
        if j < items.len() && items[j].kind() == "block" {
            let cond_slice = &items[cond_start..j];
            let cond_var = if cond_slice.len() == 1 && cond_slice[0].kind() == "parenthesized" {
                let inner = flat_block_inner(cond_slice[0], lang);
                lower_flat_expr(fb, &inner, lang, span, depth + 1)
            } else {
                lower_flat_expr(fb, cond_slice, lang, span, depth + 1)
            };
            let then_block_node = items[j];
            let mut next_i = j + 1;
            let mut else_block_node = None;
            if next_i + 1 < items.len()
                && (items[next_i].kind() == "else" || node_text(items[next_i]).trim() == "else")
                && items[next_i + 1].kind() == "block"
            {
                else_block_node = Some(items[next_i + 1]);
                next_i += 2;
            }

            let cblk = fb.cur_block;
            fb.emit(
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: cond_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            let tblk = fb.new_block();
            let fblk = fb.new_block();
            let mblk = fb.new_block();
            fb.set_branch_edges(cblk, tblk, fblk);

            fb.switch_to(tblk);
            let tinner = flat_block_inner(then_block_node, lang);
            lower_flat_stmts(fb, &tinner, lang, depth + 1);
            let ttail = fb.cur_block;
            fb.connect_fallthrough(ttail, mblk);

            fb.switch_to(fblk);
            if let Some(eb) = else_block_node {
                let einner = flat_block_inner(eb, lang);
                lower_flat_stmts(fb, &einner, lang, depth + 1);
            }
            let ftail = fb.cur_block;
            fb.connect_fallthrough(ftail, mblk);
            fb.switch_to(mblk);
            return next_i - i;
        }
    }

    // Kotlin / Swift `while` / `for`
    if matches!(lang, FlatLang::Kotlin | FlatLang::Swift) && matches!(txt, "while" | "for") {
        let mut j = i + 1;
        while j < items.len() && items[j].kind() != "block" {
            j += 1;
        }
        if j < items.len() && items[j].kind() == "block" {
            let entry_tail = fb.cur_block;
            let hdr_blk = fb.new_block();
            let body_blk = fb.new_block();
            let exit_blk = fb.new_block();
            fb.connect_fallthrough(entry_tail, hdr_blk);
            fb.switch_to(hdr_blk);
            let cond_var = lower_flat_expr(fb, &items[i + 1..j], lang, span, depth + 1);
            fb.emit(
                MapleInst {
                    op: OP_BRANCH_CONST,
                    aux: 0,
                    dst: 0,
                    src1: cond_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            let htail = fb.cur_block;
            fb.set_branch_edges(htail, body_blk, exit_blk);
            fb.switch_to(body_blk);
            let binner = flat_block_inner(items[j], lang);
            lower_flat_stmts(fb, &binner, lang, depth + 1);
            let btail = fb.cur_block;
            fb.connect_fallthrough(btail, hdr_blk);
            fb.switch_to(exit_blk);
            return (j + 1) - i;
        }
    }

    // `return expr`
    if kind == "return" || txt == "return" {
        let end = find_flat_stmt_end(items, i);
        let rv = if i + 1 < end {
            lower_flat_expr(fb, &items[i + 1..end], lang, span, depth + 1)
        } else {
            fb.emit_unknown_clean(span)
        };
        if let Some(&cs_idx) = fb.var_from_call.get(&rv)
            && let Some(cs) = fb.call_sites.get_mut(cs_idx)
        {
            cs.ret_reaches_caller_ret = true;
        }
        fb.emit(
            MapleInst {
                op: OP_RETURN,
                aux: 0,
                dst: 0,
                src1: rv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.mark_terminated();
        return end - i;
    }

    // `val x = expr` / `var x = expr` / `let x = expr`
    if matches!(txt, "val" | "var" | "let") && i + 1 < items.len() {
        let end = find_flat_stmt_end(items, i);
        let name = node_text(items[i + 1]).trim();
        if let Some(eq_rel) = items[i + 2..end]
            .iter()
            .position(|n| node_text(*n).trim() == "=")
        {
            let rhs_start = i + 2 + eq_rel + 1;
            let rhs_var = lower_flat_expr(fb, &items[rhs_start..end], lang, span, depth + 1);
            let dst = fb.get_or_alloc_var(name);
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: rhs_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, rhs_var);
        }
        return end - i;
    }

    // Subscript assignment: `d["a"] = x`
    if kind == "identifier"
        && i + 2 < items.len()
        && items[i + 1].kind() == "bracketed"
        && node_text(items[i + 2]).trim() == "="
    {
        let end = find_flat_stmt_end(items, i);
        let obj_var = fb.get_or_alloc_var(txt);
        let rhs_var = lower_flat_expr(fb, &items[i + 3..end], lang, span, depth + 1);
        let key_inner = flat_block_inner(items[i + 1], lang);
        if key_inner.len() == 1
            && let Some(sk) = extract_static_key_bytes(key_inner[0])
        {
            fb.emit(
                MapleInst {
                    op: OP_STORE_KEY,
                    aux: 1,
                    dst: obj_var,
                    src1: 0,
                    src2: rhs_var,
                    imm: fnv1a_56(sk.as_bytes()),
                },
                span,
            );
        } else {
            let kv = lower_flat_expr(fb, &key_inner, lang, span, depth + 1);
            fb.emit(
                MapleInst {
                    op: OP_STORE_KEY,
                    aux: 0,
                    dst: obj_var,
                    src1: kv,
                    src2: rhs_var,
                    imm: 0,
                },
                span,
            );
        }
        return end - i;
    }

    // Simple assignment: `x = expr`
    if kind == "identifier" && i + 2 < items.len() && node_text(items[i + 1]).trim() == "=" {
        let end = find_flat_stmt_end(items, i);
        let rhs_var = lower_flat_expr(fb, &items[i + 2..end], lang, span, depth + 1);
        let dst = fb.get_or_alloc_var(txt);
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: rhs_var,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, rhs_var);
        return end - i;
    }

    // Expression / call statement spanning the current line
    let end = find_flat_stmt_end(items, i);
    if end > i {
        let _ = lower_flat_expr(fb, &items[i..end], lang, span, depth + 1);
        return end - i;
    }
    1
}

/// Precedence-climbing expression lowerer for flat-item grammars (Kotlin, Swift, Ruby).
fn lower_flat_expr(
    fb: &mut FnBuilder<'_>,
    slice: &[NodeRef<'_, '_>],
    lang: FlatLang,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    if slice.is_empty() || depth > 64 {
        return fb.emit_unknown_clean(span);
    }

    // Strip trailing semicolons
    let mut end = slice.len();
    while end > 0 && node_text(slice[end - 1]).trim() == ";" {
        end -= 1;
    }
    let slice = &slice[..end];
    if slice.is_empty() {
        return fb.emit_unknown_clean(span);
    }

    // Unwrap single parenthesized group
    if slice.len() == 1 && slice[0].kind() == "parenthesized" {
        let inner = flat_block_inner(slice[0], lang);
        return lower_flat_expr(fb, &inner, lang, span, depth + 1);
    }

    // Precedence levels (lowest to highest, split at rightmost operator of lowest precedence)
    const PREC_LEVELS: &[&[&str]] = &[
        &["||", "or"],
        &["&&", "and"],
        &["==", "!="],
        &["<", "<=", ">", ">="],
        &["+", "-"],
        &["*", "/", "%"],
    ];
    for level in PREC_LEVELS {
        for idx in (1..slice.len().saturating_sub(1)).rev() {
            let t = node_text(slice[idx]).trim();
            if level.contains(&t) {
                let lhs = lower_flat_expr(fb, &slice[..idx], lang, span, depth + 1);
                let rhs = lower_flat_expr(fb, &slice[idx + 1..], lang, span, depth + 1);
                let dst = fb.alloc_tmp();
                let is_str_concat = t == "+"
                    && (fb.var_const_str.contains_key(&lhs) || fb.var_const_str.contains_key(&rhs));
                if is_str_concat {
                    fb.emit(
                        MapleInst {
                            op: OP_MERGE,
                            aux: 0,
                            dst,
                            src1: lhs,
                            src2: rhs,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_merge_metadata(dst, lhs, rhs);
                } else if let Some(aux) = map_binary_op(t) {
                    fb.emit(
                        MapleInst {
                            op: OP_CONST_BINOP,
                            aux,
                            dst,
                            src1: lhs,
                            src2: rhs,
                            imm: 0,
                        },
                        span,
                    );
                }
                return dst;
            }
        }
    }

    // Check joined text for source expressions (e.g. `params["id"]`, `call.parameters["q"]`)
    let joined: String = slice.iter().map(|n| node_text(*n)).collect();
    if let Some(mask) = catalog::classify_source_expr(fb.language, &joined) {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: mask,
            },
            span,
        );
        return dst;
    }

    // Call expression: `[recv, ".", ] method, parenthesized`
    if slice.len() >= 2 && slice.last().is_some_and(|n| n.kind() == "parenthesized") {
        let arg_node = *slice.last().unwrap();
        let callee_raw: String = slice[..slice.len() - 1]
            .iter()
            .map(|n| node_text(*n).trim())
            .collect();
        let arg_inner = flat_block_inner(arg_node, lang);
        let arg_slices = split_flat_args(&arg_inner);
        return lower_flat_call(fb, &callee_raw, &arg_slices, lang, span, depth + 1);
    }

    // Subscript read: `d["b"]`
    if slice.len() == 2 && slice[1].kind() == "bracketed" {
        let obj_var = fb.get_or_alloc_var(node_text(slice[0]).trim());
        let key_inner = flat_block_inner(slice[1], lang);
        let dst = fb.alloc_tmp();
        if key_inner.len() == 1
            && let Some(sk) = extract_static_key_bytes(key_inner[0])
        {
            fb.emit(
                MapleInst {
                    op: OP_LOAD_KEY,
                    aux: 1,
                    dst,
                    src1: obj_var,
                    src2: 0,
                    imm: fnv1a_56(sk.as_bytes()),
                },
                span,
            );
        } else {
            let kv = lower_flat_expr(fb, &key_inner, lang, span, depth + 1);
            fb.emit(
                MapleInst {
                    op: OP_LOAD_KEY,
                    aux: 0,
                    dst,
                    src1: obj_var,
                    src2: kv,
                    imm: 0,
                },
                span,
            );
        }
        return dst;
    }

    // Single atom (int literal, string literal, identifier)
    if slice.len() == 1 {
        let atom = slice[0];
        let at = node_text(atom).trim();
        if let Some(n) = parse_int_or_bool_literal(atom.kind(), at) {
            return fb.emit_const_int(n, span);
        }
        if is_string_kind(atom.kind()) || at.starts_with('"') || at.starts_with('\'') {
            let unq = unquote_string(at);
            // Check Kotlin `${x}` / Swift `\(x)` / Ruby `#{x}` interpolations
            let (open, close) = match lang {
                FlatLang::Kotlin => ("${", "}"),
                FlatLang::Swift => ("\\(", ")"),
                FlatLang::Ruby => ("#{", "}"),
            };
            if unq.contains(open) {
                let (tpl, vars) = extract_braced_interpolations(&unq, open, close);
                if !vars.is_empty() {
                    let mut acc = fb.emit_const_str(&tpl, span);
                    for vn in vars {
                        let v = fb.get_or_alloc_var(&vn);
                        let tmp = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_MERGE,
                                aux: 0,
                                dst: tmp,
                                src1: acc,
                                src2: v,
                                imm: 0,
                            },
                            span,
                        );
                        acc = tmp;
                    }
                    fb.var_const_str.remove(&acc);
                    fb.var_template_str.insert(acc, tpl);
                    return acc;
                }
            }
            return fb.emit_const_str(&unq, span);
        }
        return fb.get_or_alloc_var(at);
    }

    // Fallback: merge identifiers
    let mut acc = None;
    for &n in slice {
        if is_ident_node(n) {
            let v = fb.get_or_alloc_var(node_text(n).trim());
            acc = Some(match acc {
                None => v,
                Some(prev) => {
                    let tmp = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_MERGE,
                            aux: 0,
                            dst: tmp,
                            src1: prev,
                            src2: v,
                            imm: 0,
                        },
                        span,
                    );
                    tmp
                }
            });
        }
    }
    acc.unwrap_or_else(|| fb.emit_unknown_clean(span))
}

fn lower_flat_call(
    fb: &mut FnBuilder<'_>,
    callee_raw: &str,
    arg_slices: &[&[NodeRef<'_, '_>]],
    lang: FlatLang,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let (recv_opt, method) = split_callee(callee_raw);
    let recv_str = recv_opt.as_deref();

    let mut arg_vars = Vec::new();
    let mut arg_texts = Vec::new();
    let mut arg_const_strs = Vec::new();
    for sl in arg_slices {
        // Strip Swift/Kotlin named argument labels `label: expr`
        let expr_sl = if sl.len() >= 3 && node_text(sl[1]).trim() == ":" {
            &sl[2..]
        } else {
            *sl
        };
        let v = lower_flat_expr(fb, expr_sl, lang, span, depth + 1);
        let t: String = expr_sl.iter().map(|n| node_text(*n)).collect();
        arg_texts.push(t.trim().to_string());
        arg_const_strs.push(fb.var_const_str.get(&v).cloned());
        arg_vars.push(v);
    }

    if let Some(m) = catalog::check_direct_call(callee_raw, &method, &arg_texts, &arg_const_strs) {
        fb.push_direct(m.rule_id, span, m.message, callee_raw);
    }
    if let Some(mask) = catalog::classify_source_call(fb.language, callee_raw, recv_str, &method) {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SOURCE,
                aux: 0,
                dst,
                src1: 0,
                src2: 0,
                imm: mask,
            },
            span,
        );
        return dst;
    }
    if let Some(clear) = catalog::classify_sanitizer(fb.language, callee_raw, &method, &arg_texts) {
        let inp = arg_vars
            .first()
            .copied()
            .or_else(|| recv_str.map(|r| fb.get_or_alloc_var(r)))
            .unwrap_or_else(|| fb.emit_unknown_clean(span));
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst,
                src1: inp,
                src2: 0,
                imm: clear,
            },
            span,
        );
        return dst;
    }
    if let Some(spec) = catalog::classify_sink(
        fb.language,
        callee_raw,
        recv_str,
        &method,
        &arg_texts,
        &arg_const_strs,
    ) {
        if let Some(pidx) = spec.primary_arg {
            if let Some(&v) = arg_vars.get(pidx) {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    v,
                    span,
                );
            }
        } else {
            for &v in &arg_vars {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    v,
                    span,
                );
            }
        }
        return fb.emit_unknown_clean(span);
    }

    let recv_var = recv_str.and_then(|r| is_simple_ident(r).then(|| fb.get_or_alloc_var(r)));
    let mut arg_param_map = [MAPLE_ARG_NONE; MAPLE_MAX_PARAMS];
    let mut arg_sanitize_mask = 0u64;
    let capped = arg_vars.len().min(MAPLE_MAX_PARAMS);
    for (idx, &av) in arg_vars.iter().take(capped).enumerate() {
        fb.emit(
            MapleInst {
                op: OP_ARG,
                aux: idx as u8,
                dst: 0,
                src1: av,
                src2: 0,
                imm: 0,
            },
            span,
        );
        if let Some(&p) = fb.var_param_origin.get(&av) {
            arg_param_map[idx] = p;
        }
        if let Some(&sm) = fb.var_sanitize_mask.get(&av) {
            arg_sanitize_mask |= sm;
        }
    }
    let ret_var = fb.alloc_tmp();
    let (blk, local_off) = fb.emit(
        MapleInst {
            op: OP_CALL_SUMMARY,
            aux: capped as u8,
            dst: ret_var,
            src1: recv_var.unwrap_or(u16::MAX),
            src2: 0,
            imm: u32::MAX as u64,
        },
        span,
    );
    let cs_idx = fb.call_sites.len();
    fb.call_sites.push(PendingCallSite {
        inst_idx: 0,
        callee_raw: callee_raw.to_string(),
        receiver_name: recv_opt,
        method_name: method,
        receiver_var: recv_var,
        arg_vars,
        ret_var,
        arg_param_map,
        arg_sanitize_mask,
        ret_reaches_caller_ret: false,
        start_byte: span.0,
        end_byte: span.1,
    });
    fb.call_locs.push((cs_idx, blk, local_off));
    fb.var_from_call.insert(ret_var, cs_idx);
    ret_var
}

fn find_flat_body(items: &[NodeRef<'_, '_>], start: usize) -> Option<usize> {
    let limit = (start + 32).min(items.len());
    for (off, item) in items[start..limit].iter().enumerate() {
        match item.kind() {
            "block" => return Some(start + off),
            ";" | "class" | "fun" | "func" | "import" => return None,
            _ => {}
        }
    }
    None
}

fn extract_flat_colon_params(paren: NodeRef<'_, '_>, lang: FlatLang) -> Vec<(String, String)> {
    let inner = flat_block_inner(paren, lang);
    let mut out = Vec::new();
    for (idx, &item) in inner.iter().enumerate() {
        if item.kind() == "identifier"
            && idx + 1 < inner.len()
            && node_text(inner[idx + 1]).trim() == ":"
        {
            let pname = node_text(item).trim().to_string();
            let ptype = inner
                .get(idx + 2)
                .map(|n| node_text(*n).trim().to_string())
                .unwrap_or_default();
            if !pname.is_empty() && !out.iter().any(|(n, _)| n == &pname) {
                out.push((pname, ptype));
            }
        }
    }
    out
}

fn find_flat_stmt_end(items: &[NodeRef<'_, '_>], start: usize) -> usize {
    let start_pos = items[start].start_position().row;
    let mut j = start + 1;
    while j < items.len() {
        if node_text(items[j]).trim() == ";" {
            return j + 1;
        }
        if items[j].start_position().row != start_pos {
            return j;
        }
        j += 1;
    }
    j
}

fn split_flat_args<'a, 't, 'g>(items: &'a [NodeRef<'t, 'g>]) -> Vec<&'a [NodeRef<'t, 'g>]> {
    let mut out = Vec::new();
    let mut start = 0;
    for (idx, &it) in items.iter().enumerate() {
        if node_text(it).trim() == "," {
            if idx > start {
                out.push(&items[start..idx]);
            }
            start = idx + 1;
        }
    }
    if start < items.len() {
        out.push(&items[start..]);
    }
    out
}

// -----------------------------------------------------------------------------
// CST Decomposition & Utility Helpers
// -----------------------------------------------------------------------------

fn decompose_call<'t, 'g>(node: NodeRef<'t, 'g>) -> Option<(String, Vec<NodeRef<'t, 'g>>)> {
    let kind = node.kind();
    let kids: Vec<_> = node.children().collect();
    if kids.len() < 2 {
        return None;
    }

    // Standard `call_expression` / `statement_call_expression` (TS, Go, C/C++)
    if matches!(kind, "call_expression" | "statement_call_expression") {
        let callee_raw = node_text(kids[0]).trim().to_string();
        let args_node = *kids.last().unwrap();
        let args = collect_arg_nodes(args_node);
        return (!callee_raw.is_empty()).then_some((callee_raw, args));
    }

    // Rust `macro_invocation`: `format!(...)`
    if kind == "macro_invocation" {
        let raw = node_text(node).trim();
        let open = raw.find('(')?;
        let callee = raw[..open].trim().to_string();
        let args_node = kids.last().copied()?;
        let args = collect_arg_nodes(args_node);
        return Some((callee, args));
    }

    // Java/C#/TS/PHP `new Foo(a, b)`
    if matches!(
        kind,
        "object_creation_expression" | "new_expression" | "class_instance_creation_expression"
    ) {
        let raw = node_text(node).trim();
        let open = raw.find('(')?;
        let callee = raw[..open]
            .trim()
            .trim_start_matches("new ")
            .trim()
            .to_string();
        let args_node = kids
            .iter()
            .copied()
            .find(|k| matches!(k.kind(), "arguments" | "argument_list"))
            .unwrap_or(*kids.last().unwrap());
        let args = collect_arg_nodes(args_node);
        return (!callee.is_empty()).then_some((callee, args));
    }

    // Postfix calls (Python, Java, C#, Rust, PHP, C/C++):
    // Form A: `[callee..., "(", args?, ")"]`
    // Form B: `[callee..., arguments_node]`
    if matches!(
        kind,
        "postfix"
            | "stmt_postfix"
            | "call_postfix"
            | "soft_stmt_postfix"
            | "postfix_expression"
            | "expr_postfix"
            | "non_qual_postfix"
            | "s_postfix"
            | "s_nq_postfix"
            | "statement_postfix_expression"
            | "condition_postfix_expression"
    ) {
        let last = *kids.last().unwrap();
        if matches!(
            last.kind(),
            "arguments" | "argument_list" | "call_arguments"
        ) {
            let callee: String = kids[..kids.len() - 1]
                .iter()
                .map(|k| node_text(*k))
                .collect();
            let callee = callee.trim().to_string();
            if !callee.is_empty() {
                return Some((callee, collect_arg_nodes(last)));
            }
        }
        if kids.len() >= 3
            && node_text(last).trim() == ")"
            && let Some(open_idx) = kids.iter().rposition(|k| node_text(*k).trim() == "(")
            && open_idx > 0
        {
            let callee: String = kids[..open_idx].iter().map(|k| node_text(*k)).collect();
            let callee = callee.trim().to_string();
            if !callee.is_empty() {
                let mut args = Vec::new();
                for &mid in &kids[open_idx + 1..kids.len() - 1] {
                    args.extend(collect_arg_nodes(mid));
                }
                return Some((callee, args));
            }
        }
    }

    None
}

fn collect_arg_nodes<'t, 'g>(container: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    let mut out = Vec::new();
    let mut stack = vec![container];
    while let Some(cur) = stack.pop() {
        let k = cur.kind();
        let t = node_text(cur).trim();
        if matches!(t, "(" | ")" | "," | "") {
            continue;
        }
        if matches!(
            k,
            "argument" | "call_argument" | "expression" | "assignment_expression"
        ) && !k.contains("list")
        {
            out.push(cur);
            continue;
        }
        if matches!(
            k,
            "arguments"
                | "argument_list"
                | "argument_items"
                | "argument_expression_list"
                | "call_arguments"
                | "expression_list"
                | "token_tree"
                | "list"
                | "sep_list"
        ) || is_list_spine(k)
        {
            push_children_rev(&mut stack, cur);
            continue;
        }
        // If this is a direct expression child inside `(...)` without an `argument` wrapper:
        out.push(cur);
    }
    out
}

fn decompose_subscript<'t, 'g>(
    node: NodeRef<'t, 'g>,
) -> Option<(NodeRef<'t, 'g>, NodeRef<'t, 'g>)> {
    let mut cur = node;
    for _ in 0..48 {
        let kids: Vec<_> = cur
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if kids.len() == 1 {
            cur = kids[0];
            continue;
        }
        // Form A: `[obj, "[", key, "]"]`
        if kids.len() == 4 && node_text(kids[1]).trim() == "[" && node_text(kids[3]).trim() == "]" {
            return Some((kids[0], kids[2]));
        }
        // Form B: `[obj, index_or_subscript_node]` where child starts with `[` and ends with `]`
        if kids.len() == 2 {
            let kt = node_text(kids[1]).trim();
            if kt.starts_with('[') && kt.ends_with(']') {
                let inner_kids: Vec<_> = kids[1]
                    .children()
                    .filter(|c| !node_text(*c).trim().is_empty())
                    .collect();
                if let Some(key) = inner_kids
                    .into_iter()
                    .find(|c| !matches!(node_text(*c).trim(), "[" | "]"))
                {
                    return Some((kids[0], key));
                }
            }
        }
        // Form C: `[..., "[", key, "]"]` (e.g. `obj.field["k"]`)
        if kids.len() >= 4
            && node_text(*kids.last().unwrap()).trim() == "]"
            && node_text(kids[kids.len() - 3]).trim() == "["
        {
            return Some((kids[0], kids[kids.len() - 2]));
        }
        break;
    }
    None
}

fn decompose_field_lhs(text: &str) -> Option<(String, String)> {
    let t = text.trim();
    if t.contains('(') || t.contains('[') || t.contains(' ') {
        return None;
    }
    for sep in ["->", "?.", "."] {
        if let Some((obj, field)) = t.rsplit_once(sep) {
            let o = obj.trim();
            let f = field.trim();
            if !o.is_empty() && is_simple_ident(f) && is_simple_ident(o.trim_start_matches('$')) {
                return Some((o.to_string(), f.to_string()));
            }
        }
    }
    None
}

fn extract_static_key_bytes(node: NodeRef<'_, '_>) -> Option<String> {
    let t = node_text(node).trim();
    if t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"'))
            || (t.starts_with('\'') && t.ends_with('\''))
            || (t.starts_with('`') && t.ends_with('`')))
    {
        return Some(unquote_string(t));
    }
    if t.parse::<i64>().is_ok() {
        return Some(t.to_string());
    }
    // Ruby symbol `:key`
    if let Some(sym) = t.strip_prefix(':')
        && is_simple_ident(sym)
    {
        return Some(sym.to_string());
    }
    None
}

fn extract_braced_interpolations(s: &str, open: &str, close: &str) -> (String, Vec<String>) {
    let mut tpl = String::with_capacity(s.len());
    let mut vars = Vec::new();
    let mut rest = s;
    while let Some(start) = rest.find(open) {
        tpl.push_str(&rest[..start]);
        let after = &rest[start + open.len()..];
        if let Some(end) = after.find(close) {
            let expr = after[..end].trim();
            let base = expr
                .split(['.', '[', '(', ' ', '!', ':'])
                .next()
                .unwrap_or("")
                .trim();
            if !base.is_empty() && is_simple_ident(base) {
                vars.push(base.to_string());
            }
            tpl.push_str(TAINT_SENTINEL);
            rest = &after[end + close.len()..];
        } else {
            tpl.push_str(open);
            rest = after;
        }
    }
    tpl.push_str(rest);
    (tpl, vars)
}

fn extract_php_interpolations(s: &str) -> (String, Vec<String>) {
    let mut tpl = String::with_capacity(s.len());
    let mut vars = Vec::new();
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'$'
            && i + 1 < bytes.len()
            && (bytes[i + 1].is_ascii_alphabetic() || bytes[i + 1] == b'_')
        {
            let start = i + 1;
            let mut j = start;
            while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                j += 1;
            }
            vars.push(s[start..j].to_string());
            tpl.push_str(TAINT_SENTINEL);
            i = j;
        } else {
            tpl.push(bytes[i] as char);
            i += 1;
        }
    }
    (tpl, vars)
}

fn parse_int_or_bool_literal(kind: &str, txt: &str) -> Option<i64> {
    if matches!(txt, "true" | "True") {
        return Some(1);
    }
    if matches!(txt, "false" | "False") {
        return Some(0);
    }
    if matches!(
        kind,
        "integer" | "int" | "number" | "number_literal" | "numeric_lit" | "expr_number"
    ) || (!txt.is_empty() && txt.bytes().all(|b| b.is_ascii_digit() || b == b'_'))
    {
        let cleaned = txt.replace('_', "");
        let cleaned = cleaned.trim_end_matches(['u', 'U', 'l', 'L']);
        if let Some(hex) = cleaned
            .strip_prefix("0x")
            .or_else(|| cleaned.strip_prefix("0X"))
        {
            return i64::from_str_radix(hex, 16).ok();
        }
        return cleaned.parse::<i64>().ok();
    }
    None
}

fn is_binary_op(language: &str, op: &str) -> bool {
    matches!(
        op,
        "+" | "-"
            | "*"
            | "/"
            | "%"
            | "=="
            | "==="
            | "!="
            | "!=="
            | "<"
            | "<="
            | ">"
            | ">="
            | "&&"
            | "||"
            | "and"
            | "or"
            | "&"
            | "|"
            | "^"
    ) || (op == "." && matches!(language, "php" | "php_only"))
}

fn map_binary_op(op: &str) -> Option<u8> {
    match op {
        "+" => Some(BIN_ADD),
        "-" => Some(BIN_SUB),
        "*" => Some(BIN_MUL),
        "/" => Some(BIN_DIV),
        "%" => Some(BIN_MOD),
        "==" | "===" => Some(BIN_EQ),
        "!=" | "!==" => Some(BIN_NE),
        "<" => Some(BIN_LT),
        "<=" => Some(BIN_LE),
        ">" => Some(BIN_GT),
        ">=" => Some(BIN_GE),
        "&&" | "and" | "&" => Some(BIN_AND),
        "||" | "or" | "|" => Some(BIN_OR),
        "^" => Some(BIN_XOR),
        _ => None,
    }
}

pub(crate) fn split_callee(callee: &str) -> (Option<String>, String) {
    let trimmed = callee.trim();
    for sep in ["::", "->", "?.", "."] {
        if let Some(pos) = trimmed.rfind(sep) {
            let recv = trimmed[..pos].trim();
            let leaf = trimmed[pos + sep.len()..].trim();
            if !leaf.is_empty() {
                return (
                    (!recv.is_empty()).then(|| recv.to_string()),
                    leaf.to_string(),
                );
            }
        }
    }
    (None, trimmed.to_string())
}

fn normalize_var_name(language: &str, raw: &str) -> String {
    let t = raw.trim();
    if matches!(language, "php" | "php_only" | "bash") {
        t.trim_start_matches('$').to_string()
    } else {
        t.to_string()
    }
}

fn is_simple_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn is_const_literal_text(s: &str) -> bool {
    let t = s.trim();
    (t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"')) || (t.starts_with('\'') && t.ends_with('\''))))
        || t.parse::<i64>().is_ok()
        || matches!(
            t,
            "true" | "false" | "True" | "False" | "null" | "None" | "nil"
        )
}

fn node_text<'t>(node: NodeRef<'t, '_>) -> &'t str {
    std::str::from_utf8(node.text()).unwrap_or("")
}

fn node_span(node: NodeRef<'_, '_>) -> (u32, u32) {
    let r = node.byte_range();
    (r.start as u32, r.end as u32)
}

fn push_children_rev<'t, 'g>(stack: &mut Vec<NodeRef<'t, 'g>>, node: NodeRef<'t, 'g>) {
    let mut kids: Vec<_> = node.children().collect();
    kids.reverse();
    stack.extend(kids);
}

fn child_of_kind<'t, 'g>(node: NodeRef<'t, 'g>, kind: &str) -> Option<NodeRef<'t, 'g>> {
    node.children().find(|c| c.kind() == kind)
}

fn find_first<'t, 'g>(
    node: NodeRef<'t, 'g>,
    pred: impl Fn(NodeRef<'t, 'g>) -> bool,
) -> Option<NodeRef<'t, 'g>> {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if pred(cur) {
            return Some(cur);
        }
        push_children_rev(&mut stack, cur);
    }
    None
}

fn collect_identifiers_vec(node: NodeRef<'_, '_>) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let kind = cur.kind();
        if is_string_kind(kind) {
            continue;
        }
        if is_ident_kind(kind) {
            let t = node_text(cur).trim();
            if !t.is_empty() && !out.iter().any(|s| s == t) {
                out.push(t.to_string());
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    out
}

fn is_ident_node(node: NodeRef<'_, '_>) -> bool {
    is_ident_kind(node.kind())
}

fn is_ident_kind(kind: &str) -> bool {
    matches!(
        kind,
        "identifier"
            | "ident"
            | "ordinary_identifier"
            | "identifier_token"
            | "expr_identifier"
            | "variable_name"
            | "preprocessor_identifier"
    )
}

fn is_string_kind(kind: &str) -> bool {
    matches!(
        kind,
        "string"
            | "raw_string"
            | "byte_string"
            | "bytes_string"
            | "string_literal"
            | "double_quoted_string"
            | "single_quoted_string"
            | "template_string"
            | "quoted_template"
            | "expr_string"
            | "raw_string_literal"
            | "multiline_string_literal"
            | "single_string"
            | "char"
            | "char_literal"
    )
}

fn is_literal_kind(kind: &str) -> bool {
    is_string_kind(kind)
        || matches!(
            kind,
            "integer"
                | "int"
                | "float"
                | "number"
                | "number_literal"
                | "numeric_lit"
                | "expr_number"
                | "boolean"
                | "bool_lit"
                | "expr_boolean"
                | "true"
                | "false"
                | "keyword_true"
                | "keyword_false"
                | "True"
                | "False"
                | "null"
                | "None"
                | "nil"
        )
}

fn first_non_empty_child_text<'t>(node: NodeRef<'t, '_>) -> &'t str {
    node.children()
        .map(node_text)
        .map(str::trim)
        .find(|s| !s.is_empty())
        .unwrap_or("")
}

fn is_if_node(node: NodeRef<'_, '_>) -> bool {
    let kind = node.kind();
    if matches!(
        kind,
        "if_statement"
            | "if_expression"
            | "matched_if_statement"
            | "unmatched_if_statement"
            | "selection_statement"
    ) {
        return true;
    }
    matches!(
        kind,
        "open_statement" | "matched_statement" | "closed_statement" | "simple_statement"
    ) && first_non_empty_child_text(node) == "if"
}

fn is_switch_node(node: NodeRef<'_, '_>) -> bool {
    let kind = node.kind();
    if matches!(
        kind,
        "switch_statement" | "match_expression" | "case_expression"
    ) {
        return true;
    }
    matches!(
        kind,
        "open_statement" | "matched_statement" | "closed_statement" | "simple_statement"
    ) && matches!(first_non_empty_child_text(node), "switch" | "match")
}

fn is_loop_node(node: NodeRef<'_, '_>) -> bool {
    let kind = node.kind();
    if matches!(
        kind,
        "while_statement"
            | "while_expression"
            | "for_statement"
            | "for_expression"
            | "unmatched_for_statement"
            | "foreach_statement"
            | "iteration_statement"
            | "do_statement"
            | "loop_expression"
    ) {
        return true;
    }
    matches!(
        kind,
        "open_statement" | "matched_statement" | "closed_statement" | "simple_statement"
    ) && matches!(first_non_empty_child_text(node), "while" | "for" | "do")
}

fn is_return_node(node: NodeRef<'_, '_>) -> bool {
    let kind = node.kind();
    if matches!(
        kind,
        "return_statement" | "return_stmt" | "return_expression"
    ) {
        return true;
    }
    if kind == "jump_statement" && node_text(node).trim_start().starts_with("return") {
        return true;
    }
    if kind == "simple_statement" {
        return node
            .children()
            .next()
            .is_some_and(|c| c.kind() == "return" || node_text(c).trim() == "return");
    }
    false
}

fn is_block_container(kind: &str) -> bool {
    matches!(
        kind,
        "block"
            | "statement_block"
            | "compound_statement"
            | "suite"
            | "strict_suite"
            | "brace_group"
            | "method_body"
            | "member_body"
            | "block_expression"
    )
}

fn is_stmt_wrapper_kind(kind: &str) -> bool {
    is_block_container(kind)
        || matches!(
            kind,
            "statements"
                | "statement_list"
                | "statement_sequence"
                | "statements_body"
                | "statements_open"
                | "statements_sep"
                | "statement"
                | "nonempty_statement"
                | "matched_statement"
                | "unconditional_matched_statement"
                | "unmatched_statement"
                | "control_statement"
                | "non_control_statement"
                | "non_if_statement"
                | "block_items"
                | "block_item_list"
                | "simple_statement"
                | "small_statements"
                | "closed_statement"
                | "open_statement"
                | "statement_node"
                | "block_tail"
                | "block_continuation"
        )
}

fn is_php_echo_node(node: NodeRef<'_, '_>) -> bool {
    let kind = node.kind();
    matches!(kind, "echo_statement" | "short_echo_statement")
        || (matches!(kind, "statement" | "statement_node" | "non_if_statement")
            && first_non_empty_child_text(node) == "echo")
}

fn flatten_stmt_wrappers<'t, 'g>(root: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if is_stmt_wrapper_kind(cur.kind())
            && !is_return_node(cur)
            && !is_if_node(cur)
            && !is_switch_node(cur)
            && !is_loop_node(cur)
            && !is_php_echo_node(cur)
            && !is_py_assignment_wrapper(cur)
        {
            push_children_rev(&mut stack, cur);
        } else {
            out.push(cur);
        }
    }
    out
}

fn is_list_spine(kind: &str) -> bool {
    matches!(
        kind,
        "items"
            | "statements"
            | "stmt_list"
            | "statement_list"
            | "statement_sequence"
            | "statements_body"
            | "statements_open"
            | "statements_sep"
            | "top_items"
            | "top_level_items"
            | "type_declarations"
            | "class_members"
            | "class_members_body"
            | "class_body"
            | "declaration_list"
            | "namespace_members"
            | "members"
            | "body_items"
            | "block_items"
            | "body_tail"
            | "small_statements"
            | "block_continuation"
            | "block_item_list"
    )
}

fn flatten_spine<'t, 'g>(root: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if is_list_spine(cur.kind()) {
            push_children_rev(&mut stack, cur);
        } else {
            out.push(cur);
        }
    }
    out
}

fn is_punct_or_keyword_leaf(node: NodeRef<'_, '_>) -> bool {
    if node.children().next().is_some() {
        return false;
    }
    let t = node_text(node).trim();
    t.is_empty()
        || matches!(
            t,
            "{" | "}" | ";" | ":" | "," | "(" | ")" | "pass" | "break" | "continue"
        )
}

fn unquote_string(raw: &str) -> String {
    let s = raw.trim();
    let s = s.trim_start_matches(['b', 'B', 'r', 'R', 'f', 'F', 'u', 'U']);
    if let Some(inner) = s
        .strip_prefix("\"\"\"")
        .and_then(|t| t.strip_suffix("\"\"\""))
    {
        return inner.to_string();
    }
    if let Some(inner) = s.strip_prefix("'''").and_then(|t| t.strip_suffix("'''")) {
        return inner.to_string();
    }
    for q in ['"', '\'', '`'] {
        if let Some(inner) = s.strip_prefix(q).and_then(|t| t.strip_suffix(q)) {
            return inner.to_string();
        }
    }
    s.to_string()
}

fn truncate_text(s: &str, max: usize) -> String {
    if s.len() <= max {
        s.to_string()
    } else {
        let mut end = max;
        while end > 0 && !s.is_char_boundary(end) {
            end -= 1;
        }
        format!("{}...", &s[..end])
    }
}
