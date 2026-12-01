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
    BIN_MUL, BIN_NE, BIN_OR, BIN_SUB, BIN_XOR, CONST_TOP_VAL, HAZ_CMDI, HAZ_HEADER, HAZ_LOGI,
    HAZ_PATH, HAZ_REDIRECT, HAZ_SQLI, HAZ_SSRF, HAZ_TRUSTBOUND, HAZ_XSS, MAPLE_ARG_NONE,
    MAPLE_MAX_PARAMS, MAPLE_NO_BLOCK, MapleBlock, MapleCharSet128, MapleInst, OP_ARG,
    OP_BRANCH_CONST, OP_CALL_SUMMARY, OP_CHARSET_GUARD, OP_CHARSET_INTERSECT, OP_CONST_BINOP,
    OP_COPY, OP_GUARD_SANITIZE, OP_KILL, OP_LOAD_KEY, OP_MERGE, OP_NOP, OP_RETURN, OP_SANITIZE,
    OP_SINK, OP_SOURCE, OP_STORE_FIELD_SUMMARY, OP_STORE_KEY, OP_TYPESTATE, TS_COOKIE_NO_SECURE,
    TS_DESER_SAFE, TS_MAYBE_NULL, TS_OP_CHECK, TS_OP_CLEAR, TS_OP_SET, TS_XML_UNSAFE, fnv1a_56,
    pack_const_int, pack_const_str, param_tag_bit,
};

use crate::{catalog, charset, mnet};

/// Sentinel injected into reconstructed sink templates wherever a dynamic/tainted value appears.
pub const TAINT_SENTINEL: &str = "__MAPLE_TAINT__";

// -----------------------------------------------------------------------------
// Public Output Types
// -----------------------------------------------------------------------------

/// Tracked taint provenance written into a class field inside a constructor or setter.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FieldFlow {
    /// 0-based constructor/setter parameter index that flowed into this field, if any.
    pub from_ctor_param: Option<u8>,
    /// Source provenance bitmask written into this field (e.g. `BIT_HTTP_PARAM | ALL_INJECTION_HAZ`).
    pub source_mask: u64,
}

/// Directed subtyping edge (`child` extends/implements `parent`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeHierarchy {
    pub child: String,
    pub parent: String,
}

/// A lowered source file containing imports, types, functions, and direct AST findings.
#[derive(Clone, Debug)]
pub struct LoweredFile {
    pub file_id: u32,
    pub path: String,
    pub language: &'static str,
    pub package_or_module: Option<String>,
    pub imports: Vec<FileImport>,
    pub classes: Vec<String>,
    /// Class field provenance written in constructors & setters: `(class_name, field_name) -> FieldFlow`.
    pub class_fields: HashMap<(String, String), FieldFlow>,
    /// Extracted inheritance / interface / trait implementation edges.
    pub hierarchies: Vec<TypeHierarchy>,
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
    /// `true` when this function/method has a concrete body (`false` for abstract/interface decls).
    pub has_body: bool,
    /// Concrete class names returned by this function (e.g. `return new Impl()` -> `["Impl"]`).
    pub factory_returns: Vec<String>,
    pub decorators: Vec<String>,
    pub blocks: Vec<MapleBlock>,
    pub insts: Vec<MapleInst>,
    /// Exact `(start_byte, end_byte)` in source for every instruction in `insts`.
    pub inst_spans: Vec<(u32, u32)>,
    /// Reconstructed sink templates for secondary assembly parsing (SQL/Bash/HTML).
    pub sink_templates: Vec<SinkTemplate>,
    /// Inter-procedural call sites awaiting resolution by `link_workspace`.
    pub call_sites: Vec<PendingCallSite>,
    /// Deduplicated 128-bit ASCII character-set masks referenced by `OP_CHARSET_*` instructions.
    pub charset_masks: Vec<MapleCharSet128>,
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
    /// Declared or inferred static type name of `receiver_name`, if known (e.g. `UserService`).
    pub receiver_type: Option<String>,
    pub method_name: String,
    pub receiver_var: Option<u16>,
    pub arg_vars: Vec<u16>,
    pub ret_var: u16,
    pub arg_param_map: [u8; MAPLE_MAX_PARAMS],
    pub arg_sanitize_mask: u64,
    pub ret_reaches_caller_ret: bool,
    pub start_byte: u32,
    pub end_byte: u32,
    /// Index of the callsite in the same function whose return value produced `receiver_var`
    /// (e.g. `svc = Factory.create(); svc.process(x)`), used by CHA factory dispatch.
    pub(crate) receiver_source_call: Option<usize>,
    /// Instruction indices of speculative secondary-sink `OP_SINK` or MNET `OP_SINK`/`OP_SOURCE`/`OP_MERGE`
    /// emitted for unresolved external calls; neutralized to `OP_NOP` by the linker if resolved internally.
    pub(crate) speculative_sink_insts: Vec<u32>,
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
        class_fields: HashMap::new(),
        hierarchies: Vec::new(),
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
            let mut class_fields: Vec<HashMap<String, String>> = Vec::new();
            walk_top_level(
                &mut file,
                &mut top_builder,
                &mut route_handlers,
                &mut class_stack,
                &mut class_fields,
                root,
                &[],
                0,
            );
        }
    }

    // Emit synthetic `<top_level>` function if top-level code produced any instructions,
    // and always flush nested functions (e.g. inline route lambdas) and direct findings.
    if top_builder.has_instructions() {
        let (top_fn, nested, direct) = top_builder.finish(file.functions.len() as u32);
        file.direct_findings.extend(direct);
        file.functions.extend(nested);
        file.functions.push(top_fn);
    } else {
        file.direct_findings.extend(top_builder.direct_findings);
        file.functions.extend(top_builder.nested_functions);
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
    parent_var: Option<u16>,
    clear_mask: u64,
    charset_mask: Option<MapleCharSet128>,
    clear_typestate: u64,
    on_true: bool,
}

#[derive(Clone)]
struct FlowSnapshot {
    var_const_str: HashMap<u16, String>,
    var_const_int: HashMap<u16, i64>,
    var_list_items: HashMap<u16, Vec<u16>>,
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
    is_constructor: bool,
    has_body: bool,
    in_condition: bool,
    decorators: Vec<String>,
    param_names: Vec<String>,
    factory_returns: Vec<String>,
    class_field_flows: HashMap<(String, String), FieldFlow>,
    written_class_fields: HashMap<(String, String), FieldFlow>,
    var_source_mask: HashMap<u16, u64>,
    var_attached_callbacks: HashMap<u16, Vec<String>>,
    blocks: Vec<MapleBlock>,
    block_insts: Vec<Vec<(MapleInst, (u32, u32))>>,
    terminated: Vec<bool>,
    cur_block: u32,
    var_ids: HashMap<String, u16>,
    var_types: HashMap<String, String>,
    var_param_origin: HashMap<u16, u8>,
    var_sanitize_mask: HashMap<u16, u64>,
    var_const_str: HashMap<u16, String>,
    var_const_int: HashMap<u16, i64>,
    var_list_items: HashMap<u16, Vec<u16>>,
    var_regex_charset: HashMap<u16, MapleCharSet128>,
    var_allowlist_charset: HashMap<u16, MapleCharSet128>,
    derived_from: HashMap<u16, u16>,
    url_derived_vars: HashSet<u16>,
    path_vars: HashSet<u16>,
    xml_parser_vars: HashSet<u16>,
    safe_deser_vars: HashSet<u16>,
    cookie_vars: HashSet<u16>,
    maybe_null_vars: HashSet<u16>,
    buffer_vars: HashSet<u16>,
    pydantic_field_charsets: HashMap<String, MapleCharSet128>,
    var_template_str: HashMap<u16, String>,
    var_from_call: HashMap<u16, usize>,
    var_lambda_fn: HashMap<String, String>,
    tmp_lambda_fn: HashMap<u16, String>,
    config_parser_vars: HashSet<u16>,
    charset_masks: Vec<MapleCharSet128>,
    charset_mask_map: HashMap<MapleCharSet128, u64>,
    break_targets: Vec<u32>,
    continue_targets: Vec<u32>,
    next_var: u16,
    sink_templates: Vec<SinkTemplate>,
    call_sites: Vec<PendingCallSite>,
    direct_findings: Vec<DirectFinding>,
    nested_functions: Vec<LoweredFunction>,
    template_locs: Vec<(usize, u32, usize)>,
    call_locs: Vec<(usize, u32, usize)>,
    speculative_sink_locs: Vec<(usize, u32, usize)>,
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
            is_constructor: false,
            has_body: true,
            in_condition: false,
            decorators,
            param_names: Vec::new(),
            factory_returns: Vec::new(),
            class_field_flows: HashMap::new(),
            written_class_fields: HashMap::new(),
            var_source_mask: HashMap::new(),
            var_attached_callbacks: HashMap::new(),
            blocks: vec![MapleBlock::default()],
            block_insts: vec![Vec::new()],
            terminated: vec![false],
            cur_block: 0,
            var_ids: HashMap::new(),
            var_types: HashMap::new(),
            var_param_origin: HashMap::new(),
            var_sanitize_mask: HashMap::new(),
            var_const_str: HashMap::new(),
            var_const_int: HashMap::new(),
            var_list_items: HashMap::new(),
            var_regex_charset: HashMap::new(),
            var_allowlist_charset: HashMap::new(),
            derived_from: HashMap::new(),
            url_derived_vars: HashSet::new(),
            path_vars: HashSet::new(),
            xml_parser_vars: HashSet::new(),
            safe_deser_vars: HashSet::new(),
            cookie_vars: HashSet::new(),
            maybe_null_vars: HashSet::new(),
            buffer_vars: HashSet::new(),
            pydantic_field_charsets: HashMap::new(),
            var_template_str: HashMap::new(),
            var_from_call: HashMap::new(),
            var_lambda_fn: HashMap::new(),
            tmp_lambda_fn: HashMap::new(),
            config_parser_vars: HashSet::new(),
            charset_masks: Vec::new(),
            charset_mask_map: HashMap::new(),
            break_targets: Vec::new(),
            continue_targets: Vec::new(),
            next_var: 0,
            sink_templates: Vec::new(),
            call_sites: Vec::new(),
            direct_findings: Vec::new(),
            nested_functions: Vec::new(),
            template_locs: Vec::new(),
            call_locs: Vec::new(),
            speculative_sink_locs: Vec::new(),
        }
    }

    fn intern_charset_mask(&mut self, cs: MapleCharSet128) -> u64 {
        if let Some(&idx) = self.charset_mask_map.get(&cs) {
            return idx;
        }
        let idx = self.charset_masks.len() as u64;
        self.charset_masks.push(cs);
        self.charset_mask_map.insert(cs, idx);
        idx
    }

    fn record_derived_from(&mut self, child: u16, parent: u16) {
        if child == parent {
            return;
        }
        let root = self.derived_from.get(&parent).copied().unwrap_or(parent);
        if root != child {
            self.derived_from.insert(child, root);
        }
    }

    fn root_parent_var(&self, var_id: u16) -> Option<u16> {
        self.derived_from.get(&var_id).copied()
    }

    fn snapshot_flow_state(&self) -> FlowSnapshot {
        FlowSnapshot {
            var_const_str: self.var_const_str.clone(),
            var_const_int: self.var_const_int.clone(),
            var_list_items: self.var_list_items.clone(),
        }
    }

    fn restore_flow_state(&mut self, snap: &FlowSnapshot) {
        self.var_const_str = snap.var_const_str.clone();
        self.var_const_int = snap.var_const_int.clone();
        self.var_list_items = snap.var_list_items.clone();
    }

    fn join_flow_states(&mut self, a: &FlowSnapshot, b: &FlowSnapshot) {
        let mut strs = HashMap::new();
        for (k, va) in &a.var_const_str {
            if b.var_const_str.get(k) == Some(va) {
                strs.insert(*k, va.clone());
            }
        }
        let mut ints = HashMap::new();
        for (k, va) in &a.var_const_int {
            if b.var_const_int.get(k) == Some(va) {
                ints.insert(*k, *va);
            }
        }
        let mut lists = HashMap::new();
        for (k, va) in &a.var_list_items {
            if b.var_list_items.get(k) == Some(va) {
                lists.insert(*k, va.clone());
            }
        }
        self.var_const_str = strs;
        self.var_const_int = ints;
        self.var_list_items = lists;
    }

    fn record_var_type(&mut self, var_name: &str, raw_type: &str) {
        let norm = normalize_var_name(self.language, var_name);
        if let Some(clean_ty) = normalize_type_name(raw_type)
            && !norm.is_empty()
        {
            self.var_types.insert(norm, clean_ty);
        }
    }

    fn seed_class_fields(&mut self, class_fields: &[HashMap<String, String>]) {
        for map in class_fields {
            for (fname, ftype) in map {
                self.var_types.insert(fname.clone(), ftype.clone());
                self.var_types
                    .insert(format!("this.{fname}"), ftype.clone());
                self.var_types
                    .insert(format!("self.{fname}"), ftype.clone());
            }
        }
    }

    fn lookup_var_type(&self, receiver: Option<&str>) -> Option<String> {
        let r = receiver?.trim();
        if r.is_empty() {
            return None;
        }
        let norm = normalize_var_name(self.language, r);
        if let Some(ty) = self.var_types.get(&norm) {
            return Some(ty.clone());
        }
        if let Some(leaf) = norm.rsplit(['.', ':', '>']).next()
            && let Some(ty) = self.var_types.get(leaf)
        {
            return Some(ty.clone());
        }
        None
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
        self.var_const_int.insert(dst, val);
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
        if let Some(&n) = self.var_const_int.get(&src) {
            self.var_const_int.insert(dst, n);
        } else {
            self.var_const_int.remove(&dst);
        }
        if let Some(items) = self.var_list_items.get(&src).cloned() {
            self.var_list_items.insert(dst, items);
        } else {
            self.var_list_items.remove(&dst);
        }
        if let Some(&cs) = self.var_regex_charset.get(&src) {
            self.var_regex_charset.insert(dst, cs);
        } else {
            self.var_regex_charset.remove(&dst);
        }
        if let Some(&cs) = self.var_allowlist_charset.get(&src) {
            self.var_allowlist_charset.insert(dst, cs);
        } else {
            self.var_allowlist_charset.remove(&dst);
        }
        if let Some(&parent) = self.derived_from.get(&src) {
            if parent != dst {
                self.derived_from.insert(dst, parent);
            }
        } else {
            self.derived_from.remove(&dst);
        }
        if self.url_derived_vars.contains(&src) {
            self.url_derived_vars.insert(dst);
        } else {
            self.url_derived_vars.remove(&dst);
        }
        if self.path_vars.contains(&src) {
            self.path_vars.insert(dst);
        } else {
            self.path_vars.remove(&dst);
        }
        if self.xml_parser_vars.contains(&src) {
            self.xml_parser_vars.insert(dst);
        } else {
            self.xml_parser_vars.remove(&dst);
        }
        if self.safe_deser_vars.contains(&src) {
            self.safe_deser_vars.insert(dst);
        } else {
            self.safe_deser_vars.remove(&dst);
        }
        if self.cookie_vars.contains(&src) {
            self.cookie_vars.insert(dst);
        } else {
            self.cookie_vars.remove(&dst);
        }
        if self.maybe_null_vars.contains(&src) {
            self.maybe_null_vars.insert(dst);
        } else {
            self.maybe_null_vars.remove(&dst);
        }
        if self.buffer_vars.contains(&src) {
            self.buffer_vars.insert(dst);
        } else {
            self.buffer_vars.remove(&dst);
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
        if let Some(&sm) = self.var_source_mask.get(&src) {
            self.var_source_mask.insert(dst, sm);
        } else {
            self.var_source_mask.remove(&dst);
        }
        if let Some(cbs) = self.var_attached_callbacks.get(&src).cloned() {
            self.var_attached_callbacks.insert(dst, cbs);
        } else {
            self.var_attached_callbacks.remove(&dst);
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
        let sm = self.var_source_mask.get(&lhs).copied().unwrap_or(0)
            | self.var_source_mask.get(&rhs).copied().unwrap_or(0);
        if sm != 0 {
            self.var_source_mask.insert(dst, sm);
        }
        self.var_const_str.remove(&dst);
        self.var_const_int.remove(&dst);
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

    fn record_class_field_flow(&mut self, field_name: &str, flow: FieldFlow) {
        if let Some(ref cls) = self.class_name {
            let key = (cls.clone(), field_name.to_string());
            merge_field_flow(&mut self.class_field_flows, key.clone(), flow);
            merge_field_flow(&mut self.written_class_fields, key, flow);
        }
    }

    fn record_factory_return_type(&mut self, ty: &str) {
        if let Some(clean) = normalize_type_name(ty)
            && !is_non_factory_builtin_type(&clean)
            && !self.factory_returns.contains(&clean)
        {
            self.factory_returns.push(clean);
        }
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
            if let Some(clean_ty) = extract_param_type_name(&norm, ptype) {
                self.var_types.insert(norm.clone(), clean_ty);
            }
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
                if entry_taint != 0 {
                    tag_bit | entry_taint
                } else if tag_bit != 0 {
                    // Seed non-source params on entrypoint-signature helpers (e.g.,
                    // `doSomething(HttpServletRequest req, String param)`) with symbolic
                    // hazard bits (without `ALL_SOURCE_BITS`) so Pass 1 computes exact
                    // inter-procedural summaries while Pass 3 never false-positives!
                    ALL_INJECTION_HAZ | tag_bit
                } else {
                    0
                }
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
                if (mask & maple_abi::ALL_SOURCE_BITS) != 0 {
                    self.var_source_mask
                        .insert(v, mask & !maple_abi::PARAM_TAG_MASK);
                }
            }
            if catalog::is_request_handle_param(&norm, ptype) {
                self.var_source_mask
                    .entry(v)
                    .and_modify(|m| *m |= maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ)
                    .or_insert(maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ);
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

    fn finish(
        mut self,
        func_id: u32,
    ) -> (LoweredFunction, Vec<LoweredFunction>, Vec<DirectFinding>) {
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
        for (cs_idx, blk, local_off) in self.speculative_sink_locs {
            if let Some(&base) = block_offsets.get(blk as usize)
                && let Some(cs) = self.call_sites.get_mut(cs_idx)
            {
                cs.speculative_sink_insts.push((base + local_off) as u32);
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
            has_body: self.has_body,
            factory_returns: self.factory_returns,
            decorators: self.decorators,
            blocks: self.blocks,
            insts,
            inst_spans,
            sink_templates: self.sink_templates,
            call_sites: self.call_sites,
            charset_masks: self.charset_masks,
        };
        (func, self.nested_functions, self.direct_findings)
    }
}

/// Emits unified Maple-3D guard instructions (`OP_GUARD_SANITIZE`, `OP_CHARSET_GUARD` with
/// optional derived-variable back-propagation, and `OP_TYPESTATE(TS_OP_CLEAR)`).
fn emit_guard_spec(fb: &mut FnBuilder<'_>, g: &GuardSpec, span: (u32, u32)) {
    if g.clear_mask != 0 {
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
        if let Some(pvar) = g.parent_var
            && pvar != g.var_id
        {
            fb.emit(
                MapleInst {
                    op: OP_GUARD_SANITIZE,
                    aux: 0,
                    dst: pvar,
                    src1: pvar,
                    src2: 0,
                    imm: g.clear_mask,
                },
                span,
            );
        }
    }
    if let Some(cs) = g.charset_mask {
        let mask_idx = fb.intern_charset_mask(cs);
        if let Some(pvar) = g.parent_var
            && pvar != g.var_id
        {
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_GUARD,
                    aux: 1,
                    dst: pvar,
                    src1: g.var_id,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
        } else {
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_GUARD,
                    aux: 0,
                    dst: 0,
                    src1: g.var_id,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
        }
    }
    if g.clear_typestate != 0 {
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CLEAR,
                dst: g.var_id,
                src1: 0,
                src2: 0,
                imm: g.clear_typestate,
            },
            span,
        );
    }
}

// -----------------------------------------------------------------------------
// Top-Level Structural CST Walker (Python, Java, C#, TS/JS, Go, Rust, PHP, C/C++, Bash)
// -----------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn walk_top_level<'t, 'g>(
    file: &mut LoweredFile,
    top: &mut FnBuilder<'_>,
    route_handlers: &mut HashSet<String>,
    class_stack: &mut Vec<String>,
    class_fields: &mut Vec<HashMap<String, String>>,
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
                class_fields,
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
                    class_fields,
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

    // Java / C# field declarations inside a class: record field types for sink & linker resolution
    if kind == "field_declaration" {
        if let Some(fields_map) = class_fields.last_mut() {
            record_typed_decl_into(node, fields_map);
        }
        return;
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
        if kind == "class_member" && matches!(file.language, "typescript" | "javascript") {
            if find_first(node, |n| n.kind() == "runtime_parameters").is_some() {
                lower_function_node(
                    file,
                    route_handlers,
                    class_stack,
                    class_fields,
                    &top.pydantic_field_charsets,
                    node,
                    &merged_decs,
                );
                return;
            }
            // Otherwise it may be a typed TS class field (`private svc: UserService;`)
            if let Some(fields_map) = class_fields.last_mut() {
                record_ts_field_member(node, fields_map);
            }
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
                    class_fields,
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
        for h in extract_type_hierarchies(file.language, &cname, node) {
            if !file.hierarchies.contains(&h) {
                file.hierarchies.push(h);
            }
        }
        prescan_class_field_flows(file.language, &cname, node, &mut file.class_fields);
        if file.language == "python" {
            extract_pydantic_field_patterns(&cname, node, &mut top.pydantic_field_charsets);
        }
        class_stack.push(cname);
        class_fields.push(HashMap::new());
        for child in node.children() {
            walk_top_level(
                file,
                top,
                route_handlers,
                class_stack,
                class_fields,
                child,
                &[],
                depth + 1,
            );
        }
        class_fields.pop();
        class_stack.pop();
        return;
    }

    // Functions / Methods
    if is_function_node(file.language, node) {
        lower_function_node(
            file,
            route_handlers,
            class_stack,
            class_fields,
            &top.pydantic_field_charsets,
            node,
            pending_decs,
        );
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
    if is_executable_statement_kind(file.language, kind)
        || is_php_echo_node(node)
        || is_if_node(node)
        || is_switch_node(node)
        || is_loop_node(node)
    {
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
            class_fields,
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
        | "switch_expression"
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
        | "s_assign"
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

#[allow(clippy::too_many_arguments)]
fn lower_function_node<'t, 'g>(
    file: &mut LoweredFile,
    route_handlers: &mut HashSet<String>,
    class_stack: &[String],
    class_fields: &[HashMap<String, String>],
    pydantic_patterns: &HashMap<String, MapleCharSet128>,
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
    let is_ctor = node.kind() == "constructor_declaration"
        || matches!(
            name.as_str(),
            "constructor" | "__init__" | "__construct" | "initialize" | "init"
        )
        || (class_name.as_deref() == Some(name.as_str())
            && matches!(file.language, "java" | "csharp" | "cpp"));
    let has_body = body_opt.is_some_and(|b| !is_abstract_or_stub_body(file.language, b));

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
    fb.source = "";
    fb.is_constructor = is_ctor;
    fb.has_body = has_body;
    fb.class_field_flows = file.class_fields.clone();
    fb.pydantic_field_charsets = pydantic_patterns.clone();
    fb.seed_class_fields(class_fields);
    fb.seed_params(&params, has_route_dec);

    if let Some(body) = body_opt {
        scan_route_registration(body, route_handlers);
        if file.language == "rust" {
            lower_rust_fn_body(&mut fb, body, 0);
        } else {
            lower_stmt(&mut fb, body, 0);
        }
    }

    // Constructors implicitly return `this`/`self` so `new Wrapper(param)` propagates field taint
    // to the constructed instance variable!
    if fb.is_constructor && !fb.is_cur_terminated() {
        let self_name = if matches!(fb.language, "python" | "ruby" | "swift") {
            "self"
        } else {
            "this"
        };
        let this_var = fb.get_or_alloc_var(self_name);
        emit_return_inst(&mut fb, this_var, span);
    }

    let written_fields = std::mem::take(&mut fb.written_class_fields);
    for (k, flow) in written_fields {
        merge_field_flow(&mut file.class_fields, k, flow);
    }

    let (func, nested, direct) = fb.finish(file.functions.len() as u32);
    file.direct_findings.extend(direct);
    file.functions.push(func);
    file.functions.extend(nested);
}

fn lower_nested_function(
    parent_fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    decorators: &[String],
) {
    let Some((name, params, body_opt)) = extract_function_parts(parent_fb.language, node) else {
        return;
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
    let is_entry =
        catalog::is_entrypoint_signature(parent_fb.language, &name, &params, &all_decorators);
    let qualified_name = format!("{}.{name}", parent_fb.qualified_name);
    let span = node_span(node);

    // Closure factory taint propagation: if a non-entrypoint nested function captures outer
    // variables from `parent_fb`, merge their taint into the closure variable `name` in
    // `parent_fb` so returning or invoking the closure preserves captured taint!
    if !is_entry && let Some(body) = body_opt {
        let inner_param_set: HashSet<String> = params
            .iter()
            .map(|(p, _)| normalize_var_name(parent_fb.language, p))
            .collect();
        let captured_vars: Vec<u16> = collect_identifiers_vec(body)
            .into_iter()
            .filter_map(|id| {
                let norm = normalize_var_name(parent_fb.language, &id);
                if inner_param_set.contains(&norm) || norm == name {
                    return None;
                }
                parent_fb.var_ids.get(&norm).copied()
            })
            .collect();
        if !captured_vars.is_empty() {
            let fn_var = parent_fb.get_or_alloc_var(&name);
            for cap_v in captured_vars {
                parent_fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: fn_var,
                        src1: fn_var,
                        src2: cap_v,
                        imm: 0,
                    },
                    span,
                );
                parent_fb.emit_merge_metadata(fn_var, fn_var, cap_v);
            }
        }
    }

    let mut child_fb = FnBuilder::new(
        "",
        parent_fb.language,
        parent_fb.file_id,
        name,
        qualified_name,
        parent_fb.class_name.clone(),
        span,
        is_entry,
        all_decorators,
    );
    child_fb.var_types = parent_fb.var_types.clone();
    child_fb.pydantic_field_charsets = parent_fb.pydantic_field_charsets.clone();
    child_fb.seed_params(&params, has_route_dec);
    if let Some(body) = body_opt {
        if parent_fb.language == "rust" {
            lower_rust_fn_body(&mut child_fb, body, 0);
        } else {
            lower_stmt(&mut child_fb, body, 0);
        }
    }
    let (func, nested, direct) = child_fb.finish(0);
    parent_fb.direct_findings.extend(direct);
    parent_fb.nested_functions.push(func);
    parent_fb.nested_functions.extend(nested);
}

/// Extracts Pydantic `Field(pattern=r"...")` / `Field(regex=r"...")` constraints from a Python
/// class definition and compiles them into `MapleCharSet128` entries keyed by `Class.field` and `field`.
fn extract_pydantic_field_patterns(
    class_name: &str,
    class_node: NodeRef<'_, '_>,
    out: &mut HashMap<String, MapleCharSet128>,
) {
    let mut stack = vec![class_node];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if matches!(ck, "annotated_assignment" | "assignment") {
            let txt = node_text(cur);
            if txt.contains("Field(") || txt.contains("constr(") {
                let field_name = cur
                    .children()
                    .next()
                    .and_then(|lhs| find_first(lhs, is_ident_node))
                    .map(|id| node_text(id).trim().to_string());
                if let Some(fname) = field_name
                    && let Some(pat) = extract_pattern_kwarg(txt)
                    && let Some(cs) = charset::compile_regex_charset(&pat)
                {
                    out.insert(format!("{class_name}.{fname}"), cs);
                    out.insert(fname, cs);
                }
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
}

fn extract_pattern_kwarg(text: &str) -> Option<String> {
    for key in ["pattern=", "pattern =", "regex=", "regex ="] {
        if let Some(pos) = text.find(key) {
            let rest = text[pos + key.len()..].trim_start();
            let after_prefix = rest.trim_start_matches(['r', 'R', 'u', 'U']);
            let quote = after_prefix.chars().next()?;
            if matches!(quote, '"' | '\'') {
                let inner = &after_prefix[1..];
                let mut escaped = false;
                for (idx, ch) in inner.char_indices() {
                    if escaped {
                        escaped = false;
                        continue;
                    }
                    if ch == '\\' {
                        escaped = true;
                        continue;
                    }
                    if ch == quote {
                        return Some(inner[..idx].to_string());
                    }
                }
            }
        }
    }
    None
}

/// Lowers a Rust function body block, emitting an implicit `OP_RETURN` for a trailing
/// expression (`block_tail` or final semicolon-less expression) if the block did not
/// already terminate with `return`.
fn lower_rust_fn_body(fb: &mut FnBuilder<'_>, body: NodeRef<'_, '_>, depth: u32) {
    let mut tail_node = None;
    for child in body.children() {
        if fb.is_cur_terminated() {
            break;
        }
        let ck = child.kind();
        let ct = node_text(child).trim();
        if matches!(ct, "{" | "}" | "") {
            continue;
        }
        if ck == "block_tail" {
            tail_node = Some(child);
            continue;
        }
        lower_stmt(fb, child, depth + 1);
    }
    if !fb.is_cur_terminated()
        && let Some(tail) = tail_node
    {
        let inner_tail = unwrap_transparent_expr(tail);
        if is_if_node(inner_tail)
            || is_switch_node(inner_tail)
            || is_loop_node(inner_tail)
            || is_return_node(inner_tail)
        {
            lower_stmt(fb, inner_tail, depth + 1);
        } else {
            let span = node_span(tail);
            record_factory_return_from_expr(fb, tail);
            let rv = lower_expr(fb, tail, depth + 1);
            emit_return_inst(fb, rv, span);
        }
    }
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
            // Skip leading decorators/modifiers so `@Get('/x') find(...)` extracts `find`, not `Get`.
            let name_node = node
                .children()
                .filter(|c| !c.kind().contains("decorator") && !c.kind().contains("modifier"))
                .find_map(|c| {
                    if c.kind() == "identifier_token" {
                        Some(c)
                    } else if matches!(c.kind(), "identifier" | "identifier_name" | "property_name")
                    {
                        find_first(c, |n| n.kind() == "identifier_token")
                    } else {
                        None
                    }
                })
                .or_else(|| find_first(node, |n| n.kind() == "identifier_token"))?;
            let name = node_text(name_node).trim().to_string();
            let mut params = Vec::new();
            if let Some(pnode) = find_first(node, |n| n.kind() == "runtime_parameters") {
                let mut stack = vec![pnode];
                while let Some(cur) = stack.pop() {
                    if cur.kind() == "parameter" {
                        // Skip parameter decorators (`@Query('id') id: string` -> `id`, NOT `Query`).
                        let id = cur
                            .children()
                            .filter(|c| {
                                !c.kind().contains("decorator") && !c.kind().contains("modifier")
                            })
                            .find_map(|c| find_first(c, |n| n.kind() == "identifier_token"))
                            .or_else(|| find_first(cur, |n| n.kind() == "identifier_token"));
                        if let Some(id) = id {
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
                        // Handle destructuring extractor params like `Form(form): Form<Login>`,
                        // `Query(q): Query<Params>`, `Path(p): Path<String>`, `Json(body): Json<T>`:
                        // extract the inner bound variable name (`form`, `q`, `p`, `body`), NOT the
                        // outer wrapper constructor (`Form`, `Query`, `Path`, `Json`).
                        let bound_id = if let Some(tsp) =
                            find_first(cur, |n| n.kind() == "tuple_struct_pattern")
                        {
                            find_first(tsp, |n| {
                                matches!(n.kind(), "tuple_pattern_tail" | "pattern_list")
                            })
                            .and_then(|inner| {
                                find_first(inner, |n| {
                                    matches!(n.kind(), "identifier" | "ident" | "keyword_self")
                                })
                            })
                        } else {
                            find_first(cur, |n| n.kind() == "pattern").and_then(|pat| {
                                find_first(pat, |n| {
                                    matches!(n.kind(), "identifier" | "ident" | "keyword_self")
                                })
                            })
                        }
                        .or_else(|| {
                            find_first(cur, |n| {
                                matches!(n.kind(), "identifier" | "ident" | "keyword_self")
                            })
                        });
                        if let Some(id) = bound_id {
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
        if let Some(parts) = decompose_call(cur)
            && catalog::is_route_registration_call(&parts.callee_raw)
        {
            for arg in parts.args {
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

    // Nested functions / decorated nested functions (e.g. Flask `@app.route` inside `create_app`):
    // lower into their own `LoweredFunction` so their `return` NEVER terminates the enclosing function!
    if is_function_node(fb.language, node) {
        lower_nested_function(fb, node, &[]);
        return;
    }
    if kind == "decorated_definition" {
        let decs = extract_decorators_from_wrapper(node);
        if let Some(inner_fn) = find_first(node, |n| is_function_node(fb.language, n)) {
            lower_nested_function(fb, inner_fn, &decs);
            return;
        }
    }

    // Nested classes inside method bodies (e.g. Java local `class Test { ... }`):
    // lower their methods as nested functions with `class_name = Some(local_cname)`.
    if matches!(kind, "class_declaration" | "class_definition")
        && let Some(local_cname) = extract_type_name(fb.language, node)
    {
        let prev_class = fb.class_name.replace(local_cname);
        let mut stack = vec![node];
        while let Some(cur) = stack.pop() {
            if cur.byte_range() != node.byte_range() && is_function_node(fb.language, cur) {
                lower_nested_function(fb, cur, &[]);
                continue;
            }
            push_children_rev(&mut stack, cur);
        }
        fb.class_name = prev_class;
        return;
    }

    // Record local variable declared types (`InitialDirContext idc = ...`, `XPath xp = ...`, etc.)
    if matches!(
        kind,
        "local_declaration" | "local_variable_declaration" | "declaration"
    ) {
        record_typed_decl_into(node, &mut fb.var_types);
    }

    // Unwrap block/statement wrapper spines iteratively
    if is_stmt_wrapper_kind(kind)
        && !is_return_node(node)
        && !is_terminating_jump_node(node)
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

    // Terminating jumps (`throw`, `raise`, `break`, `continue`)
    if is_terminating_jump_node(node) {
        lower_terminating_jump(fb, node, depth);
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

    // Python `with expr as var: suite`
    if kind == "with_statement" {
        lower_with_stmt(fb, node, depth);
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
    if let Some(parts) = decompose_call(node) {
        let is_term_call = is_terminating_callee(&parts.callee_raw);
        let _ = lower_call_expr(fb, node, parts, node_span(node), depth + 1);
        if is_term_call {
            fb.mark_terminated();
        }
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

fn is_py_aug_assign_kind(kind: &str) -> bool {
    matches!(
        kind,
        "augmented_assignment"
            | "add"
            | "sub"
            | "mul"
            | "div"
            | "mod"
            | "floor_div"
            | "pow"
            | "bit_and"
            | "bit_or"
            | "bit_xor"
            | "lshift"
            | "rshift"
            | "matmul"
    )
}

fn is_py_assignment_wrapper(node: NodeRef<'_, '_>) -> bool {
    node.kind() == "simple_statement"
        && node.children().any(|c| {
            matches!(c.kind(), "assignment" | "annotated_assignment")
                || (is_py_aug_assign_kind(c.kind()) && c.children().count() >= 3)
        })
}

fn lower_with_stmt(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let span = node_span(node);
    // Bind every `with_item` (`expr as target`)
    let mut stack = vec![node];
    let mut suite_node = None;
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if ck == "suite" || ck == "strict_suite" {
            suite_node = Some(cur);
            continue;
        }
        if ck == "with_item" {
            let kids: Vec<_> = cur
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if let Some(as_pos) = kids.iter().position(|c| node_text(*c).trim() == "as") {
                if as_pos > 0 && as_pos + 1 < kids.len() {
                    let expr_var = lower_expr(fb, kids[as_pos - 1], depth + 1);
                    let tgt_txt = node_text(kids[as_pos + 1]).trim();
                    let tgt_name = find_first(kids[as_pos + 1], is_ident_node)
                        .map(|n| node_text(n).trim())
                        .unwrap_or(tgt_txt);
                    if !tgt_name.is_empty() {
                        let dst = fb.get_or_alloc_var(tgt_name);
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: expr_var,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, expr_var);
                    }
                }
            } else if let Some(&first) = kids.first() {
                let _ = lower_expr(fb, first, depth + 1);
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    if let Some(suite) = suite_node {
        lower_stmt(fb, suite, depth + 1);
    }
}

fn emit_return_inst(fb: &mut FnBuilder<'_>, ret_var: u16, span: (u32, u32)) {
    // Route handlers (Flask, FastAPI, NestJS, Ktor, etc.) returning a dynamically constructed
    // HTML template string (or Flask response string built via `+=` / concatenation) directly to
    // the HTTP client constitute an XSS sink.
    if fb.is_entrypoint
        && !fb.var_const_str.contains_key(&ret_var)
        && let Some(tpl) = fb.var_template_str.get(&ret_var).cloned()
        && (looks_like_html_template(&tpl)
            || (fb.language == "python" && tpl.contains(TAINT_SENTINEL)))
    {
        emit_sink_inst(fb, 3, HAZ_XSS, Some("html"), ret_var, span);
    }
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

fn is_terminating_callee(callee_raw: &str) -> bool {
    let lower = callee_raw.trim().to_ascii_lowercase();
    let leaf = lower.rsplit(['.', ':', '>']).next().unwrap_or(&lower);
    matches!(
        lower.as_str(),
        "sys.exit"
            | "os.exit"
            | "os._exit"
            | "process.exit"
            | "system.exit"
            | "flask.abort"
            | "panic!"
            | "unreachable!"
            | "std::process::exit"
    ) || matches!(leaf, "abort" | "halt" | "die" | "exit" | "panic!")
}

fn is_terminating_jump_node(node: NodeRef<'_, '_>) -> bool {
    let kind = node.kind();
    if matches!(
        kind,
        "throw_statement"
            | "throw_expression"
            | "raise_statement"
            | "break_statement"
            | "continue_statement"
            | "break_expression"
            | "continue_expression"
    ) {
        return true;
    }
    if kind == "jump_statement" {
        let t = node_text(node).trim_start();
        return t.starts_with("break") || t.starts_with("continue") || t.starts_with("throw");
    }
    if matches!(
        kind,
        "simple_statement" | "matched_statement" | "closed_statement" | "statement"
    ) {
        let first = first_non_empty_child_text(node);
        return matches!(first, "raise" | "throw" | "break" | "continue");
    }
    false
}

fn lower_terminating_jump(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let first = first_non_empty_child_text(node);
    let kind = node.kind();
    if kind == "break_statement" || kind == "break_expression" || first == "break" {
        if let Some(&target) = fb.break_targets.last() {
            let cur = fb.cur_block;
            fb.connect_fallthrough(cur, target);
        }
        fb.mark_terminated();
        return;
    }
    if kind == "continue_statement" || kind == "continue_expression" || first == "continue" {
        if let Some(&target) = fb.continue_targets.last() {
            let cur = fb.cur_block;
            fb.connect_fallthrough(cur, target);
        }
        fb.mark_terminated();
        return;
    }
    // `throw expr` / `raise expr`: evaluate inner expression then terminate block
    for child in node.children() {
        let t = node_text(child).trim();
        if matches!(t, "raise" | "throw" | ";" | "" | "\n") {
            continue;
        }
        let _ = lower_expr(fb, child, depth + 1);
    }
    fb.mark_terminated();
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
        Some(e) => {
            record_factory_return_from_expr(fb, e);
            lower_expr(fb, e, depth + 1)
        }
        None => fb.emit_unknown_clean(span),
    };
    emit_return_inst(fb, ret_var, span);
}

fn lower_if(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let span = node_span(node);
    let kids: Vec<_> = node.children().collect();

    // Extract optional Go-style init statement (`if init; cond { ... }`), condition, then_body,
    // and optional elif/else branches across all Ironoak grammars.
    let mut init_node = None;
    let mut cond_node = None;
    let mut then_body = None;
    let mut else_nodes = Vec::new();

    // Detect `condition_simple_statement` / `condition_short_var_declaration` or a `";"` separator
    // preceding the actual condition (Go `if err := foo(); err != nil { ... }`).
    let semi_pos = kids.iter().position(|k| node_text(*k).trim() == ";");

    for (i, &ch) in kids.iter().enumerate() {
        let ck = ch.kind();
        let ct = node_text(ch).trim();
        if matches!(
            ct,
            "if" | "elif" | "else" | ":" | ";" | "(" | ")" | "then" | "fi" | ""
        ) {
            continue;
        }
        if ck.contains("elif") || ck.contains("else") {
            else_nodes.push(ch);
            continue;
        }
        if matches!(
            ck,
            "condition_simple_statement" | "condition_short_var_declaration"
        ) || semi_pos.is_some_and(|sp| i < sp)
        {
            if init_node.is_none() {
                init_node = Some(ch);
            }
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

    // Lower Go `if init; cond` init statement BEFORE evaluating the condition!
    if let Some(init) = init_node {
        lower_stmt(fb, init, depth + 1);
    }

    // Handle Rust `if let Pat = expr` (`let_tail` inside `condition_top`)
    let mut if_let_bindings: Vec<(String, u16)> = Vec::new();
    let cond_var = match cond_node {
        Some(c) => {
            if let Some(lt) = find_first(c, |n| n.kind() == "let_tail") {
                if let Some((bound_names, rhs_v)) = lower_rust_let_tail(fb, lt, depth + 1) {
                    for bn in bound_names {
                        if_let_bindings.push((bn, rhs_v));
                    }
                }
                fb.emit_unknown_clean(span)
            } else {
                let prev_cond = fb.in_condition;
                fb.in_condition = true;
                let v = lower_expr(fb, c, depth + 1);
                fb.in_condition = prev_cond;
                v
            }
        }
        None => fb.emit_unknown_clean(span),
    };
    let guards = cond_node
        .map(|c| extract_guard_sanitizers(fb, c))
        .unwrap_or_default();

    let cond_const = fb.var_const_int.get(&cond_var).copied();
    let pre_snap = fb.snapshot_flow_state();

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
    for (bn, rhs_v) in &if_let_bindings {
        let dst = fb.get_or_alloc_var(bn);
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: *rhs_v,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, *rhs_v);
    }
    for g in &guards {
        if g.on_true {
            emit_guard_spec(fb, g, span);
        }
    }
    if let Some(tb) = then_body {
        lower_stmt(fb, tb, depth + 1);
    }
    let then_tail = fb.cur_block;
    let then_term = fb.is_cur_terminated();
    let then_snap = fb.snapshot_flow_state();
    fb.connect_fallthrough(then_tail, merge_blk);

    // False branch (elif / else)
    fb.restore_flow_state(&pre_snap);
    fb.switch_to(else_blk);
    for g in &guards {
        if !g.on_true {
            emit_guard_spec(fb, g, span);
        }
    }
    lower_else_chain(fb, &else_nodes, depth + 1);
    let else_tail = fb.cur_block;
    let else_term = fb.is_cur_terminated();
    let else_snap = fb.snapshot_flow_state();
    fb.connect_fallthrough(else_tail, merge_blk);

    // Soundly join concrete flow state at merge_blk
    if let Some(c) = cond_const {
        if c != 0 {
            fb.restore_flow_state(&then_snap);
        } else {
            fb.restore_flow_state(&else_snap);
        }
    } else if then_term && !else_term {
        fb.restore_flow_state(&else_snap);
    } else if !then_term && else_term {
        fb.restore_flow_state(&then_snap);
    } else {
        fb.join_flow_states(&then_snap, &else_snap);
    }

    fb.switch_to(merge_blk);
}

/// Extracts `(bound_var_names, rhs_var)` from a Rust `let_tail` (`let Ok(x) = expr`).
fn lower_rust_let_tail(
    fb: &mut FnBuilder<'_>,
    lt: NodeRef<'_, '_>,
    depth: u32,
) -> Option<(Vec<String>, u16)> {
    let kids: Vec<_> = lt
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    let eq_pos = kids.iter().position(|k| node_text(*k).trim() == "=")?;
    let pat_node = kids.get(eq_pos.checked_sub(1)?)?;
    let expr_node = kids.get(eq_pos + 1)?;
    let rhs_var = lower_expr(fb, *expr_node, depth + 1);
    let names = extract_rust_pattern_idents(*pat_node);
    Some((names, rhs_var))
}

/// Collects all bound variable identifiers from a Rust pattern (e.g. `(a, b)`, `Ok(v)`, `Some((x, y))`),
/// skipping enum variant / constructor path heads such as `Ok`, `Err`, `Some`, `None`.
fn extract_rust_pattern_idents(pat: NodeRef<'_, '_>) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack = vec![pat];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if ck == "tuple_struct_pattern" {
            // Only recurse into the inner `tuple_pattern_tail` / `pattern_list`, skipping the variant path
            for ch in cur.children() {
                if matches!(ch.kind(), "tuple_pattern_tail" | "pattern_list" | "pattern") {
                    stack.push(ch);
                }
            }
            continue;
        }
        if is_ident_kind(ck) {
            let t = node_text(cur).trim();
            if !t.is_empty()
                && t != "_"
                && !matches!(t, "Ok" | "Err" | "Some" | "None" | "mut" | "ref")
                && !out.iter().any(|s| s == t)
            {
                out.push(t.to_string());
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    out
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
                    emit_guard_spec(fb, g, span);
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
                    emit_guard_spec(fb, g, span);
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
    fb.break_targets.push(merge_blk);
    let pre_snap = fb.snapshot_flow_state();
    let scrut_const_str = fb.var_const_str.get(&scrut_var).cloned();
    let scrut_const_int = fb.var_const_int.get(&scrut_var).copied();
    let mut matched_snap: Option<FlowSnapshot> = None;

    let mut default_case = None;
    let mut normal_cases = Vec::new();
    for c in cases {
        let ct = node_text(c).trim();
        if ct.starts_with("default")
            || ct.starts_with("_ =>")
            || ct.starts_with("_=>")
            || ct.starts_with("case _:")
            || ct.starts_with("case _ ")
        {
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
                // Java `switch_label` wraps `(case) (switch_case_items (switch_case_item ...))`
                if ch.kind() == "switch_label" {
                    pat_node = find_first(ch, |n| {
                        matches!(
                            n.kind(),
                            "switch_case_item" | "case_const_expr" | "case_const_atom"
                        )
                    })
                    .or(Some(ch));
                } else {
                    pat_node = Some(ch);
                }
            } else {
                body_nodes.push(ch);
            }
        }
        let pat_var = match pat_node {
            Some(p) => lower_expr(fb, p, depth + 1),
            None => fb.emit_unknown_clean(cspan),
        };
        let case_matches = match (&scrut_const_str, scrut_const_int) {
            (Some(ss), _) => fb.var_const_str.get(&pat_var).is_some_and(|ps| ps == ss),
            (_, Some(si)) => fb.var_const_int.get(&pat_var).is_some_and(|&pi| pi == si),
            _ => false,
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

        fb.restore_flow_state(&pre_snap);
        fb.switch_to(body_blk);
        for b in body_nodes {
            if fb.is_cur_terminated() {
                break;
            }
            lower_stmt(fb, b, depth + 1);
        }
        if case_matches && matched_snap.is_none() {
            matched_snap = Some(fb.snapshot_flow_state());
        }
        let btail = fb.cur_block;
        fb.connect_fallthrough(btail, merge_blk);

        fb.restore_flow_state(&pre_snap);
        fb.switch_to(next_blk);
    }

    if let Some(def) = default_case {
        for ch in def.children() {
            let t = node_text(ch).trim();
            if matches!(t, "default" | "case" | ":" | "=>" | "_")
                || matches!(ch.kind(), "patterns" | "switch_label")
            {
                continue;
            }
            if fb.is_cur_terminated() {
                break;
            }
            lower_stmt(fb, ch, depth + 1);
        }
        if matched_snap.is_none() && (scrut_const_str.is_some() || scrut_const_int.is_some()) {
            matched_snap = Some(fb.snapshot_flow_state());
        }
    }
    let tail = fb.cur_block;
    fb.connect_fallthrough(tail, merge_blk);
    fb.break_targets.pop();
    if let Some(ms) = matched_snap {
        fb.restore_flow_state(&ms);
    } else {
        // Conservative: keep only constants unchanged across switch
        let cur_snap = fb.snapshot_flow_state();
        fb.join_flow_states(&pre_snap, &cur_snap);
    }
    fb.switch_to(merge_blk);
}

fn lower_try_stmt(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let span = node_span(node);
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

        // Collect exception-dominating validator guards called inside `try` (e.g. `int(x)`,
        // `UUID(x)`, `validate(x)`, Pydantic `Model(field=x)`).
        let mut try_validator_guards = Vec::new();
        for &tn in &try_nodes {
            extract_try_validator_guards(fb, tn, &mut try_validator_guards);
        }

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
        let mut all_catches_terminated = true;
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
            if !fb.is_cur_terminated() {
                all_catches_terminated = false;
            }
            let ctail = fb.cur_block;
            fb.connect_fallthrough(ctail, merge_blk);
        }

        // Switch to fresh merge_blk: if every catch/except terminated, the try-validators
        // dominate the post-try continuation block!
        fb.switch_to(merge_blk);
        if all_catches_terminated {
            for g in &try_validator_guards {
                emit_guard_spec(fb, g, span);
            }
        }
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

/// Scans statements inside a `try` block for throwing validators (`int(x)`, `UUID(x)`,
/// `validate*(x)`, Pydantic schema instantiation `Model(field=x)`) whose validation dominates
/// the post-`try` block whenever every `except`/`catch` terminates.
fn extract_try_validator_guards(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    out: &mut Vec<GuardSpec>,
) {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if let Some(parts) = decompose_call(cur) {
            let callee_lower = parts.callee_raw.to_ascii_lowercase();
            let (_, method) = split_callee(&parts.callee_raw);
            let method_lower = method.to_ascii_lowercase();

            // 1. Built-in throwing parsers/validators (`int(x)`, `float(x)`, `UUID(x)`, `UUID.fromString(x)`)
            if let Some(cs) = charset::charset_for_builtin_sanitizer(&callee_lower)
                && matches!(
                    method_lower.as_str(),
                    "int" | "float" | "uuid" | "fromstring" | "parseint" | "parselong" | "parse"
                )
            {
                for arg in &parts.args {
                    let at = node_text(*arg).trim();
                    if is_simple_ident(at.trim_start_matches('$')) {
                        let v = fb.get_or_alloc_var(at);
                        let pvar = fb.root_parent_var(v);
                        out.push(GuardSpec {
                            var_id: v,
                            parent_var: pvar,
                            clear_mask: ALL_INJECTION_HAZ,
                            charset_mask: Some(cs),
                            clear_typestate: 0,
                            on_true: true,
                        });
                    }
                }
            }
            // 2. Named validator functions (`validate_*(x)`)
            else if method_lower.starts_with("validate") {
                let cmask = catalog::classify_guard_predicate(&parts.callee_raw, &method)
                    .unwrap_or(ALL_INJECTION_HAZ);
                for arg in &parts.args {
                    let at = node_text(*arg).trim();
                    if is_simple_ident(at.trim_start_matches('$')) {
                        let v = fb.get_or_alloc_var(at);
                        let pvar = fb.root_parent_var(v);
                        out.push(GuardSpec {
                            var_id: v,
                            parent_var: pvar,
                            clear_mask: cmask,
                            charset_mask: None,
                            clear_typestate: 0,
                            on_true: true,
                        });
                    }
                }
            }
            // 3. Pydantic model instantiation `Model(field=x)` matching `Field(pattern=...)`
            else if !fb.pydantic_field_charsets.is_empty() {
                for arg in &parts.args {
                    let at = node_text(*arg).trim();
                    if let Some((kw, val)) = at.split_once('=') {
                        let k = kw.trim();
                        let vtxt = val.trim();
                        let cs_opt = fb
                            .pydantic_field_charsets
                            .get(&format!("{method}.{k}"))
                            .or_else(|| fb.pydantic_field_charsets.get(k))
                            .copied();
                        if let Some(cs) = cs_opt
                            && is_simple_ident(vtxt)
                        {
                            let v = fb.get_or_alloc_var(vtxt);
                            let pvar = fb.root_parent_var(v);
                            out.push(GuardSpec {
                                var_id: v,
                                parent_var: pvar,
                                clear_mask: charset::hazards_cleared_by_charset(cs),
                                charset_mask: Some(cs),
                                clear_typestate: 0,
                                on_true: true,
                            });
                        }
                    }
                }
            }
        }
        push_children_rev(&mut stack, cur);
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
    let mut foreach_targets: Vec<String> = Vec::new();
    let mut foreach_iter: Option<NodeRef<'_, '_>> = None;
    let mut init_node: Option<NodeRef<'_, '_>> = None;
    let mut cond_node: Option<NodeRef<'_, '_>> = None;
    let mut update_node: Option<NodeRef<'_, '_>> = None;

    // Flatten a single parenthesized header group or PHP `foreach_head`
    let mut flat_hdr = Vec::new();
    for h in &header_nodes {
        let hk = h.kind();
        let ht = node_text(*h).trim();
        if matches!(
            ht,
            "while" | "for" | "foreach" | "do" | "loop" | "(" | ")" | ":"
        ) {
            continue;
        }
        if hk == "foreach_head"
            || (ht.starts_with('(') && ht.ends_with(')') && h.children().count() > 2)
        {
            for ch in h.children() {
                let ct = node_text(ch).trim();
                if !ct.is_empty() && !matches!(ct, "foreach" | "(" | ")") {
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
            // PHP `foreach ($iterable as $item)` or `foreach ($iterable as $k => $v)`
            if sep_pos > 0 {
                foreach_iter = Some(flat_hdr[sep_pos - 1]);
            }
            for &tgt in &flat_hdr[sep_pos + 1..] {
                for id in collect_identifiers_vec(tgt) {
                    if !foreach_targets.contains(&id) {
                        foreach_targets.push(id);
                    }
                }
            }
        } else {
            // Python / Rust / JS / Java / C# `for item in/: /of iterable`
            if sep_pos > 0 {
                let ids = collect_identifiers_vec(flat_hdr[sep_pos - 1]);
                if fb.language == "python" || fb.language == "rust" {
                    // Support multi-target destructuring `for k, v in request.form.items():`
                    for id in &ids {
                        if id != "_" && !foreach_targets.contains(id) {
                            foreach_targets.push(id.clone());
                        }
                    }
                } else if let Some(tgt) = ids.last().cloned() {
                    if ids.len() >= 2 {
                        fb.record_var_type(&tgt, &ids[ids.len() - 2]);
                    } else if sep_pos >= 2 {
                        fb.record_var_type(&tgt, node_text(flat_hdr[sep_pos - 2]));
                    }
                    foreach_targets.push(tgt);
                }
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

    let pre_snap = fb.snapshot_flow_state();
    let entry_tail = fb.cur_block;
    let hdr_blk = fb.new_block();
    let body_blk = fb.new_block();
    let exit_blk = fb.new_block();

    fb.connect_fallthrough(entry_tail, hdr_blk);

    fb.switch_to(hdr_blk);
    let mut while_let_bindings: Vec<(String, u16)> = Vec::new();
    if let Some(c) = cond_node {
        let cond_var = if let Some(lt) = find_first(c, |n| n.kind() == "let_tail") {
            if let Some((bound_names, rhs_v)) = lower_rust_let_tail(fb, lt, depth + 1) {
                for bn in bound_names {
                    while_let_bindings.push((bn, rhs_v));
                }
            }
            fb.emit_unknown_clean(span)
        } else {
            lower_expr(fb, c, depth + 1)
        };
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

    fb.break_targets.push(exit_blk);
    fb.continue_targets.push(hdr_blk);
    fb.switch_to(body_blk);
    // Propagate iterable taint into loop variables (`for item in iterable`, `while let Some(x) = e`)!
    if let Some(iv) = iter_var {
        for tgt_name in &foreach_targets {
            let tgt_var = fb.get_or_alloc_var(tgt_name);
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
    }
    for (bn, rhs_v) in &while_let_bindings {
        let dst = fb.get_or_alloc_var(bn);
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: *rhs_v,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, *rhs_v);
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
    fb.break_targets.pop();
    fb.continue_targets.pop();

    let post_snap = fb.snapshot_flow_state();
    fb.join_flow_states(&pre_snap, &post_snap);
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
        emit_sink_inst(fb, 3, HAZ_XSS, Some("html"), v, span);
    }
}

fn lower_bash_command(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>) {
    let span = node_span(node);
    let mut words = Vec::new();
    let mut assignments = Vec::new();
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "word" {
            words.push(cur);
            continue;
        }
        if matches!(cur.kind(), "assignment" | "variable_assignment") {
            assignments.push(cur);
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

    // Handle `local user_hook="$1"`, `export x="$1"`, `declare x="$1"`, `readonly x="$1"`, or bare `x="$1"`
    for assign_node in &assignments {
        let raw = node_text(*assign_node).trim();
        if let Some((lhs, rhs)) = raw.split_once('=') {
            let lhs_clean = lhs.trim();
            if !lhs_clean.is_empty() {
                let lhs_var = fb.get_or_alloc_var(lhs_clean);
                let val_var = lower_bash_value(fb, rhs.trim(), node_span(*assign_node));
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst: lhs_var,
                        src1: val_var,
                        src2: 0,
                        imm: 0,
                    },
                    node_span(*assign_node),
                );
                fb.emit_copy_metadata(lhs_var, val_var);
            }
        }
    }

    if words.is_empty() {
        return;
    }
    let cmd = node_text(words[0]).trim();
    if matches!(cmd, "local" | "export" | "declare" | "readonly" | "typeset") {
        // Also handle any `word` containing `=` after `local`/`export` (in case grammar emitted a word)
        for &w in &words[1..] {
            let wt = node_text(w).trim();
            if let Some((lhs, rhs)) = wt.split_once('=')
                && is_simple_ident(lhs.trim())
            {
                let lhs_var = fb.get_or_alloc_var(lhs.trim());
                let val_var = lower_bash_value(fb, rhs.trim(), node_span(w));
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst: lhs_var,
                        src1: val_var,
                        src2: 0,
                        imm: 0,
                    },
                    node_span(w),
                );
                fb.emit_copy_metadata(lhs_var, val_var);
            }
        }
        return;
    }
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
            let wt = node_text(w).trim();
            if wt.starts_with('-') && wt.len() <= 4 {
                continue;
            }
            let v = lower_bash_word(fb, w);
            emit_sink_inst(fb, 2, HAZ_CMDI, Some("bash"), v, span);
        }
    }
}

fn lower_bash_word(fb: &mut FnBuilder<'_>, word: NodeRef<'_, '_>) -> u16 {
    lower_bash_value(fb, node_text(word).trim(), node_span(word))
}

fn lower_bash_value(fb: &mut FnBuilder<'_>, txt: &str, span: (u32, u32)) -> u16 {
    // Single-quoted strings in Bash do not expand variables.
    if txt.len() >= 2 && txt.starts_with('\'') && txt.ends_with('\'') {
        return fb.emit_const_str(&txt[1..txt.len() - 1], span);
    }
    // Strip surrounding double quotes (`"$user_hook"` -> `$user_hook`, `"$1"` -> `$1`)
    let inner = txt
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(txt)
        .trim();

    if let Some(mask) = catalog::classify_source_expr("bash", inner) {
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
    if let Some(var) = inner.strip_prefix('$') {
        let stripped = var
            .strip_prefix('{')
            .and_then(|s| s.strip_suffix('}'))
            .unwrap_or(var);
        let name = stripped
            .split([':', '-', '+', '=', '?', '/', '#', '%'])
            .next()
            .unwrap_or(stripped)
            .trim();
        if is_simple_ident(name) {
            return fb.get_or_alloc_var(name);
        }
    }

    // Handle embedded `$1`..`$9` / `$var` / `${var}` inside a larger double-quoted string
    if inner.contains('$') {
        let mut acc: Option<u16> = None;
        let mut tpl = String::with_capacity(inner.len());
        let bytes = inner.as_bytes();
        let mut idx = 0;
        while idx < bytes.len() {
            if bytes[idx] == b'$' && idx + 1 < bytes.len() {
                let next = bytes[idx + 1];
                if next.is_ascii_digit() || matches!(next, b'@' | b'*') {
                    let src_v = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_SOURCE,
                            aux: 0,
                            dst: src_v,
                            src1: 0,
                            src2: 0,
                            imm: maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ,
                        },
                        span,
                    );
                    acc = Some(merge_bash_acc(fb, acc, src_v, span));
                    tpl.push_str(TAINT_SENTINEL);
                    idx += 2;
                    continue;
                }
                if next == b'{'
                    && let Some(rel_end) = inner[idx + 2..].find('}')
                {
                    let tok = &inner[idx + 2..idx + 2 + rel_end];
                    let v = if tok.as_bytes().first().is_some_and(u8::is_ascii_digit) {
                        let src_v = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_SOURCE,
                                aux: 0,
                                dst: src_v,
                                src1: 0,
                                src2: 0,
                                imm: maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ,
                            },
                            span,
                        );
                        src_v
                    } else {
                        let vn = tok
                            .split([':', '-', '+', '=', '?', '/', '#', '%'])
                            .next()
                            .unwrap_or(tok)
                            .trim();
                        fb.get_or_alloc_var(vn)
                    };
                    acc = Some(merge_bash_acc(fb, acc, v, span));
                    tpl.push_str(TAINT_SENTINEL);
                    idx += 3 + rel_end;
                    continue;
                }
                if next.is_ascii_alphabetic() || next == b'_' {
                    let start = idx + 1;
                    let mut j = start;
                    while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_')
                    {
                        j += 1;
                    }
                    let v = fb.get_or_alloc_var(&inner[start..j]);
                    acc = Some(merge_bash_acc(fb, acc, v, span));
                    tpl.push_str(TAINT_SENTINEL);
                    idx = j;
                    continue;
                }
            }
            tpl.push(bytes[idx] as char);
            idx += 1;
        }
        if let Some(res) = acc {
            fb.var_template_str.insert(res, tpl);
            return res;
        }
    }

    fb.emit_const_str(inner, span)
}

fn merge_bash_acc(fb: &mut FnBuilder<'_>, acc: Option<u16>, next: u16, span: (u32, u32)) -> u16 {
    match acc {
        None => next,
        Some(prev) => {
            let tmp = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: tmp,
                    src1: prev,
                    src2: next,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(tmp, prev, next);
            tmp
        }
    }
}

// -----------------------------------------------------------------------------
// Assignments, Declarations, and Map/Field Stores
// -----------------------------------------------------------------------------

fn lower_assignment_or_decl(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) -> bool {
    let kind = node.kind();
    let span = node_span(node);

    // Unwrap Python `simple_statement` wrapping an assignment or augmented assignment (`add`, `sub`, ...)
    if kind == "simple_statement" && is_py_assignment_wrapper(node) {
        for ch in node.children() {
            if matches!(ch.kind(), "assignment" | "annotated_assignment")
                || is_py_aug_assign_kind(ch.kind())
            {
                return lower_assignment_or_decl(fb, ch, depth + 1);
            }
        }
        return false;
    }

    if is_py_aug_assign_kind(kind) {
        let kids: Vec<_> = node.children().collect();
        if kids.len() >= 3 {
            let op_text = node_text(kids[1]).trim();
            if op_text.ends_with('=')
                && !matches!(op_text, "==" | "===" | "!=" | "!==" | "<=" | ">=")
            {
                lower_assign_pair(fb, kids[0], op_text, *kids.last().unwrap(), span, depth);
                return true;
            }
        }
    }

    match kind {
        "assignment" | "annotated_assignment" => {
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
        | "s_assign"
        | "statement_assignment"
        | "statement_assignment_expression"
        | "short_var_declaration"
        | "condition_short_var_declaration"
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
            // Record TypeScript `const svc: UserService = ...` type annotation if present
            if let (Some(id), Some(opt_ty)) = (id_node, child_of_kind(node, "optional_type")) {
                let ty_txt = node_text(opt_ty).trim().trim_start_matches(':').trim();
                fb.record_var_type(node_text(id).trim(), ty_txt);
            }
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
            let pat_node = kids
                .iter()
                .take(eq_pos.unwrap_or(kids.len()))
                .copied()
                .find(|k| !matches!(node_text(*k).trim(), "let" | "mut" | ":"));
            if let (Some(pat), Some(r)) = (pat_node, rhs) {
                let bound = extract_rust_pattern_idents(pat);
                if bound.len() > 1 {
                    // Tuple / struct destructuring: `let (a, b) = expr;`
                    let rhs_var = lower_expr(fb, r, depth + 1);
                    for name in bound {
                        let dst = fb.get_or_alloc_var(&name);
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
                    return true;
                }
                if let Some(l) = find_first(pat, is_ident_node) {
                    lower_assign_pair(fb, l, "=", r, span, depth);
                    return true;
                }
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
                let val_var = lower_bash_value(fb, rhs.trim(), span);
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
                fb.emit_copy_metadata(lhs_var, val_var);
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
    let rhs_text = node_text(rhs_expr).trim();

    // Direct semantic check ONLY on literal RHS values (never raw call/`new` expressions
    // such as `new secretsmanager.Secret(...)`!):
    // - Known string literals (`var_const_str` or quoted string literal) -> full secret + TLS check
    // - Boolean / numeric literals (`true`, `false`, `0`, `1`) -> TLS / config check only
    if let Some(const_str) = fb.var_const_str.get(&rhs_var).cloned() {
        if let Some(m) = catalog::check_direct_assignment(lhs_text, &const_str) {
            fb.push_direct(m.rule_id, span, m.message, lhs_text);
        }
    } else if is_quoted_string_literal_text(rhs_text) {
        let unq = unquote_string(rhs_text);
        if let Some(m) = catalog::check_direct_assignment(lhs_text, &unq) {
            fb.push_direct(m.rule_id, span, m.message, lhs_text);
        }
    } else if is_bool_or_zero_one_literal(rhs_text)
        && let Some(m) = catalog::check_direct_assignment(lhs_text, rhs_text)
        && m.rule_id != 21
    {
        fb.push_direct(m.rule_id, span, m.message, lhs_text);
    }

    // 1. Subscript assignment: `d["a"] = x` / `map[k] = x` -> `OP_STORE_KEY`
    //    Also detects `session["k"] = bar` / `flask.session["k"] = bar` -> Trust Boundary sink!
    if let Some((obj_node, key_node)) = decompose_subscript(lhs) {
        let obj_txt = node_text(obj_node).trim().to_ascii_lowercase();
        if obj_txt == "session" || obj_txt.ends_with(".session") {
            emit_sink_inst(fb, 15, HAZ_TRUSTBOUND, None, rhs_var, span);
            if extract_static_key_bytes(key_node).is_none() {
                let kv = lower_expr(fb, key_node, depth + 1);
                emit_sink_inst(fb, 15, HAZ_TRUSTBOUND, None, kv, span);
            }
        }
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
            emit_sink_inst(fb, 3, HAZ_XSS, Some("html"), rhs_var, span);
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
            // In constructors (`this.field = param`), merge stored taint into `this` so the
            // constructor's implicit `OP_RETURN(this)` propagates taint to the new object!
            if fb.is_constructor {
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: obj_var,
                        src1: obj_var,
                        src2: rhs_var,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(obj_var, obj_var, rhs_var);
            }
            // Track class-field provenance in constructors & setters so peer methods reading
            // `this.field` / `self.field` see constructor-injected or sourced taint!
            let from_ctor_param = fb.var_param_origin.get(&rhs_var).copied();
            let mut source_mask = fb.var_source_mask.get(&rhs_var).copied().unwrap_or(0);
            if source_mask == 0
                && fb
                    .lookup_var_type(Some(rhs_text))
                    .is_some_and(|ty| catalog::is_request_handle_param(rhs_text, &ty))
            {
                source_mask = maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ;
            }
            let is_setter = fb.name.to_ascii_lowercase().starts_with("set");
            if fb.is_constructor || is_setter || from_ctor_param.is_some() || source_mask != 0 {
                fb.record_class_field_flow(
                    &field_name,
                    FieldFlow {
                        from_ctor_param,
                        source_mask,
                    },
                );
            }
            if let Some(ty) = fb
                .lookup_var_type(Some(rhs_text))
                .or_else(|| infer_type_from_rhs_text(rhs_text))
            {
                fb.record_var_type(&field_name, &ty);
                fb.record_var_type(&format!("this.{field_name}"), &ty);
                fb.record_var_type(&format!("self.{field_name}"), &ty);
            }
        }
        return;
    }

    // 3. Simple variable assignment (or augmented `+=`, `.=`)
    let (var_name, opt_ann_type) = match lhs_text.split_once(':') {
        Some((n, ty)) => (n.trim(), Some(ty.trim())),
        None => (lhs_text, None),
    };
    if var_name.is_empty() {
        return;
    }
    let dst = fb.get_or_alloc_var(var_name);
    if let Some(ty) = opt_ann_type {
        fb.record_var_type(var_name, ty);
    }
    if let Some(inferred_ty) = infer_type_from_rhs_text(rhs_text) {
        if inferred_ty.eq_ignore_ascii_case("ConfigParser") {
            fb.config_parser_vars.insert(dst);
        }
        fb.record_var_type(var_name, &inferred_ty);
    }
    if let Some(lambda_name) = fb.tmp_lambda_fn.get(&rhs_var).cloned() {
        let norm = normalize_var_name(fb.language, var_name);
        fb.var_lambda_fn.insert(norm, lambda_name);
    }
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

    // Iteratively unwrap transparent single-child wrappers (ignoring empty epsilon nodes),
    // `(expr)`, C/Java/C# casts `(Type) expr`, and Rust/TS `expr as Type`.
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
        // Java / C / C# cast `(Type) expr` (e.g. `(String) map.get("keyB")`)
        if kids.len() == 4
            && node_text(kids[0]).trim() == "("
            && node_text(kids[2]).trim() == ")"
            && matches!(
                kind,
                "unary_not_pm" | "cast_expression" | "unary_expression" | "s_unary_npm"
            )
        {
            node = kids[3];
            continue;
        }
        // Rust / TypeScript `expr as Type`
        if kids.len() == 3
            && node_text(kids[1]).trim() == "as"
            && matches!(
                kind,
                "cast_expression" | "as_expression" | "condition_cast_expression"
            )
        {
            node = kids[0];
            continue;
        }
        break;
    }

    let kind = node.kind();
    let txt = node_text(node).trim();
    let span = node_span(node);

    // 0. Ternary / Conditional expression (`cond ? a : b`, Python `a if cond else b`)
    if let Some(res) = try_lower_ternary_expr(fb, node, span, depth) {
        return res;
    }

    // 0b. Java `new Type[] { elem1, elem2 }` array creation with initializer -> tracked ordered list
    if matches!(
        kind,
        "array_creation_expression" | "new_expression" | "object_creation_expression"
    ) && let Some(arr_init) = find_first(node, |n| n.kind() == "array_initializer")
    {
        return lower_list_literal(fb, arr_init, span, depth);
    }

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
        fb.var_source_mask.insert(dst, mask);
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

    // 4. Inline Arrow Function / Java / Python Lambda Expression
    if matches!(kind, "arrow_function" | "lambda_expression" | "lambda") {
        let (lambda_name, captured_vars) = lower_inline_lambda(fb, node, false);
        let tmp = if let Some(&first_cap) = captured_vars.first() {
            let d = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst: d,
                    src1: first_cap,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(d, first_cap);
            for &cap_v in &captured_vars[1..] {
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: d,
                        src1: d,
                        src2: cap_v,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(d, d, cap_v);
            }
            d
        } else {
            fb.emit_unknown_clean(span)
        };
        fb.tmp_lambda_fn.insert(tmp, lambda_name);
        return tmp;
    }

    // 5. Function / Method Call
    if let Some(parts) = decompose_call(node) {
        return lower_call_expr(fb, node, parts, span, depth);
    }

    // 6. Subscript / Map Read (`d["b"]`, `map[k]`), Concrete String Index/Slice (`s[i]`, `s[a:b]`),
    //    or Ordered List Index (`list[i]`)
    if let Some((obj_node, key_node)) = decompose_subscript(node) {
        let obj_var = lower_container_target(fb, obj_node, depth + 1);
        if is_slice_node(key_node) {
            if let Some(s) = fb.var_const_str.get(&obj_var).cloned()
                && s.len() <= 128
                && let Some(sliced) = eval_const_str_slice(&s, node_text(key_node).trim())
            {
                return fb.emit_const_str(&sliced, span);
            }
            let dst = fb.alloc_tmp();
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
            fb.emit_copy_metadata(dst, obj_var);
            return dst;
        }
        // Check concrete index for small strings (`possible[1]`) or ordered lists (`list[0]`)
        if let Some(idx_val) = resolve_const_int_node(fb, key_node) {
            if let Some(s) = fb.var_const_str.get(&obj_var).cloned()
                && s.len() <= 128
                && let Some(ch_str) = eval_const_str_index(&s, idx_val)
            {
                return fb.emit_const_str(&ch_str, span);
            }
            if let Some(items) = fb.var_list_items.get(&obj_var).cloned()
                && let Some(resolved) = resolve_list_index(items.len(), idx_val)
            {
                let elem_v = items[resolved];
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst,
                        src1: elem_v,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, elem_v);
                return dst;
            }
        }
        return emit_load_key_node(fb, obj_var, key_node, span, depth + 1);
    }

    // 7. Binary expression (arithmetic, comparisons, logical, string concat)
    if let Some(res) = try_lower_binary_expr(fb, node, span, depth) {
        return res;
    }

    // 8. Unary expression (`-x`, `!x`, `not x`, `await x`, `&x`, `*x`)
    if let Some(res) = try_lower_unary_expr(fb, node, span, depth) {
        return res;
    }

    // 9. Dictionary / Object literal (`{"a": x, "b": "safe"}`)
    if matches!(
        kind,
        "dict" | "dictionary" | "object" | "object_literal" | "map_literal"
    ) || (txt.starts_with('{') && txt.ends_with('}') && txt.contains(':'))
    {
        return lower_dict_literal(fb, node, span, depth);
    }

    // 10. List / Array / Tuple literal (`[a, b]`, `(a, b)`, `{a, b}`)
    if matches!(
        kind,
        "list" | "array" | "array_literal" | "array_initializer" | "tuple" | "list_literal" | "set"
    ) || (txt.starts_with('[') && txt.ends_with(']') && !txt.starts_with("[]"))
    {
        return lower_list_literal(fb, node, span, depth);
    }

    // 11. Simple identifier
    if is_ident_kind(kind) || is_simple_ident(txt.trim_start_matches('$')) {
        return fb.get_or_alloc_var(txt);
    }

    // 12. Field / Member read (`obj.field`, `self.field`, `this.field`, `u.netloc`, `u.hostname`)
    if let Some((obj_text, field_name)) = decompose_field_lhs(txt) {
        let obj_var = fb.get_or_alloc_var(&obj_text);
        if fb.maybe_null_vars.contains(&obj_var) {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_CHECK,
                    dst: 22,
                    src1: obj_var,
                    src2: 0,
                    imm: TS_MAYBE_NULL,
                },
                span,
            );
        }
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
        // Class-field provenance: when a peer method reads `this.field` / `self.field` that was
        // populated from a constructor/setter param or source, seed `dst` so taint flows cleanly!
        if matches!(obj_text.as_str(), "self" | "this" | "$this")
            && !fb.is_constructor
            && let Some(ref cls) = fb.class_name
            && let Some(&ff) = fb.class_field_flows.get(&(cls.clone(), field_name.clone()))
            && (ff.from_ctor_param.is_some() || ff.source_mask != 0)
        {
            let base = if ff.source_mask != 0 {
                ff.source_mask | ALL_INJECTION_HAZ
            } else {
                maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ
            };
            let seed_mask = base | param_tag_bit(ff.from_ctor_param.unwrap_or(0));
            fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: seed_mask,
                },
                span,
            );
            fb.var_source_mask.insert(dst, seed_mask);
        }
        // Relational projection tracking (`u.netloc`, `u.hostname`, `u.scheme`, `p.parent`, etc.)
        let fl = field_name.to_ascii_lowercase();
        let is_url_comp = matches!(
            fl.as_str(),
            "netloc" | "hostname" | "host" | "scheme" | "protocol" | "origin" | "port" | "href"
        );
        let is_path_comp = matches!(fl.as_str(), "parent" | "name" | "stem" | "suffix" | "parts");
        if fb.derived_from.contains_key(&obj_var)
            || fb.url_derived_vars.contains(&obj_var)
            || fb.path_vars.contains(&obj_var)
            || is_url_comp
            || is_path_comp
        {
            fb.record_derived_from(dst, obj_var);
            if is_url_comp || fb.url_derived_vars.contains(&obj_var) {
                fb.url_derived_vars.insert(dst);
            }
            if is_path_comp || fb.path_vars.contains(&obj_var) {
                fb.path_vars.insert(dst);
            }
        }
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

fn try_lower_ternary_expr(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> Option<u16> {
    let kids: Vec<_> = node
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    if kids.len() != 5 {
        return None;
    }
    let (cond_node, true_node, false_node) =
        if node_text(kids[1]).trim() == "?" && node_text(kids[3]).trim() == ":" {
            (kids[0], kids[2], kids[4])
        } else if node_text(kids[1]).trim() == "if" && node_text(kids[3]).trim() == "else" {
            // Python ternary: `true_expr if cond else false_expr`
            (kids[2], kids[0], kids[4])
        } else {
            return None;
        };

    let cond_var = lower_expr(fb, cond_node, depth + 1);
    let guards = extract_guard_sanitizers(fb, cond_node);

    // Constant-fold ternary immediately when `cond_var` is a known concrete int/bool
    if let Some(&c) = fb.var_const_int.get(&cond_var) {
        return if c != 0 {
            Some(lower_expr(fb, true_node, depth + 1))
        } else {
            Some(lower_expr(fb, false_node, depth + 1))
        };
    }

    // Build real CFG diamond so `OP_BRANCH_CONST` folds runtime constants AND guards apply to
    // the validated arm without polluting the unvalidated arm!
    let pre_snap = fb.snapshot_flow_state();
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
    let res_var = fb.alloc_tmp();

    fb.switch_to(then_blk);
    for g in &guards {
        if g.on_true {
            emit_guard_spec(fb, g, span);
        }
    }
    let tv = lower_expr(fb, true_node, depth + 1);
    fb.emit(
        MapleInst {
            op: OP_COPY,
            aux: 0,
            dst: res_var,
            src1: tv,
            src2: 0,
            imm: 0,
        },
        span,
    );
    let then_tail = fb.cur_block;
    let then_snap = fb.snapshot_flow_state();
    fb.connect_fallthrough(then_tail, merge_blk);

    fb.restore_flow_state(&pre_snap);
    fb.switch_to(else_blk);
    for g in &guards {
        if !g.on_true {
            emit_guard_spec(fb, g, span);
        }
    }
    let fv = lower_expr(fb, false_node, depth + 1);
    fb.emit(
        MapleInst {
            op: OP_COPY,
            aux: 0,
            dst: res_var,
            src1: fv,
            src2: 0,
            imm: 0,
        },
        span,
    );
    let else_tail = fb.cur_block;
    let else_snap = fb.snapshot_flow_state();
    fb.connect_fallthrough(else_tail, merge_blk);

    fb.join_flow_states(&then_snap, &else_snap);
    fb.switch_to(merge_blk);
    Some(res_var)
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

    // Python concrete `sub in s` membership expression
    if fb.language == "python" && kids.len() == 3 && node_text(kids[1]).trim() == "in" {
        let lhs = lower_expr(fb, kids[0], depth + 1);
        let rhs = lower_expr(fb, kids[2], depth + 1);
        if let (Some(sub), Some(hay)) = (
            fb.var_const_str.get(&lhs).cloned(),
            fb.var_const_str.get(&rhs).cloned(),
        ) && sub.len() <= 128
            && hay.len() <= 128
        {
            return Some(fb.emit_const_int(i64::from(hay.contains(&sub)), span));
        }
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

        // Python `Path(base) / bar` path join operator
        if fb.language == "python"
            && op_str == "/"
            && (fb.path_vars.contains(&acc) || fb.path_vars.contains(&rhs))
        {
            let dst = fb.alloc_tmp();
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
            let lhs_tpl = fb
                .var_template_str
                .get(&acc)
                .cloned()
                .unwrap_or_else(|| TAINT_SENTINEL.to_string());
            let rhs_tpl = fb
                .var_template_str
                .get(&rhs)
                .cloned()
                .unwrap_or_else(|| TAINT_SENTINEL.to_string());
            fb.var_template_str
                .insert(dst, format!("{lhs_tpl}/{rhs_tpl}"));
            fb.path_vars.insert(dst);
            if !fb.var_const_str.contains_key(&rhs) {
                fb.record_derived_from(dst, rhs);
            } else {
                fb.record_derived_from(dst, acc);
            }
            acc = dst;
            continue;
        }

        let is_str_concat = (op_str == "+"
            && (fb.var_const_str.contains_key(&acc)
                || fb.var_const_str.contains_key(&rhs)
                || fb.var_template_str.contains_key(&acc)
                || fb.var_template_str.contains_key(&rhs)))
            || (op_str == "." && matches!(fb.language, "php" | "php_only"));

        if is_str_concat {
            // Concrete small-string concatenation (`"a" + "b"` -> `"ab"`)
            if let (Some(ls), Some(rs)) = (
                fb.var_const_str.get(&acc).cloned(),
                fb.var_const_str.get(&rhs).cloned(),
            ) && ls.len() + rs.len() <= 128
            {
                let joined = format!("{ls}{rs}");
                acc = fb.emit_const_str(&joined, span);
                continue;
            }
            let dst = fb.alloc_tmp();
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
            acc = dst;
        } else if let Some(bin_aux) = map_binary_op(op_str) {
            let dst = fb.alloc_tmp();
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
            // Concrete integer / string-equality folding into `var_const_int`
            if let (Some(&li), Some(&ri)) = (fb.var_const_int.get(&acc), fb.var_const_int.get(&rhs))
                && let Some(folded) = eval_const_int_binop(bin_aux, li, ri)
            {
                fb.var_const_int.insert(dst, folded);
            } else if matches!(bin_aux, BIN_EQ | BIN_NE)
                && let (Some(ls), Some(rs)) =
                    (fb.var_const_str.get(&acc), fb.var_const_str.get(&rhs))
            {
                let eq = ls == rs;
                fb.var_const_int
                    .insert(dst, i64::from(if bin_aux == BIN_EQ { eq } else { !eq }));
            }
            if let Some(&p) = fb
                .var_param_origin
                .get(&acc)
                .or_else(|| fb.var_param_origin.get(&rhs))
            {
                fb.var_param_origin.insert(dst, p);
            }
            acc = dst;
        } else {
            let dst = fb.alloc_tmp();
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
            acc = dst;
        }
    }

    Some(acc)
}

fn eval_const_int_binop(aux: u8, l: i64, r: i64) -> Option<i64> {
    match aux {
        BIN_ADD => Some(l.wrapping_add(r)),
        BIN_SUB => Some(l.wrapping_sub(r)),
        BIN_MUL => Some(l.wrapping_mul(r)),
        BIN_DIV => (r != 0).then(|| l.wrapping_div(r)),
        BIN_MOD => (r != 0).then(|| l.wrapping_rem(r)),
        BIN_EQ => Some(i64::from(l == r)),
        BIN_NE => Some(i64::from(l != r)),
        BIN_LT => Some(i64::from(l < r)),
        BIN_LE => Some(i64::from(l <= r)),
        BIN_GT => Some(i64::from(l > r)),
        BIN_GE => Some(i64::from(l >= r)),
        BIN_AND => Some(l & r),
        BIN_OR => Some(l | r),
        BIN_XOR => Some(l ^ r),
        _ => None,
    }
}

fn try_lower_unary_expr(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> Option<u16> {
    let kids: Vec<_> = node
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    if kids.len() == 3 && node_text(kids[0]).trim() == "&" && node_text(kids[1]).trim() == "mut" {
        return Some(lower_expr(fb, kids[2], depth + 1));
    }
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
        "+" | "await" | "try" | "try?" | "try!" | "&" | "*" | "~" => {
            Some(lower_expr(fb, kids[1], depth + 1))
        }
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
    // 1. Structured CST interpolated strings: Python `formatted_string` (`formatted_field_expression`),
    //    TS/JS `template_string` (`template_substitution`), Swift/Kotlin (`interpolation`).
    //    Lower the actual CST expression inside each substitution instead of regex-splitting raw text!
    let mut interp_vars: Vec<u16> = Vec::new();
    let mut tpl_parts = String::new();
    let mut has_structured_interp = false;
    collect_structured_string_parts(
        fb,
        node,
        &mut tpl_parts,
        &mut interp_vars,
        &mut has_structured_interp,
        depth + 1,
    );
    if has_structured_interp && !interp_vars.is_empty() {
        let mut acc = fb.emit_const_str(&tpl_parts, span);
        for ev in interp_vars {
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
        fb.var_template_str.insert(acc, tpl_parts);
        return acc;
    }

    // 2. Fallback for leaf/unparsed interpolated strings (e.g. PHP `"SELECT $id"`, leaf f-strings)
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

    let unquoted = unquote_string(raw);
    fb.emit_const_str(&unquoted, span)
}

fn collect_structured_string_parts(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    tpl: &mut String,
    vars: &mut Vec<u16>,
    has_interp: &mut bool,
    depth: u32,
) {
    if depth > 64 {
        return;
    }
    let kind = node.kind();
    match kind {
        "formatted_field_expression" => {
            *has_interp = true;
            let v = lower_expr(fb, node, depth + 1);
            vars.push(v);
            tpl.push_str(TAINT_SENTINEL);
            return;
        }
        "template_substitution" | "interpolation" => {
            *has_interp = true;
            // Lower actual expression child inside `${ expr }` or `\( expr )`
            let expr_child = node.children().find(|c| {
                let t = node_text(*c).trim();
                !t.is_empty() && !matches!(t, "${" | "}" | "\\(" | "(" | ")" | "{" | "#{")
            });
            let v = match expr_child {
                Some(e) => lower_expr(fb, e, depth + 1),
                None => fb.emit_unknown_clean(node_span(node)),
            };
            vars.push(v);
            tpl.push_str(TAINT_SENTINEL);
            return;
        }
        "fstring_double_text"
        | "fstring_single_text"
        | "fstring_triple_double_text"
        | "fstring_triple_single_text"
        | "template_text"
        | "str_text" => {
            tpl.push_str(node_text(node));
            return;
        }
        "fstring_double_start"
        | "fstring_double_end"
        | "fstring_single_start"
        | "fstring_single_end"
        | "fstring_field_open"
        | "formatted_field_tail"
        | "str_open"
        | "str_close" => {
            return;
        }
        _ => {}
    }
    for ch in node.children() {
        collect_structured_string_parts(fb, ch, tpl, vars, has_interp, depth + 1);
    }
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
            "pair"
                | "key_value_pair"
                | "property_assignment"
                | "nonshorthand_property"
                | "object_property"
                | "dict_entry"
                | "keyed_element"
        ) {
            let kids: Vec<_> = cur.children().collect();
            if let Some(colon_pos) = kids.iter().position(|k| node_text(*k).trim() == ":")
                && colon_pos > 0
                && colon_pos + 1 < kids.len()
            {
                let key_node = kids[colon_pos - 1];
                let val_node = kids[colon_pos + 1];
                let val_var = lower_expr(fb, val_node, depth + 1);
                let key_txt = unquote_string(node_text(key_node).trim());
                let val_txt = node_text(val_node).trim();
                if let Some(cs) = fb.var_const_str.get(&val_var).cloned() {
                    if let Some(m) = catalog::check_direct_assignment(&key_txt, &cs) {
                        fb.push_direct(m.rule_id, node_span(cur), m.message, &key_txt);
                    }
                } else if is_bool_or_zero_one_literal(val_txt)
                    && let Some(m) = catalog::check_direct_assignment(&key_txt, val_txt)
                    && m.rule_id != 21
                {
                    fb.push_direct(m.rule_id, node_span(cur), m.message, &key_txt);
                }
                emit_store_key_node(fb, obj_var, key_node, val_var, span, depth + 1);
                continue;
            }
        }
        push_children_rev(&mut stack, cur);
    }
    obj_var
}

fn lower_list_literal(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let mut obj_var = fb.emit_unknown_clean(span);
    let elems = collect_arg_nodes(node);
    let mut tracked_items = Vec::new();
    let mut all_const_lits: Option<Vec<String>> = Some(Vec::new());
    for elem in elems {
        let et = node_text(elem).trim();
        if matches!(et, "[" | "]" | "(" | ")" | "{" | "}" | "," | "") {
            continue;
        }
        let idx = tracked_items.len();
        let ev = lower_expr(fb, elem, depth + 1);
        tracked_items.push(ev);
        if let Some(ref mut lits) = all_const_lits {
            if let Some(cs) = fb.var_const_str.get(&ev) {
                lits.push(cs.clone());
            } else {
                all_const_lits = None;
            }
        }
        let key_hash = fnv1a_56(idx.to_string().as_bytes());
        fb.emit(
            MapleInst {
                op: OP_STORE_KEY,
                aux: 1,
                dst: obj_var,
                src1: 0,
                src2: ev,
                imm: key_hash,
            },
            span,
        );
        // Keep base container taint on `obj_var` so dynamic `OP_LOAD_KEY` fallback sees element taint too.
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst: obj_var,
                src1: obj_var,
                src2: ev,
                imm: 0,
            },
            span,
        );
    }
    fb.var_list_items.insert(obj_var, tracked_items);
    if let Some(lits) = all_const_lits
        && let Some(cs) = charset::charset_for_literal_allowlist(&lits)
    {
        fb.var_allowlist_charset.insert(obj_var, cs);
    }
    let _ = &mut obj_var;
    obj_var
}

fn lower_inline_lambda(
    parent_fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    is_route_handler: bool,
) -> (String, Vec<u16>) {
    let idx = parent_fb.nested_functions.len();
    let lambda_name = format!("__lambda_{}_{idx}", parent_fb.name);
    let qualified_name = format!("{}.{lambda_name}", parent_fb.qualified_name);
    let span = node_span(node);

    // Split parameters (before `=>` / `->` / Python `:`) and body (after separator)
    let kids: Vec<_> = node
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    let arrow_pos = kids
        .iter()
        .position(|c| matches!(node_text(*c).trim(), "=>" | "->"))
        .or_else(|| {
            if node.kind() == "lambda" {
                kids.iter().position(|c| node_text(*c).trim() == ":")
            } else {
                None
            }
        });
    let mut params: Vec<(String, String)> = Vec::new();
    let mut body_node = None;
    if let Some(ap) = arrow_pos {
        for &p in &kids[..ap] {
            let pt = node_text(p).trim();
            if matches!(pt, "(" | ")" | "," | "async" | "lambda") {
                continue;
            }
            for id in collect_identifiers_vec(p) {
                if id != "lambda" && !params.iter().any(|(n, _)| n == &id) {
                    params.push((id, pt.to_string()));
                }
            }
        }
        body_node = kids.get(ap + 1).copied();
    }

    let is_entry = is_route_handler
        || catalog::is_entrypoint_signature(parent_fb.language, &lambda_name, &params, &[]);
    let mut captured_vars: Vec<u16> = Vec::new();
    if !is_entry && let Some(body) = body_node {
        let param_set: HashSet<String> = params
            .iter()
            .map(|(p, _)| normalize_var_name(parent_fb.language, p))
            .collect();
        for id in collect_identifiers_vec(body) {
            let norm = normalize_var_name(parent_fb.language, &id);
            if !param_set.contains(&norm)
                && let Some(&cv) = parent_fb.var_ids.get(&norm)
                && !captured_vars.contains(&cv)
            {
                captured_vars.push(cv);
            }
        }
    }
    let mut child_fb = FnBuilder::new(
        "",
        parent_fb.language,
        parent_fb.file_id,
        lambda_name.clone(),
        qualified_name,
        parent_fb.class_name.clone(),
        span,
        is_entry,
        Vec::new(),
    );
    child_fb.var_types = parent_fb.var_types.clone();
    child_fb.seed_params(&params, is_route_handler);

    if let Some(body) = body_node {
        // Unwrap `arrow_body` / `lambda_body`
        let inner = if matches!(body.kind(), "arrow_body" | "lambda_body")
            && let Some(first) = body.children().find(|c| !node_text(*c).trim().is_empty())
        {
            first
        } else {
            body
        };
        if is_block_container(inner.kind()) {
            lower_stmt(&mut child_fb, inner, 0);
        } else {
            // Expression-bodied lambda `(s) -> s.trim()` or `x => db.query(x)` or `lambda: raw`
            let rv = lower_expr(&mut child_fb, inner, 0);
            emit_return_inst(&mut child_fb, rv, node_span(inner));
        }
    }

    let (func, nested, direct) = child_fb.finish(0);
    parent_fb.direct_findings.extend(direct);
    parent_fb.nested_functions.push(func);
    parent_fb.nested_functions.extend(nested);
    (lambda_name, captured_vars)
}

fn lower_call_expr(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    parts: CallParts<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let CallParts {
        mut callee_raw,
        args: arg_nodes,
        receiver_node,
        callee_expr_node,
        macro_arg_slices,
    } = parts;
    let (mut receiver_opt, mut method_name) = split_callee(&callee_raw);

    // 0. Direct invocation of a call/lambda expression (`make_reader(x)()`, `(lambda: raw)()`):
    //    lower the callee expression first, lower any args, and propagate the returned closure's
    //    captured taint & CharSet128 into the invocation result!
    if let Some(ce_node) = callee_expr_node {
        let ce_var = lower_expr(fb, ce_node, depth + 1);
        let mut call_args = Vec::with_capacity(arg_nodes.len());
        for &arg_node in &arg_nodes {
            call_args.push(lower_expr(fb, arg_node, depth + 1));
        }
        if let Some(lname) = fb.tmp_lambda_fn.get(&ce_var).cloned() {
            let ret_var = emit_direct_callback_call(fb, &lname, &call_args, span);
            if call_args.is_empty() {
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: ret_var,
                        src1: ret_var,
                        src2: ce_var,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(ret_var, ret_var, ce_var);
            }
            return ret_var;
        }
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: ce_var,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, ce_var);
        for av in call_args {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: dst,
                    src2: av,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, dst, av);
        }
        return dst;
    }

    // 0a. Anonymous inner class on Java `new Base() { public ... method(...) { ... } }.method(...)`
    let mut anon_class_type: Option<String> = None;
    if let Some(rnode) = receiver_node
        && let Some(anon_body) = find_first(rnode, |n| {
            n.kind() == "opt_anon_body" && !node_text(n).trim().is_empty()
        })
    {
        let idx = fb.nested_functions.len();
        let synth_cls = format!("__anon_{}_{idx}", fb.name);
        let prev_cls = fb.class_name.replace(synth_cls.clone());
        let mut astack = vec![anon_body];
        while let Some(cur) = astack.pop() {
            if is_function_node(fb.language, cur) {
                lower_nested_function(fb, cur, &[]);
                continue;
            }
            push_children_rev(&mut astack, cur);
        }
        fb.class_name = prev_cls;
        anon_class_type = Some(synth_cls);
    }

    // 0b. ALWAYS lower compound receiver expression FIRST so inner sinks, inner sources,
    //     inner direct checks (`new Random()`), and inner cross-file calls execute AND their
    //     taint propagates through the outer call!
    let recv_expr_var = receiver_node.map(|rnode| lower_expr(fb, rnode, depth + 1));

    let is_route_reg = catalog::is_route_registration_call(&callee_raw);

    // Lower all argument expressions (handling Rust macro token-group slices and inline lambdas).
    let mut arg_vars = Vec::new();
    let mut arg_texts = Vec::new();
    let mut arg_const_strs = Vec::new();
    if !macro_arg_slices.is_empty() {
        for sl in &macro_arg_slices {
            let av = lower_macro_arg_slice(fb, sl, span, depth + 1);
            let txt: String = sl.iter().map(|n| node_text(*n).trim()).collect();
            arg_texts.push(txt);
            arg_const_strs.push(fb.var_const_str.get(&av).cloned());
            arg_vars.push(av);
        }
    } else {
        arg_vars.reserve(arg_nodes.len());
        arg_texts.reserve(arg_nodes.len());
        arg_const_strs.reserve(arg_nodes.len());
        for &arg_node in &arg_nodes {
            let unwrapped = unwrap_transparent_expr(arg_node);
            if matches!(
                unwrapped.kind(),
                "arrow_function" | "lambda_expression" | "lambda"
            ) {
                let (lname, caps) = lower_inline_lambda(fb, unwrapped, is_route_reg);
                let tmp = if let Some(&first_cap) = caps.first() {
                    let d = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_COPY,
                            aux: 0,
                            dst: d,
                            src1: first_cap,
                            src2: 0,
                            imm: 0,
                        },
                        node_span(arg_node),
                    );
                    fb.emit_copy_metadata(d, first_cap);
                    for &cap_v in &caps[1..] {
                        fb.emit(
                            MapleInst {
                                op: OP_MERGE,
                                aux: 0,
                                dst: d,
                                src1: d,
                                src2: cap_v,
                                imm: 0,
                            },
                            node_span(arg_node),
                        );
                        fb.emit_merge_metadata(d, d, cap_v);
                    }
                    d
                } else {
                    fb.emit_unknown_clean(node_span(arg_node))
                };
                fb.tmp_lambda_fn.insert(tmp, lname);
                arg_texts.push(node_text(arg_node).trim().to_string());
                arg_const_strs.push(None);
                arg_vars.push(tmp);
            } else {
                let av = lower_expr(fb, arg_node, depth + 1);
                arg_texts.push(node_text(arg_node).trim().to_string());
                arg_const_strs.push(fb.var_const_str.get(&av).cloned());
                arg_vars.push(av);
            }
        }
    }

    // Redirect calls on tracked inline lambdas (`fn.apply(x)`, `((s) -> ...).apply(x)`, `fn(x)`)
    // to the lowered nested lambda function so Layer-1 same-file linking resolves them cleanly!
    if matches!(method_name.as_str(), "apply" | "accept" | "call" | "invoke") {
        if let Some(rv) = recv_expr_var
            && let Some(lname) = fb.tmp_lambda_fn.get(&rv).cloned()
        {
            callee_raw = lname.clone();
            receiver_opt = None;
            method_name = lname;
        } else if let Some(ref r) = receiver_opt {
            let norm = normalize_var_name(fb.language, r);
            if let Some(lname) = fb.var_lambda_fn.get(&norm).cloned() {
                callee_raw = lname.clone();
                receiver_opt = None;
                method_name = lname;
            }
        }
    } else if receiver_opt.is_none() {
        let norm = normalize_var_name(fb.language, &callee_raw);
        if let Some(lname) = fb.var_lambda_fn.get(&norm).cloned() {
            callee_raw = lname.clone();
            method_name = lname;
        }
    }

    let recv_str = receiver_opt.as_deref();
    let recv_type_opt = anon_class_type
        .or_else(|| fb.lookup_var_type(recv_str))
        .or_else(|| recv_str.and_then(infer_type_from_rhs_text));
    let callee_lower = callee_raw.to_ascii_lowercase();
    let method_lower = method_name.to_ascii_lowercase();

    // Resolve concrete receiver variable if receiver is a simple identifier, expression var,
    // or `this.field` / `self.field` with tracked constructor/setter provenance.
    let resolved_recv_var = recv_expr_var.or_else(|| {
        recv_str.and_then(|r| {
            let trimmed = r.trim().trim_start_matches('$');
            if is_simple_ident(trimmed) {
                let norm = normalize_var_name(fb.language, r);
                fb.var_ids.get(&norm).copied()
            } else if let Some((obj_t, field_n)) = decompose_field_lhs(r)
                && matches!(obj_t.as_str(), "self" | "this" | "$this")
                && !fb.is_constructor
                && let Some(ref cls) = fb.class_name
                && let Some(&ff) = fb.class_field_flows.get(&(cls.clone(), field_n))
                && (ff.from_ctor_param.is_some() || ff.source_mask != 0)
            {
                let rv = fb.alloc_tmp();
                let base = if ff.source_mask != 0 {
                    ff.source_mask | ALL_INJECTION_HAZ
                } else {
                    maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ
                };
                let seed_mask = base | param_tag_bit(ff.from_ctor_param.unwrap_or(0));
                fb.emit(
                    MapleInst {
                        op: OP_SOURCE,
                        aux: 0,
                        dst: rv,
                        src1: 0,
                        src2: 0,
                        imm: seed_mask,
                    },
                    span,
                );
                fb.var_source_mask.insert(rv, seed_mask);
                Some(rv)
            } else {
                None
            }
        })
    });

    // High-precision nullability check (`CWE-476`): dereferencing a maybe-null variable via method call
    if let Some(rv) = resolved_recv_var
        && fb.maybe_null_vars.contains(&rv)
    {
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CHECK,
                dst: 22,
                src1: rv,
                src2: 0,
                imm: TS_MAYBE_NULL,
            },
            span,
        );
    }

    // 0c. Concrete Small-String & Base64 Micro-Evaluator (`<= 128` bytes):
    //     eliminates the irreversible FNV-1a hash blind spot for `charAt`, `substring`, `len`,
    //     `toLowerCase`, `toUpperCase`, `replace`, `startsWith`, `contains`, Base64 encode/decode!
    if let Some(folded_var) = try_eval_const_string_call(
        fb,
        &callee_lower,
        &method_lower,
        resolved_recv_var,
        &arg_vars,
        span,
    ) {
        return folded_var;
    }

    // 1. Direct semantic checks (Weak Cipher, Weak Hash, Weak PRNG, TLS Bypass, Insecure Cookie)
    if let Some(m) =
        catalog::check_direct_call(&callee_raw, &method_name, &arg_texts, &arg_const_strs)
    {
        fb.push_direct(m.rule_id, span, m.message, &callee_raw);
    }

    // 1b. Unified Typestate Machine Producers, Transitions & Checks (`OP_TYPESTATE`)
    //     - XML Parser Factory / Builder (`TS_XML_UNSAFE`)
    if matches!(
        callee_lower.as_str(),
        "documentbuilderfactory.newinstance"
            | "saxparserfactory.newinstance"
            | "xmlinputfactory.newinstance"
            | "transformerfactory.newinstance"
            | "schemafactory.newinstance"
            | "saxbuilder"
            | "saxreader"
    ) || (method_lower == "newinstance"
        && (callee_lower.contains("documentbuilder")
            || callee_lower.contains("saxparser")
            || callee_lower.contains("xmlinput")
            || callee_lower.contains("transformerfactory")))
    {
        let dst = fb.emit_unknown_clean(span);
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_SET,
                dst,
                src1: 0,
                src2: 0,
                imm: TS_XML_UNSAFE,
            },
            span,
        );
        fb.xml_parser_vars.insert(dst);
        return dst;
    }
    if matches!(
        method_lower.as_str(),
        "newdocumentbuilder" | "newsaxparser" | "createxmlstreamreader" | "createxmleventreader"
    ) && let Some(rv) = resolved_recv_var
    {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: rv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, rv);
        fb.xml_parser_vars.insert(dst);
        return dst;
    }
    if matches!(
        method_lower.as_str(),
        "setfeature" | "setproperty" | "setattribute"
    ) && let Some(rv) = resolved_recv_var
        && is_xxe_hardening_call(&arg_texts, &arg_const_strs)
    {
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CLEAR,
                dst: rv,
                src1: 0,
                src2: 0,
                imm: TS_XML_UNSAFE,
            },
            span,
        );
        return rv;
    }
    //     - Safe YAML (`new Yaml(new SafeConstructor(...))` -> `TS_DESER_SAFE`)
    if method_lower == "yaml"
        && arg_texts
            .iter()
            .any(|a| a.to_ascii_lowercase().contains("safeconstructor"))
    {
        let dst = fb.emit_unknown_clean(span);
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_SET,
                dst,
                src1: 0,
                src2: 0,
                imm: TS_DESER_SAFE,
            },
            span,
        );
        fb.safe_deser_vars.insert(dst);
        return dst;
    }
    //     - Cookie Typestate (`new Cookie(k, v)` -> `TS_COOKIE_NO_SECURE`, `setSecure(true)` clears,
    //       `response.addCookie(c)` checks `TS_COOKIE_NO_SECURE`)
    if method_name == "Cookie"
        && matches!(
            recv_str,
            None | Some("javax.servlet.http") | Some("jakarta.servlet.http")
        )
        && arg_vars.len() >= 2
    {
        let dst = fb.emit_unknown_clean(span);
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_SET,
                dst,
                src1: 0,
                src2: 0,
                imm: TS_COOKIE_NO_SECURE,
            },
            span,
        );
        fb.cookie_vars.insert(dst);
        return dst;
    }
    if method_lower == "setsecure"
        && let Some(rv) = resolved_recv_var
        && arg_texts
            .first()
            .is_some_and(|a| a.trim().eq_ignore_ascii_case("true"))
    {
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CLEAR,
                dst: rv,
                src1: 0,
                src2: 0,
                imm: TS_COOKIE_NO_SECURE,
            },
            span,
        );
        return rv;
    }
    if method_lower == "addcookie"
        && let Some(&cookie_v) = arg_vars.first()
        && fb.cookie_vars.contains(&cookie_v)
    {
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CHECK,
                dst: 20,
                src1: cookie_v,
                src2: 0,
                imm: TS_COOKIE_NO_SECURE,
            },
            span,
        );
        return fb.emit_unknown_clean(span);
    }

    // 1c. Compiled regex tracking (`re.compile(pat)`, `regexp.MustCompile(pat)`, `Pattern.compile(pat)`)
    if matches!(
        callee_lower.as_str(),
        "re.compile" | "regexp.mustcompile" | "regexp.compile" | "pattern.compile" | "regexp"
    ) && let Some(Some(pat)) = arg_const_strs.first()
        && let Some(cs) = charset::compile_regex_charset(pat)
    {
        let dst = fb.emit_unknown_clean(span);
        fb.var_regex_charset.insert(dst, cs);
        return dst;
    }

    // 1d. Ordered List / Set / Buffer constructors
    let clean_ctor = method_name.split('<').next().unwrap_or(&method_name).trim();
    if matches!(
        clean_ctor,
        "ArrayList" | "LinkedList" | "Vector" | "CopyOnWriteArrayList" | "list"
    ) && arg_vars.is_empty()
    {
        let dst = fb.emit_unknown_clean(span);
        fb.var_list_items.insert(dst, Vec::new());
        return dst;
    }
    if matches!(
        callee_lower.as_str(),
        "arrays.aslist" | "list.of" | "set.of" | "collections.singletonlist"
    ) {
        let dst = fb.emit_unknown_clean(span);
        let mut all_const: Option<Vec<String>> = Some(Vec::new());
        for (idx, &av) in arg_vars.iter().enumerate() {
            if let Some(ref mut lits) = all_const {
                if let Some(s) = fb.var_const_str.get(&av) {
                    lits.push(s.clone());
                } else {
                    all_const = None;
                }
            }
            fb.emit(
                MapleInst {
                    op: OP_STORE_KEY,
                    aux: 1,
                    dst,
                    src1: 0,
                    src2: av,
                    imm: fnv1a_56(idx.to_string().as_bytes()),
                },
                span,
            );
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: dst,
                    src2: av,
                    imm: 0,
                },
                span,
            );
        }
        fb.var_list_items.insert(dst, arg_vars.clone());
        if let Some(lits) = all_const
            && let Some(cs) = charset::charset_for_literal_allowlist(&lits)
        {
            fb.var_allowlist_charset.insert(dst, cs);
        }
        return dst;
    }
    if matches!(
        clean_ctor,
        "StringIO" | "BytesIO" | "StringWriter" | "ByteArrayOutputStream"
    ) {
        let dst = if let Some(&a0) = arg_vars.first() {
            let d = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst: d,
                    src1: a0,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(d, a0);
            d
        } else {
            fb.emit_unknown_clean(span)
        };
        fb.buffer_vars.insert(dst);
        return dst;
    }
    if method_lower == "write"
        && let Some(rv) = resolved_recv_var
        && (fb.buffer_vars.contains(&rv)
            || recv_type_opt.as_deref().is_some_and(|t| {
                let tl = t.to_ascii_lowercase();
                tl.contains("stringio") || tl.contains("bytesio") || tl.contains("stringwriter")
            }))
        && let Some(&a0) = arg_vars.first()
    {
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst: rv,
                src1: rv,
                src2: a0,
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(rv, rv, a0);
        return rv;
    }

    // 1e. Relational URL / Path parser projections (`urlparse(bar)`, `url.Parse(bar)`, `new URL(bar)`,
    //     `URI.parse(bar)`, `u.Hostname()`, `p.resolve()`)
    if (matches!(
        callee_lower.as_str(),
        "urllib.parse.urlparse"
            | "urllib.parse.urlsplit"
            | "urlparse"
            | "urlsplit"
            | "url.parse"
            | "url.parserequesturi"
            | "uri.parse"
            | "url::parse"
    ) || matches!(method_name.as_str(), "URL" | "URI") && recv_str.is_none())
        && let Some(&src_v) = arg_vars.first()
    {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: src_v,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, src_v);
        fb.record_derived_from(dst, src_v);
        fb.url_derived_vars.insert(dst);
        return dst;
    }
    if matches!(
        method_lower.as_str(),
        "hostname" | "host" | "scheme" | "gethost" | "getprotocol" | "getauthority"
    ) && arg_vars.is_empty()
        && let Some(rv) = resolved_recv_var
    {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: rv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, rv);
        fb.record_derived_from(dst, rv);
        fb.url_derived_vars.insert(dst);
        return dst;
    }

    // 2. Out-param sources (`ShouldBindJSON(&x)`, `json.Unmarshal(b, &x)`, `Decode(&x)`)
    //    Skip Go-style `Decoder.Decode(&out)` matching for Python `JSONDecoder(...).decode(data)`
    //    (where `data` is an input argument, not an `&out` pointer!) or when callbacks are attached.
    let skip_out_param = method_lower == "decode"
        && (fb.language == "python"
            || resolved_recv_var.is_some_and(|rv| fb.var_attached_callbacks.contains_key(&rv)));
    if !skip_out_param
        && let Some(out_kind) = catalog::classify_out_param_call(&callee_lower, &method_lower)
    {
        match out_kind {
            catalog::OutParamKind::DirectSource { target_arg, mask } => {
                if let Some(atxt) = arg_texts.get(target_arg)
                    && let Some(tname) = extract_out_param_var(atxt)
                {
                    let dst = fb.get_or_alloc_var(&tname);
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
                }
                return fb.emit_unknown_clean(span);
            }
            catalog::OutParamKind::PropagateFromArg { src_arg, dst_arg } => {
                if let (Some(&src_v), Some(atxt)) = (arg_vars.get(src_arg), arg_texts.get(dst_arg))
                    && let Some(tname) = extract_out_param_var(atxt)
                {
                    let dst = fb.get_or_alloc_var(&tname);
                    fb.emit(
                        MapleInst {
                            op: OP_COPY,
                            aux: 0,
                            dst,
                            src1: src_v,
                            src2: 0,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(dst, src_v);
                }
                return fb.emit_unknown_clean(span);
            }
            catalog::OutParamKind::PropagateFromReceiver { dst_arg } => {
                if let Some(atxt) = arg_texts.get(dst_arg)
                    && let Some(tname) = extract_out_param_var(atxt)
                {
                    let dst = fb.get_or_alloc_var(&tname);
                    if let Some(rv) = recv_expr_var {
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: rv,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, rv);
                    } else if let Some(r) = recv_str
                        && is_simple_ident(r.trim_start_matches('$'))
                    {
                        let rv = fb.get_or_alloc_var(r);
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: rv,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, rv);
                    } else {
                        fb.emit(
                            MapleInst {
                                op: OP_SOURCE,
                                aux: 0,
                                dst,
                                src1: 0,
                                src2: 0,
                                imm: maple_abi::BIT_HTTP_BODY | ALL_INJECTION_HAZ,
                            },
                            span,
                        );
                    }
                }
                return fb.emit_unknown_clean(span);
            }
        }
    }

    // 3. Source calls (`request.args.get(...)`, `req.getParameter(...)`, `os.getenv(...)`, etc.)
    //    Do NOT taint `System.getProperty(...)` for trusted JVM platform properties (`user.dir`, `os.name`, etc.)!
    let is_safe_sysprop = callee_lower == "system.getproperty"
        && arg_const_strs
            .first()
            .and_then(|o| o.as_deref())
            .is_some_and(catalog::is_safe_system_property);
    if is_safe_sysprop {
        return fb.emit_unknown_clean(span);
    }
    if let Some(source_mask) = catalog::classify_source_call_with_type(
        fb.language,
        &callee_raw,
        recv_str,
        recv_type_opt.as_deref(),
        &method_name,
    ) {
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
        fb.var_source_mask.insert(dst, source_mask);
        return dst;
    }

    // 4. Bitmask Sanitizers & Plane-1 Charset Narrowing (`html.escape`, `html.EscapeString`, `int`, etc.)
    if let Some(clear_mask) =
        catalog::classify_sanitizer(fb.language, &callee_raw, &method_name, &arg_texts)
    {
        let input_var = if let Some(&first_arg) = arg_vars.first() {
            first_arg
        } else if let Some(rv) = recv_expr_var {
            rv
        } else if let Some(recv) = recv_str {
            fb.get_or_alloc_var(recv)
        } else {
            fb.emit_unknown_clean(span)
        };
        let san_var = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst: san_var,
                src1: input_var,
                src2: 0,
                imm: clear_mask,
            },
            span,
        );
        if let Some(&p) = fb.var_param_origin.get(&input_var) {
            fb.var_param_origin.insert(san_var, p);
        }
        let prev = fb.var_sanitize_mask.get(&input_var).copied().unwrap_or(0);
        fb.var_sanitize_mask.insert(san_var, prev | clear_mask);

        if let Some(cs) = charset::charset_for_builtin_sanitizer(&callee_lower) {
            let mask_idx = fb.intern_charset_mask(cs);
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_INTERSECT,
                    aux: 0,
                    dst,
                    src1: san_var,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
            if let Some(&p) = fb.var_param_origin.get(&san_var) {
                fb.var_param_origin.insert(dst, p);
            }
            fb.var_sanitize_mask.insert(dst, prev | clear_mask);
            return dst;
        }
        return san_var;
    }

    // 4b. Substring-removal & Regex-strip sanitizers (`x.replace("'", "")`, `re.sub(r"[^a-z0-9]", "", x)`)
    if let Some(cs_var) = try_lower_charset_strip_call(
        fb,
        &callee_lower,
        &method_lower,
        resolved_recv_var,
        &arg_vars,
        &arg_const_strs,
        span,
    ) {
        return cs_var;
    }

    // 4c. Pointer / Buffer Out-Param Formatters & Writers (`snprintf`, `sprintf`, `fmt.Fprintf(&buf, ...)`,
    //     `io.WriteString(&buf, s)`, `buf.WriteString(s)`, `strcpy`/`strcat`):
    //     propagate taint AND reconstructed SQL/Bash/HTML template string directly into `buf`!
    if let Some(buf_ret) = try_lower_buffer_out_param_call(
        fb,
        &callee_lower,
        &method_lower,
        recv_str,
        resolved_recv_var,
        &arg_vars,
        &arg_texts,
        &arg_const_strs,
        span,
    ) {
        return buf_ret;
    }

    // 5. Security Sinks (`SQLi`, `CMDi`, `XSS`, `Path`, `SSRF`, `Deser`, `XXE`, `LDAP`, `XPath`, `Eval`, etc.)
    // Evaluated BEFORE string `.format` / taint-preserving transformers and BEFORE generic container
    // `.get`/`.put`/`.set`/`.add` so `response.getWriter().format(...)`, `requests.get`, `Paths.get`,
    // `new File(x)`, etc. ALWAYS emit `OP_SINK`!
    if let Some(spec) = catalog::classify_sink_with_type(
        fb.language,
        &callee_raw,
        recv_str,
        recv_type_opt.as_deref(),
        &method_name,
        &arg_texts,
        &arg_const_strs,
    ) {
        // Typestate override 1: XML parser created in-function (`DocumentBuilderFactory.newInstance()`)
        // checks `TS_XML_UNSAFE` instead of firing unconditionally when hardened via `setFeature`!
        if spec.rule_id == 7
            && method_name == "parse"
            && let Some(rv) = resolved_recv_var
            && fb.xml_parser_vars.contains(&rv)
        {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_CHECK,
                    dst: 7,
                    src1: rv,
                    src2: 0,
                    imm: TS_XML_UNSAFE,
                },
                span,
            );
            return fb.emit_unknown_clean(span);
        }

        // Typestate override 2: SnakeYAML `new Yaml(new SafeConstructor(...))` -> `TS_DESER_SAFE` (0 FP!)
        if spec.rule_id == 6
            && method_lower == "load"
            && let Some(rv) = resolved_recv_var
            && fb.safe_deser_vars.contains(&rv)
        {
            return fb.emit_unknown_clean(span);
        }

        // Precision override 3: Non-shell argv array/list in Java `Runtime.exec(args)` / `ProcessBuilder(args)`
        if spec.rule_id == 2
            && (method_name == "ProcessBuilder"
                || method_name == "command"
                || (method_name == "exec"
                    && (recv_str
                        .unwrap_or("")
                        .to_ascii_lowercase()
                        .contains("runtime")
                        || recv_type_opt
                            .as_deref()
                            .unwrap_or("")
                            .to_ascii_lowercase()
                            .contains("runtime"))))
            && let Some(&a0) = arg_vars.first()
            && is_safe_non_shell_argv(fb, a0)
        {
            return fb.emit_unknown_clean(span);
        }

        // Python `pathlib.Path` receiver methods (`p.read_text()`, `p.open("r")`, `p.exists()`)
        let is_py_path_recv_sink = spec.rule_id == 4
            && fb.language == "python"
            && matches!(
                method_name.as_str(),
                "read_text"
                    | "read_bytes"
                    | "write_text"
                    | "write_bytes"
                    | "open"
                    | "exists"
                    | "is_file"
                    | "unlink"
                    | "mkdir"
                    | "iterdir"
                    | "glob"
            );
        if is_py_path_recv_sink && let Some(rv) = resolved_recv_var {
            emit_sink_inst(
                fb,
                spec.rule_id,
                spec.hazard_mask,
                spec.secondary_lang,
                rv,
                span,
            );
        } else if let Some(pidx) = spec.primary_arg {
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
        } else if !arg_vars.is_empty() {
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
        } else if let Some(rv) = recv_expr_var.or_else(|| {
            recv_str.and_then(|r| {
                is_simple_ident(r.trim_start_matches('$')).then(|| fb.get_or_alloc_var(r))
            })
        }) {
            // 0-arg receiver sink (`pb.start()`, `cmd.output()`, `proc.run()`, `url.openConnection()`)
            emit_sink_inst(
                fb,
                spec.rule_id,
                spec.hazard_mask,
                spec.secondary_lang,
                rv,
                span,
            );
        }

        // Builder mutators (`pb.command(cmd)`, `c.arg(cmd)`, `c.args(args)`) also taint receiver var
        if matches!(method_name.as_str(), "arg" | "args" | "command")
            && let Some(r) = recv_str
            && is_simple_ident(r.trim_start_matches('$'))
        {
            let obj_var = fb.get_or_alloc_var(r);
            for &av in &arg_vars {
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: obj_var,
                        src1: obj_var,
                        src2: av,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(obj_var, obj_var, av);
            }
        }

        // Value-returning sink constructors/builders (`new File(x)`, `Paths.get(x)`, `Path(x)`,
        // `Command::new(x)`, `ProcessBuilder(x)`) propagate their tainted input var instead of returning clean!
        if catalog::is_value_returning_sink(&callee_lower, &method_lower) {
            let mut acc_opt = recv_expr_var;
            for &av in &arg_vars {
                acc_opt = Some(match acc_opt {
                    None => av,
                    Some(prev) => {
                        let tmp = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_MERGE,
                                aux: 0,
                                dst: tmp,
                                src1: prev,
                                src2: av,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_merge_metadata(tmp, prev, av);
                        tmp
                    }
                });
            }
            if let Some(acc) = acc_opt {
                if method_lower == "path"
                    || callee_lower == "pathlib.path"
                    || callee_lower == "paths.get"
                {
                    fb.path_vars.insert(acc);
                    if let Some(&a0) = arg_vars.first() {
                        fb.record_derived_from(acc, a0);
                    }
                }
                return acc;
            }
        }
        return fb.emit_unknown_clean(span);
    }

    // 6. Container map/dict/ordered-list/ConfigParser operations (`map.put("k", v)`, `map.get("k")`,
    //    `list.add(v)`, `list.remove(0)`, `list.get(0)`, `ConfigParser.set/get`)
    if let Some(recv) = recv_str
        && catalog::classify_source_expr(fb.language, recv).is_none()
        && is_simple_ident(recv.trim_start_matches('$'))
    {
        if method_name == "set" && arg_nodes.len() >= 3 {
            let obj_var = fb.get_or_alloc_var(recv);
            fb.config_parser_vars.insert(obj_var);
            emit_store_key_node(fb, obj_var, arg_nodes[1], arg_vars[2], span, depth + 1);
            return obj_var;
        }
        if matches!(
            method_name.as_str(),
            "put" | "set" | "setdefault" | "insert"
        ) && arg_nodes.len() >= 2
        {
            let obj_var = fb.get_or_alloc_var(recv);
            if method_name == "set" && fb.var_list_items.contains_key(&obj_var) {
                if let Some(idx_val) = resolve_const_int_node(fb, arg_nodes[0])
                    && let Some(items) = fb.var_list_items.get_mut(&obj_var)
                    && let Some(resolved) = resolve_list_index(items.len(), idx_val)
                {
                    items[resolved] = arg_vars[1];
                } else {
                    fb.var_list_items.remove(&obj_var);
                }
            }
            emit_store_key_node(fb, obj_var, arg_nodes[0], arg_vars[1], span, depth + 1);
            return obj_var;
        }
        if method_name == "clear" && arg_vars.is_empty() {
            let obj_var = fb.get_or_alloc_var(recv);
            if let Some(items) = fb.var_list_items.get_mut(&obj_var) {
                items.clear();
            }
            return obj_var;
        }
        if method_name == "get" && arg_nodes.len() >= 2 {
            let obj_var = fb.get_or_alloc_var(recv);
            let is_cfg_parser = fb.config_parser_vars.contains(&obj_var)
                || recv_type_opt
                    .as_deref()
                    .is_some_and(|t| t.to_ascii_lowercase().contains("configparser"))
                || recv.to_ascii_lowercase().contains("config")
                || recv.to_ascii_lowercase().contains("parser");
            if is_cfg_parser {
                return emit_load_key_node(fb, obj_var, arg_nodes[1], span, depth + 1);
            }
        }
        if matches!(
            method_name.as_str(),
            "get" | "getOrDefault" | "remove" | "pop"
        ) {
            let obj_var = fb.get_or_alloc_var(recv);
            // Exact ordered-list `.pop()` (0-arg)
            if method_name == "pop"
                && arg_nodes.is_empty()
                && let Some(items) = fb.var_list_items.get_mut(&obj_var)
                && let Some(popped) = items.pop()
            {
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst,
                        src1: popped,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, popped);
                return dst;
            }
            if !arg_nodes.is_empty() {
                // Exact ordered-list `.remove(idx)` / `.pop(idx)` (shifts subsequent elements down!)
                if matches!(method_name.as_str(), "remove" | "pop")
                    && fb.var_list_items.contains_key(&obj_var)
                {
                    if let Some(idx_val) = resolve_const_int_node(fb, arg_nodes[0]) {
                        let removed_opt = fb.var_list_items.get_mut(&obj_var).and_then(|items| {
                            resolve_list_index(items.len(), idx_val).map(|r| items.remove(r))
                        });
                        if let Some(removed) = removed_opt {
                            let dst = fb.alloc_tmp();
                            fb.emit(
                                MapleInst {
                                    op: OP_COPY,
                                    aux: 0,
                                    dst,
                                    src1: removed,
                                    src2: 0,
                                    imm: 0,
                                },
                                span,
                            );
                            fb.emit_copy_metadata(dst, removed);
                            return dst;
                        }
                    }
                    // Dynamic/value-based removal invalidates positional tracking (conservative fallback)
                    fb.var_list_items.remove(&obj_var);
                }

                // Exact ordered-list `.get(idx)`
                if method_name == "get"
                    && let Some(items) = fb.var_list_items.get(&obj_var).cloned()
                    && let Some(idx_val) = resolve_const_int_node(fb, arg_nodes[0])
                    && let Some(resolved) = resolve_list_index(items.len(), idx_val)
                {
                    let elem_v = items[resolved];
                    let dst = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_COPY,
                            aux: 0,
                            dst,
                            src1: elem_v,
                            src2: 0,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(dst, elem_v);
                    return dst;
                }

                let loaded = emit_load_key_node(fb, obj_var, arg_nodes[0], span, depth + 1);
                // High-precision Python nullability: 1-arg `dict.get(k)` (no default!) sets `TS_MAYBE_NULL`
                if fb.language == "python"
                    && method_name == "get"
                    && arg_nodes.len() == 1
                    && !fb.var_list_items.contains_key(&obj_var)
                    && !fb.config_parser_vars.contains(&obj_var)
                {
                    fb.emit(
                        MapleInst {
                            op: OP_TYPESTATE,
                            aux: TS_OP_SET,
                            dst: loaded,
                            src1: 0,
                            src2: 0,
                            imm: TS_MAYBE_NULL,
                        },
                        span,
                    );
                    fb.maybe_null_vars.insert(loaded);
                }
                if method_name == "getOrDefault"
                    && let Some(&def_v) = arg_vars.get(1)
                    && !fb.var_const_str.contains_key(&def_v)
                {
                    let tmp = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_MERGE,
                            aux: 0,
                            dst: tmp,
                            src1: loaded,
                            src2: def_v,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_merge_metadata(tmp, loaded, def_v);
                    return tmp;
                }
                return loaded;
            }
        }
        if matches!(method_name.as_str(), "add" | "append" | "push") && !arg_vars.is_empty() {
            let obj_var = fb.get_or_alloc_var(recv);
            // Update tracked ordered list items (1-arg append or 2-arg Java `list.add(idx, val)`)
            let added_val = if method_name == "add" && arg_vars.len() >= 2 {
                if fb.var_list_items.contains_key(&obj_var) {
                    if let Some(idx_val) = resolve_const_int_node(fb, arg_nodes[0])
                        && idx_val >= 0
                        && let Some(items) = fb.var_list_items.get_mut(&obj_var)
                        && (idx_val as usize) <= items.len()
                    {
                        items.insert(idx_val as usize, arg_vars[1]);
                    } else {
                        fb.var_list_items.remove(&obj_var);
                    }
                }
                arg_vars[1]
            } else {
                if let Some(items) = fb.var_list_items.get_mut(&obj_var) {
                    items.push(arg_vars[0]);
                }
                arg_vars[0]
            };
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: obj_var,
                    src1: obj_var,
                    src2: added_val,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(obj_var, obj_var, added_val);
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
            fb.emit_copy_metadata(dst, obj_var);
            return dst;
        }
    }

    // 7. Pure taint-preserving stdlib / string / encoding / path / option transformers
    if catalog::is_taint_preserving_transformer(&callee_lower, &method_lower) {
        let mut res = lower_taint_preserving_transformer(
            fb,
            &method_lower,
            recv_str,
            recv_expr_var,
            &arg_vars,
            &arg_const_strs,
            span,
        );
        // Dispatch any higher-order callbacks attached to the receiver (`JSONDecoder(object_hook=f).decode(x)`)
        // or passed directly (`json.loads(x, object_hook=f)`, `JSON.parse(x, reviver)`).
        res = dispatch_higher_order_callbacks(
            fb,
            &callee_lower,
            &method_lower,
            resolved_recv_var,
            &arg_vars,
            &arg_texts,
            res,
            span,
        );
        // Track relational derivation for path canonicalizers (`Path(bar).resolve()`, `os.path.join(...)`)
        if matches!(
            callee_lower.as_str(),
            "os.path.join" | "path.join" | "path.resolve" | "filepath.join"
        ) || method_lower == "resolve"
        {
            if let Some(rv) = resolved_recv_var {
                fb.record_derived_from(res, rv);
                fb.path_vars.insert(res);
            } else if let Some(&a0) = arg_vars.last() {
                fb.record_derived_from(res, a0);
                fb.path_vars.insert(res);
            }
        }
        // Apply Plane-1 charset intersection for alphabet-restricting encoders (`b64encode`, etc.)
        if let Some(cs) = charset::charset_for_builtin_sanitizer(&callee_lower) {
            let mask_idx = fb.intern_charset_mask(cs);
            let narrowed = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_INTERSECT,
                    aux: 0,
                    dst: narrowed,
                    src1: res,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
            fb.emit_copy_metadata(narrowed, res);
            res = narrowed;
        }
        return res;
    }

    // 8. Regular / Inter-procedural Call (`OP_ARG` + `OP_CALL_SUMMARY` + `PendingCallSite`)
    let receiver_var = resolved_recv_var.or_else(|| {
        recv_str.and_then(|r| {
            if is_simple_ident(r.trim_start_matches('$')) {
                Some(fb.get_or_alloc_var(r))
            } else {
                None
            }
        })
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

    let mut ret_var = fb.alloc_tmp();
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
    // Speculative secondary sink templates on unknown external calls receiving embedded SQL/HTML/Shell
    // templates (neutralized by `linker.rs` if the call resolves to an internal workspace function!).
    let mut emitted_spec_sinks: Vec<(u16, u32)> = Vec::new();
    for &av in &arg_vars {
        if !fb.var_const_str.contains_key(&av)
            && let Some(tpl) = fb.var_template_str.get(&av).cloned()
            && let Some((rule_id, haz, sec_lang)) = classify_embedded_template_sink(&tpl)
        {
            let (sblk, slocal) = emit_sink_inst(fb, rule_id, haz, Some(sec_lang), av, span);
            fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
            emitted_spec_sinks.push((av, rule_id));
        }
    }

    let norm_callee = normalize_var_name(fb.language, &callee_raw);
    let is_local_closure_var = receiver_opt.is_none() && fb.var_ids.contains_key(&norm_callee);
    let allows_bare_upper_ctor = matches!(fb.language, "python" | "cpp" | "kotlin" | "swift");
    let is_ctor_call = (receiver_opt.is_none()
        && (node_text(node).trim_start().starts_with("new ")
            || (allows_bare_upper_ctor
                && method_name
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_uppercase()))))
        || (method_name == "new"
            && recv_str.is_some_and(|r| r.chars().next().is_some_and(|c| c.is_ascii_uppercase())));

    // Closure variable invocation (`val = reader()` where `reader` is a local var carrying captured taint):
    // merge the callable variable's captured taint into `ret_var`!
    if is_local_closure_var && let Some(&closure_var) = fb.var_ids.get(&norm_callee) {
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst: ret_var,
                src1: ret_var,
                src2: closure_var,
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(ret_var, ret_var, closure_var);
    }

    // Constructor call (`new Wrapper(arg0)` / `Wrapper(arg0)` / `Wrapper.new(arg0)`):
    // propagate constructor arguments' taint into the constructed object instance `ret_var`!
    if is_ctor_call && !arg_vars.is_empty() {
        for &av in &arg_vars {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: ret_var,
                    src1: ret_var,
                    src2: av,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(ret_var, ret_var, av);
        }
    }

    // Receiver getter/accessor (`wrapper.getTheValue()`, `wrapper.getParam("k")`): propagate
    // receiver's stored field taint (from constructor `this.val = param`) into `ret_var`
    // (stays clean if receiver is clean!).
    let all_args_const_or_empty = arg_vars
        .iter()
        .all(|av| fb.var_const_str.contains_key(av) || fb.var_const_int.contains_key(av));
    if (method_lower.starts_with("get")
        || method_lower.starts_with("read")
        || method_lower.starts_with("fetch")
        || matches!(method_lower.as_str(), "param" | "value"))
        && arg_vars.len() <= 2
        && all_args_const_or_empty
        && let Some(rv) = receiver_var
        && recv_str.is_none_or(|r| !is_static_namespace_receiver(r))
    {
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst: ret_var,
                src1: ret_var,
                src2: rv,
                imm: 0,
            },
            span,
        );
    }

    // Assembly INT8 unseen-API micro-classifier (`mnet`): runs ONLY for calls not matched by
    // deterministic `catalog.rs` tables, tagging all speculative `OP_SOURCE`/`OP_SINK`/`OP_MERGE`
    // instructions so `linker.rs` neutralizes them to `OP_NOP` if the call resolves internally!
    if !is_local_closure_var && !is_ctor_call && !callee_raw.starts_with("__lambda_") {
        apply_mnet_speculative_inference(
            fb,
            cs_idx,
            &method_name,
            recv_str,
            recv_type_opt.as_deref(),
            receiver_var,
            &arg_vars,
            &arg_texts,
            &arg_const_strs,
            ret_var,
            &emitted_spec_sinks,
            span,
        );
    }

    let receiver_source_call = receiver_var.and_then(|rv| fb.var_from_call.get(&rv).copied());

    fb.call_sites.push(PendingCallSite {
        inst_idx: 0,
        callee_raw,
        receiver_name: receiver_opt,
        receiver_type: recv_type_opt,
        method_name,
        receiver_var,
        arg_vars: arg_vars.clone(),
        ret_var,
        arg_param_map,
        arg_sanitize_mask,
        ret_reaches_caller_ret: false,
        start_byte: span.0,
        end_byte: span.1,
        receiver_source_call,
        speculative_sink_insts: Vec::new(),
    });
    fb.call_locs.push((cs_idx, blk, local_off));
    fb.var_from_call.insert(ret_var, cs_idx);

    // Attach/dispatch higher-order callbacks (`JSONDecoder(object_hook=revive)`, `items.map(handler)`)
    ret_var = dispatch_higher_order_callbacks(
        fb,
        &callee_lower,
        &method_lower,
        receiver_var,
        &arg_vars,
        &arg_texts,
        ret_var,
        span,
    );

    ret_var
}

// -----------------------------------------------------------------------------
// Concrete Small-String, Base64, Ordered-List & Typestate Helpers
// -----------------------------------------------------------------------------

fn resolve_const_int_node(fb: &FnBuilder<'_>, node: NodeRef<'_, '_>) -> Option<i64> {
    let t = node_text(node).trim();
    if let Some(n) = parse_int_or_bool_literal(node.kind(), t) {
        return Some(n);
    }
    if let Some(rest) = t.strip_prefix('-')
        && let Ok(n) = rest.trim().parse::<i64>()
    {
        return Some(-n);
    }
    if is_simple_ident(t.trim_start_matches('$')) {
        let norm = normalize_var_name(fb.language, t);
        if let Some(&v) = fb.var_ids.get(&norm) {
            return fb.var_const_int.get(&v).copied();
        }
    }
    None
}

fn resolve_list_index(len: usize, idx: i64) -> Option<usize> {
    let resolved = if idx < 0 {
        (len as i64).checked_add(idx)?
    } else {
        idx
    };
    if resolved >= 0 && (resolved as usize) < len {
        Some(resolved as usize)
    } else {
        None
    }
}

fn eval_const_str_index(s: &str, idx: i64) -> Option<String> {
    let chars: Vec<char> = s.chars().collect();
    let pos = resolve_list_index(chars.len(), idx)?;
    Some(chars[pos].to_string())
}

fn eval_const_str_slice(s: &str, slice_txt: &str) -> Option<String> {
    let parts: Vec<&str> = slice_txt.split(':').collect();
    if parts.len() < 2 || parts.len() > 3 {
        return None;
    }
    if parts.len() == 3 && !parts[2].trim().is_empty() && parts[2].trim() != "1" {
        return None;
    }
    let chars: Vec<char> = s.chars().collect();
    let len = chars.len() as i64;
    let start = if parts[0].trim().is_empty() {
        0
    } else {
        let raw: i64 = parts[0].trim().parse().ok()?;
        let adj = if raw < 0 { len + raw } else { raw };
        adj.clamp(0, len) as usize
    };
    let end = if parts[1].trim().is_empty() {
        chars.len()
    } else {
        let raw: i64 = parts[1].trim().parse().ok()?;
        let adj = if raw < 0 { len + raw } else { raw };
        adj.clamp(0, len) as usize
    };
    if start > end {
        return Some(String::new());
    }
    Some(chars[start..end].iter().collect())
}

fn base64_encode_bytes(input: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = String::with_capacity(input.len().div_ceil(3) * 4);
    for chunk in input.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
        let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
        let n = (b0 << 16) | (b1 << 8) | b2;
        out.push(TABLE[((n >> 18) & 63) as usize] as char);
        out.push(TABLE[((n >> 12) & 63) as usize] as char);
        if chunk.len() > 1 {
            out.push(TABLE[((n >> 6) & 63) as usize] as char);
        } else {
            out.push('=');
        }
        if chunk.len() > 2 {
            out.push(TABLE[(n & 63) as usize] as char);
        } else {
            out.push('=');
        }
    }
    out
}

fn base64_decode_str(input: &str) -> Option<String> {
    let mut vals = Vec::with_capacity(input.len());
    for b in input.bytes() {
        if b.is_ascii_whitespace() || b == b'=' {
            continue;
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
    let mut bytes = Vec::with_capacity((vals.len() * 3) / 4);
    let mut i = 0;
    while i + 1 < vals.len() {
        let a = vals[i] as u32;
        let b = vals[i + 1] as u32;
        bytes.push(((a << 2) | (b >> 4)) as u8);
        if i + 2 < vals.len() {
            let c = vals[i + 2] as u32;
            bytes.push((((b & 0x0F) << 4) | (c >> 2)) as u8);
            if i + 3 < vals.len() {
                let d = vals[i + 3] as u32;
                bytes.push((((c & 0x03) << 6) | d) as u8);
            }
        }
        i += 4;
    }
    String::from_utf8(bytes).ok()
}

fn try_eval_const_string_call(
    fb: &mut FnBuilder<'_>,
    callee_lower: &str,
    method_lower: &str,
    recv_var: Option<u16>,
    arg_vars: &[u16],
    span: (u32, u32),
) -> Option<u16> {
    // 1. Free-function `len(s)`
    if method_lower == "len"
        && recv_var.is_none()
        && let Some(&a0) = arg_vars.first()
        && let Some(s) = fb.var_const_str.get(&a0)
    {
        return Some(fb.emit_const_int(s.chars().count() as i64, span));
    }

    // 2. Base64 encode/decode on concrete string (`<= 128` bytes)
    if matches!(
        method_lower,
        "b64encode" | "encodebase64" | "base64_encode" | "encodetostring" | "btoa"
    ) && let Some(&a0) = arg_vars.first()
        && let Some(s) = fb.var_const_str.get(&a0).cloned()
        && s.len() <= 96
    {
        let encoded = base64_encode_bytes(s.as_bytes());
        return Some(fb.emit_const_str(&encoded, span));
    }
    if (matches!(
        method_lower,
        "b64decode" | "decodebase64" | "base64_decode" | "atob"
    ) || (method_lower == "decode" && callee_lower.contains("base64")))
        && let Some(&a0) = arg_vars.first()
        && let Some(s) = fb.var_const_str.get(&a0).cloned()
        && s.len() <= 172
        && let Some(decoded) = base64_decode_str(&s)
        && decoded.len() <= 128
    {
        return Some(fb.emit_const_str(&decoded, span));
    }
    // `new String(bytes)` on a concrete string/bytes var preserves concrete string value
    if method_lower == "string"
        && recv_var.is_none()
        && let Some(&a0) = arg_vars.first()
        && let Some(s) = fb.var_const_str.get(&a0).cloned()
        && s.len() <= 128
    {
        return Some(fb.emit_const_str(&s, span));
    }

    // 3. Methods on a concrete string receiver `s` (`<= 128` bytes)
    let rv = recv_var?;
    let s = fb.var_const_str.get(&rv).cloned()?;
    if s.len() > 128 {
        return None;
    }

    match method_lower {
        "charat" => {
            let idx = *fb.var_const_int.get(arg_vars.first()?)?;
            let ch = eval_const_str_index(&s, idx)?;
            Some(fb.emit_const_str(&ch, span))
        }
        "substring" | "slice" => {
            let chars: Vec<char> = s.chars().collect();
            let a = *fb.var_const_int.get(arg_vars.first()?)?;
            let start = if a < 0 {
                ((chars.len() as i64) + a).clamp(0, chars.len() as i64) as usize
            } else {
                (a as usize).min(chars.len())
            };
            let end = if let Some(&b_v) = arg_vars.get(1) {
                let b = *fb.var_const_int.get(&b_v)?;
                if b < 0 {
                    ((chars.len() as i64) + b).clamp(0, chars.len() as i64) as usize
                } else {
                    (b as usize).min(chars.len())
                }
            } else {
                chars.len()
            };
            if start <= end {
                let sub: String = chars[start..end].iter().collect();
                Some(fb.emit_const_str(&sub, span))
            } else {
                None
            }
        }
        "substr" => {
            let chars: Vec<char> = s.chars().collect();
            let a = *fb.var_const_int.get(arg_vars.first()?)?;
            let start = (a.max(0) as usize).min(chars.len());
            let count = if let Some(&len_v) = arg_vars.get(1) {
                (*fb.var_const_int.get(&len_v)?).max(0) as usize
            } else {
                chars.len().saturating_sub(start)
            };
            let end = (start + count).min(chars.len());
            let sub: String = chars[start..end].iter().collect();
            Some(fb.emit_const_str(&sub, span))
        }
        "len" | "length" => Some(fb.emit_const_int(s.chars().count() as i64, span)),
        "tolowercase" | "lower" | "to_lowercase" | "lowercase" => {
            Some(fb.emit_const_str(&s.to_lowercase(), span))
        }
        "touppercase" | "upper" | "to_uppercase" | "uppercase" => {
            Some(fb.emit_const_str(&s.to_uppercase(), span))
        }
        "trim" | "strip" | "trimspace" => Some(fb.emit_const_str(s.trim(), span)),
        "getbytes" | "encode" | "decode" | "tostring" | "to_string" => {
            Some(fb.emit_const_str(&s, span))
        }
        "replace" => {
            let old = fb.var_const_str.get(arg_vars.first()?)?.clone();
            let new = fb.var_const_str.get(arg_vars.get(1)?)?.clone();
            let out = s.replace(&old, &new);
            if out.len() <= 128 {
                Some(fb.emit_const_str(&out, span))
            } else {
                None
            }
        }
        "startswith" | "starts_with" => {
            let p = fb.var_const_str.get(arg_vars.first()?)?;
            Some(fb.emit_const_int(i64::from(s.starts_with(p.as_str())), span))
        }
        "endswith" | "ends_with" => {
            let p = fb.var_const_str.get(arg_vars.first()?)?;
            Some(fb.emit_const_int(i64::from(s.ends_with(p.as_str())), span))
        }
        "contains" => {
            let sub = fb.var_const_str.get(arg_vars.first()?)?;
            Some(fb.emit_const_int(i64::from(s.contains(sub.as_str())), span))
        }
        "indexof" | "find" => {
            let sub = fb.var_const_str.get(arg_vars.first()?)?;
            let pos = s.find(sub.as_str()).map(|i| i as i64).unwrap_or(-1);
            Some(fb.emit_const_int(pos, span))
        }
        _ => None,
    }
}

fn is_xxe_hardening_call(arg_texts: &[String], arg_const_strs: &[Option<String>]) -> bool {
    let k = arg_const_strs
        .first()
        .and_then(|o| o.as_deref())
        .or_else(|| arg_texts.first().map(String::as_str))
        .unwrap_or("")
        .to_ascii_lowercase();
    let v = arg_const_strs
        .get(1)
        .and_then(|o| o.as_deref())
        .or_else(|| arg_texts.get(1).map(String::as_str))
        .unwrap_or("")
        .trim()
        .to_ascii_lowercase();
    (k.contains("disallow-doctype-decl") && v == "true")
        || ((k.contains("external-general-entities")
            || k.contains("external-parameter-entities")
            || k.contains("load-external-dtd")
            || k.contains("support_dtd")
            || k.contains("is_supporting_external_entities"))
            && v == "false")
        || (k.contains("feature_secure_processing") && v == "true")
        || ((k.contains("access_external_dtd") || k.contains("access_external_schema"))
            && (v.is_empty() || v == "\"\"" || v == "''"))
}

fn is_safe_non_shell_argv(fb: &FnBuilder<'_>, argv_var: u16) -> bool {
    if let Some(items) = fb.var_list_items.get(&argv_var)
        && let Some(&first_elem) = items.first()
        && let Some(bin) = fb.var_const_str.get(&first_elem)
    {
        return !catalog::is_shell_binary(bin);
    }
    false
}

fn try_lower_charset_strip_call(
    fb: &mut FnBuilder<'_>,
    callee_lower: &str,
    method_lower: &str,
    recv_var: Option<u16>,
    arg_vars: &[u16],
    arg_const_strs: &[Option<String>],
    span: (u32, u32),
) -> Option<u16> {
    let (input_var, pat, repl, is_regex) = if callee_lower == "re.sub" && arg_vars.len() >= 3 {
        (
            arg_vars[2],
            arg_const_strs[0].as_deref()?,
            arg_const_strs[1].as_deref()?,
            true,
        )
    } else if matches!(method_lower, "replaceall" | "gsub") && arg_vars.len() >= 2 {
        (
            recv_var?,
            arg_const_strs[0].as_deref()?,
            arg_const_strs[1].as_deref()?,
            true,
        )
    } else if method_lower == "replace" && arg_vars.len() >= 2 {
        (
            recv_var?,
            arg_const_strs[0].as_deref()?,
            arg_const_strs[1].as_deref()?,
            false,
        )
    } else {
        return None;
    };

    let cs = if is_regex {
        charset::charset_for_regex_strip(pat)
            .or_else(|| charset::charset_for_removed_substring(pat))?
    } else {
        charset::charset_for_removed_substring(pat)?
    };

    // Soundness check: replacement string must not reintroduce any removed byte!
    let repl_bytes = charset::unescape_literal_bytes(repl);
    if !MapleCharSet128::from_bytes(&repl_bytes)
        .difference(cs)
        .is_empty()
    {
        return None;
    }

    let mask_idx = fb.intern_charset_mask(cs);
    let narrowed = fb.alloc_tmp();
    fb.emit(
        MapleInst {
            op: OP_CHARSET_INTERSECT,
            aux: 0,
            dst: narrowed,
            src1: input_var,
            src2: 0,
            imm: mask_idx,
        },
        span,
    );
    fb.emit_copy_metadata(narrowed, input_var);

    let mut clear_mask = charset::hazards_cleared_by_charset(cs);
    if pat.contains("..") {
        clear_mask |= HAZ_PATH;
    }
    if clear_mask != 0 {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst,
                src1: narrowed,
                src2: 0,
                imm: clear_mask,
            },
            span,
        );
        fb.emit_copy_metadata(dst, narrowed);
        let prev = fb.var_sanitize_mask.get(&input_var).copied().unwrap_or(0);
        fb.var_sanitize_mask.insert(dst, prev | clear_mask);
        return Some(dst);
    }

    Some(narrowed)
}

fn lower_taint_preserving_transformer(
    fb: &mut FnBuilder<'_>,
    method_lower: &str,
    recv_str: Option<&str>,
    recv_expr_var: Option<u16>,
    arg_vars: &[u16],
    arg_const_strs: &[Option<String>],
    span: (u32, u32),
) -> u16 {
    // Resolve receiver variable (skip static namespaces like `URLDecoder`, `String`, `fmt`, `os.path`)
    let recv_val = if let Some(rv) = recv_expr_var {
        Some(rv)
    } else if let Some(r) = recv_str {
        if let Some(mask) = catalog::classify_source_expr(fb.language, r) {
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
            Some(tmp)
        } else if is_static_namespace_receiver(r) {
            None
        } else if let Some((obj_t, field_n)) = decompose_field_lhs(r) {
            if is_static_namespace_receiver(&obj_t) {
                None
            } else {
                let obj_v = fb.get_or_alloc_var(&obj_t);
                let tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_LOAD_KEY,
                        aux: 1,
                        dst: tmp,
                        src1: obj_v,
                        src2: 0,
                        imm: fnv1a_56(field_n.as_bytes()),
                    },
                    span,
                );
                Some(tmp)
            }
        } else if is_simple_ident(r.trim_start_matches('$')) {
            Some(fb.get_or_alloc_var(r))
        } else {
            None
        }
    } else {
        None
    };

    // Chained StringBuilder/StringBuffer `.append(x)` also mutates the root builder variable!
    if method_lower == "append"
        && let (Some(r), Some(&av0)) = (recv_str, arg_vars.first())
    {
        let root_ident = r.split(['.', '(', '[']).next().unwrap_or("").trim();
        let norm_root = normalize_var_name(fb.language, root_ident);
        if let Some(&root_var) = fb.var_ids.get(&norm_root) {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: root_var,
                    src1: root_var,
                    src2: av0,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(root_var, root_var, av0);
        }
    }

    // Format string from receiver (`"...{}".format(x)`) or first arg (`fmt.Sprintf("...%s", x)`, `format!("...{}", x)`)
    let recv_const_fmt = recv_val.and_then(|v| fb.var_const_str.get(&v).cloned());
    let arg0_const_fmt = arg_const_strs.first().and_then(|o| o.clone());

    let (mut acc, start_idx) = if let Some(rv) = recv_val {
        (rv, 0)
    } else if let Some(&first) = arg_vars.first() {
        (first, 1)
    } else {
        return fb.emit_unknown_clean(span);
    };

    // Preserve call origin & template for 0-arg or fallback unwrappers (`x.trim()`, `load(x).unwrap_or_default()`)
    let orig_call = fb.var_from_call.get(&acc).copied();
    let orig_tpl = fb.var_template_str.get(&acc).cloned();
    let orig_san = fb.var_sanitize_mask.get(&acc).copied();

    if arg_vars.len() <= start_idx {
        // Unary transformer (e.g. `x.trim()`, `x.to_string()`, `load(x).unwrap_or_default()`, `x.decode()`):
        // emit `OP_COPY` preserving all metadata including `var_from_call` and `var_template_str`.
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: acc,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, acc);
        return dst;
    }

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

    if let Some(oc) = orig_call {
        fb.var_from_call.insert(acc, oc);
    }
    if let Some(os) = orig_san {
        fb.var_sanitize_mask.insert(acc, os);
    }

    // Reconstruct format string template when format pattern is statically known
    if matches!(method_lower, "format" | "format!" | "sprintf" | "fmt") {
        let fmt_str = recv_const_fmt.or(arg0_const_fmt);
        let val_args = if recv_val.is_some() {
            arg_vars
        } else if arg_vars.len() > 1 {
            &arg_vars[1..]
        } else {
            &[]
        };
        if let Some(fs) = fmt_str {
            let tpl = format_template_with_args(&fs, val_args, fb);
            fb.var_const_str.remove(&acc);
            fb.var_template_str.insert(acc, tpl);
        }
    } else if matches!(
        method_lower,
        "decode"
            | "encode"
            | "replace"
            | "replaceall"
            | "gsub"
            | "substring"
            | "substr"
            | "slice"
            | "unwrap_or"
            | "orelse"
    ) && let Some(tpl) = orig_tpl
    {
        // Keep original dynamic template across encoding/fallback/slice transforms
        if tpl.contains(TAINT_SENTINEL) {
            fb.var_template_str.insert(acc, tpl);
        }
    }

    acc
}

fn emit_sink_inst(
    fb: &mut FnBuilder<'_>,
    rule_id: u32,
    hazard_mask: u64,
    secondary_lang: Option<&'static str>,
    arg_var: u16,
    span: (u32, u32),
) -> (u32, usize) {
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
    (blk, local_off)
}

// -----------------------------------------------------------------------------
// Guard Predicate Extraction (`OP_GUARD_SANITIZE` + `OP_CHARSET_GUARD` + `OP_TYPESTATE`)
// -----------------------------------------------------------------------------

fn extract_guard_sanitizers(fb: &mut FnBuilder<'_>, cond: NodeRef<'_, '_>) -> Vec<GuardSpec> {
    let mut out = Vec::new();
    extract_guard_sanitizers_rec(fb, cond, false, &mut out, 0);
    out
}

/// Resolves a guarded target expression (`x`, `u.netloc`, `u.Hostname()`, `urlparse(bar).netloc`,
/// `str(p)`) into `(target_var_id, optional_root_parent_var, is_url_component)`.
fn resolve_guarded_target(
    fb: &mut FnBuilder<'_>,
    expr: NodeRef<'_, '_>,
) -> Option<(u16, Option<u16>, bool)> {
    let t = node_text(expr).trim();
    if is_simple_ident(t.trim_start_matches('$')) {
        let v = fb.get_or_alloc_var(t);
        let pvar = fb.root_parent_var(v);
        let is_url = fb.url_derived_vars.contains(&v);
        return Some((v, pvar, is_url));
    }
    // Member access `u.netloc` / `u.hostname` / `u.scheme` / `u.Host` / `u.Scheme`
    if let Some((obj_txt, field_name)) = decompose_field_lhs(t) {
        let fl = field_name.to_ascii_lowercase();
        let is_url = matches!(
            fl.as_str(),
            "netloc" | "hostname" | "host" | "scheme" | "protocol" | "origin" | "port" | "href"
        );
        let obj_v = fb.get_or_alloc_var(&obj_txt);
        let root_parent = fb.root_parent_var(obj_v).or(Some(obj_v));
        return Some((
            obj_v,
            root_parent,
            is_url || fb.url_derived_vars.contains(&obj_v),
        ));
    }
    // Zero-arg URL/string accessor call: `u.Hostname()`, `u.Scheme()`, `str(p)`, `urlparse(bar).netloc`
    let tl = t.to_ascii_lowercase();
    if tl.contains(".hostname()")
        || tl.contains(".scheme()")
        || tl.contains(".gethost()")
        || tl.contains(".netloc")
        || tl.contains(".hostname")
        || tl.starts_with("str(")
    {
        let ids = collect_identifiers_vec(expr);
        for id in ids {
            let norm = normalize_var_name(fb.language, &id);
            if let Some(&v) = fb.var_ids.get(&norm) {
                let root = fb.root_parent_var(v);
                let is_url = tl.contains("host")
                    || tl.contains("netloc")
                    || tl.contains("scheme")
                    || tl.contains("url")
                    || fb.url_derived_vars.contains(&v);
                return Some((v, root, is_url));
            }
        }
    }
    None
}

/// Extracts all constant string literals from a tuple/list/set/array literal expression
/// (e.g., `("a", "b")`, `['google.com']`, `{"status", "info"}`).
fn extract_literal_allowlist_strings(node: NodeRef<'_, '_>) -> Option<Vec<String>> {
    let raw = node_text(node).trim();
    if !(raw.starts_with('(')
        || raw.starts_with('[')
        || raw.starts_with('{')
        || raw.starts_with("set(")
        || raw.starts_with("frozenset("))
    {
        return None;
    }
    let mut lits = Vec::new();
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let k = cur.kind();
        let t = node_text(cur).trim();
        if is_string_kind(k)
            || (cur.children().next().is_none() && is_quoted_string_literal_text(t))
        {
            lits.push(unquote_string(t));
            continue;
        }
        // Reject if container holds dynamic identifiers (except `set` / `frozenset` wrapper)
        if is_ident_kind(k) && !matches!(t, "set" | "frozenset") {
            return None;
        }
        push_children_rev(&mut stack, cur);
    }
    (!lits.is_empty()).then_some(lits)
}

fn extract_guard_sanitizers_rec(
    fb: &mut FnBuilder<'_>,
    mut cond: NodeRef<'_, '_>,
    mut negated: bool,
    guards: &mut Vec<GuardSpec>,
    depth: u32,
) {
    if depth > 16 {
        return;
    }
    // Unwrap parentheses and leading unary `!` / `not`
    for _ in 0..16 {
        let kids: Vec<_> = cond
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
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

    let kids: Vec<_> = cond
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();

    // 0. Compound boolean clauses via De Morgan's Law:
    //    - `a && b` / `a and b` when `!negated`: BOTH guards hold on true
    //    - `a || b` / `a or b` when `negated`: BOTH guards hold on false (e.g. `if a not in X or b not in Y: return`)
    if kids.len() >= 3 {
        let op = node_text(kids[1]).trim();
        if (!negated && matches!(op, "&&" | "and")) || (negated && matches!(op, "||" | "or")) {
            extract_guard_sanitizers_rec(fb, kids[0], negated, guards, depth + 1);
            extract_guard_sanitizers_rec(fb, kids[2], negated, guards, depth + 1);
            return;
        }
    }

    // 0b. Simple truthiness null-check (`if x:` / `if not x: return`) clears `TS_MAYBE_NULL`
    let cond_txt = node_text(cond).trim();
    if is_simple_ident(cond_txt.trim_start_matches('$')) {
        let norm = normalize_var_name(fb.language, cond_txt);
        if let Some(&v) = fb.var_ids.get(&norm)
            && fb.maybe_null_vars.contains(&v)
        {
            guards.push(GuardSpec {
                var_id: v,
                parent_var: None,
                clear_mask: 0,
                charset_mask: None,
                clear_typestate: TS_MAYBE_NULL,
                on_true: !negated,
            });
        }
        return;
    }

    // 1. Boolean validator / regex / allowlist / negative-substring call
    if let Some(parts) = decompose_call(cond) {
        let callee_raw = parts.callee_raw;
        let callee_lower = callee_raw.to_ascii_lowercase();
        let args = parts.args;
        let (recv_opt, method) = split_callee(&callee_raw);
        let method_lower = method.to_ascii_lowercase();

        // 1a. Regex matching guards (`re.match(pat, x)`, `re.fullmatch(pat, x)`, `x.matches(pat)`,
        //     `regexp.MustCompile(pat).MatchString(x)`, `regexp.MatchString(pat, x)`, `/pat/.test(x)`,
        //     `preg_match(pat, x)`)
        let is_regex_call = matches!(
            callee_lower.as_str(),
            "re.match"
                | "re.fullmatch"
                | "re.search"
                | "pattern.matches"
                | "regexp.matchstring"
                | "preg_match"
        ) || matches!(
            method_lower.as_str(),
            "matches" | "fullmatch" | "matchstring"
        ) || (method_lower == "test"
            && recv_opt.as_deref().is_some_and(|r| {
                r.trim().starts_with('/')
                    || r.to_ascii_lowercase().contains("reg")
                    || r.to_ascii_lowercase().contains("pat")
            }))
            || (method_lower == "match"
                && recv_opt.as_deref().is_some_and(|r| {
                    let norm = normalize_var_name(fb.language, r);
                    fb.var_ids
                        .get(&norm)
                        .is_some_and(|v| fb.var_regex_charset.contains_key(v))
                }));
        if is_regex_call {
            let (require_start, require_end) = match method_lower.as_str() {
                "fullmatch" | "matches" => (false, false),
                "match" => (false, true),
                _ => (true, true),
            };
            // Determine `(compiled_charset, target_arg_or_recv)`
            let mut regex_cs: Option<MapleCharSet128> = None;
            let mut target_info: Option<(u16, Option<u16>, bool)> = None;

            // Case A: `re.match(pat, x)` / `Pattern.matches(pat, x)` / `regexp.MatchString(pat, x)`
            if args.len() >= 2 {
                let pat_txt = node_text(args[0]).trim();
                if is_quoted_string_literal_text(pat_txt) {
                    let pat = unquote_string(pat_txt);
                    regex_cs =
                        charset::compile_anchored_regex_charset(&pat, require_start, require_end);
                } else if is_simple_ident(pat_txt) {
                    let norm = normalize_var_name(fb.language, pat_txt);
                    regex_cs = fb
                        .var_ids
                        .get(&norm)
                        .and_then(|v| fb.var_regex_charset.get(v).copied());
                }
                target_info = resolve_guarded_target(fb, args[1]);
            }
            // Case B: `x.matches(pat)` (receiver is target, arg 0 is pattern)
            else if args.len() == 1
                && method_lower == "matches"
                && let Some(ref recv) = recv_opt
                && is_quoted_string_literal_text(node_text(args[0]).trim())
            {
                let pat = unquote_string(node_text(args[0]).trim());
                regex_cs = charset::compile_anchored_regex_charset(&pat, false, false);
                if let Some(rn) = parts.receiver_node {
                    target_info = resolve_guarded_target(fb, rn);
                } else if is_simple_ident(recv.trim_start_matches('$')) {
                    let v = fb.get_or_alloc_var(recv);
                    target_info =
                        Some((v, fb.root_parent_var(v), fb.url_derived_vars.contains(&v)));
                }
            }
            // Case C: `regexp.MustCompile(pat).MatchString(x)` / `/pat/.test(x)` / `compiled_re.match(x)`
            else if args.len() == 1 {
                if let Some(ref recv) = recv_opt {
                    let rtrim = recv.trim();
                    if rtrim.starts_with('/') {
                        regex_cs = charset::compile_anchored_regex_charset(
                            rtrim,
                            require_start,
                            require_end,
                        );
                    } else if let Some(pat) = extract_inline_regex_arg(rtrim) {
                        regex_cs = charset::compile_anchored_regex_charset(
                            &pat,
                            require_start,
                            require_end,
                        );
                    } else if is_simple_ident(rtrim) {
                        let norm = normalize_var_name(fb.language, rtrim);
                        regex_cs = fb
                            .var_ids
                            .get(&norm)
                            .and_then(|v| fb.var_regex_charset.get(v).copied());
                    }
                }
                target_info = resolve_guarded_target(fb, args[0]);
            }

            if let (Some(cs), Some((v, pvar, is_url))) = (regex_cs, target_info) {
                let mut clear_mask = charset::hazards_cleared_by_charset(cs);
                if is_url {
                    clear_mask |= HAZ_SSRF | HAZ_REDIRECT;
                }
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask,
                    charset_mask: Some(cs),
                    clear_typestate: 0,
                    on_true: !negated,
                });
                return;
            }
            // Conservative: if regex pattern was a literal wildcard like `.*` that failed
            // `compile_anchored_regex_charset`, do NOT fall through and falsely clear taint!
            if args
                .first()
                .is_some_and(|a| is_quoted_string_literal_text(node_text(*a).trim()))
            {
                return;
            }
        }

        // 1b. Go `strings.ContainsAny(x, chars)` / `strings.Contains(x, "..")` -> negative substring guard!
        if callee_lower == "strings.containsany" && args.len() >= 2 {
            let chars_txt = node_text(args[1]).trim();
            if is_quoted_string_literal_text(chars_txt)
                && let Some((v, pvar, _)) = resolve_guarded_target(fb, args[0])
            {
                let unesc = charset::unescape_literal_bytes(&unquote_string(chars_txt));
                let cs = charset::charset_excluding_bytes(&unesc);
                let mut clear_mask = charset::hazards_cleared_by_charset(cs);
                if unesc.contains(&b'\r') || unesc.contains(&b'\n') {
                    clear_mask |= HAZ_HEADER | HAZ_LOGI;
                }
                if unesc.contains(&b'/') || unesc.contains(&b'\\') {
                    clear_mask |= HAZ_PATH;
                }
                // Safe on FALSE (`if strings.ContainsAny(x, ...) { return }`)
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask,
                    charset_mask: Some(cs),
                    clear_typestate: 0,
                    on_true: negated,
                });
                return;
            }
        }
        if callee_lower == "strings.contains" && args.len() >= 2 {
            let sub_txt = node_text(args[1]).trim();
            if is_quoted_string_literal_text(sub_txt)
                && let Some((v, pvar, _)) = resolve_guarded_target(fb, args[0])
            {
                let needle = unquote_string(sub_txt);
                let cs = charset::charset_for_removed_substring(&needle);
                let mut clear_mask = cs.map(charset::hazards_cleared_by_charset).unwrap_or(0);
                if needle.contains("..") {
                    clear_mask |= HAZ_PATH;
                }
                if needle.contains('\r') || needle.contains('\n') {
                    clear_mask |= HAZ_HEADER | HAZ_LOGI;
                }
                if cs.is_some() || clear_mask != 0 {
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask,
                        charset_mask: cs,
                        clear_typestate: 0,
                        on_true: negated,
                    });
                    return;
                }
            }
        }

        // 1c. Distinguish `bar.contains("..")` / `bar.includes("..")` (negative substring guard, safe on FALSE)
        //     from `ALLOWED.contains(bar)` / `set.has(bar)` / `["a","b"].includes(bar)` (allowlist guard, safe on TRUE)!
        if matches!(
            method_lower.as_str(),
            "contains" | "includes" | "has" | "include?"
        ) && args.len() == 1
        {
            let arg_txt = node_text(args[0]).trim();
            if is_quoted_string_literal_text(arg_txt) {
                // Negative substring guard: `if bar.contains("..") { return }` -> safe on FALSE!
                let needle = unquote_string(arg_txt);
                let target_info = parts
                    .receiver_node
                    .and_then(|rn| resolve_guarded_target(fb, rn))
                    .or_else(|| {
                        recv_opt.as_deref().and_then(|r| {
                            is_simple_ident(r.trim_start_matches('$')).then(|| {
                                let v = fb.get_or_alloc_var(r);
                                (v, fb.root_parent_var(v), fb.url_derived_vars.contains(&v))
                            })
                        })
                    });
                if let Some((v, pvar, _)) = target_info {
                    let cs = charset::charset_for_removed_substring(&needle);
                    let mut clear_mask = cs.map(charset::hazards_cleared_by_charset).unwrap_or(0);
                    if needle.contains("..") {
                        clear_mask |= HAZ_PATH;
                    }
                    if needle.contains('\r') || needle.contains('\n') {
                        clear_mask |= HAZ_HEADER | HAZ_LOGI;
                    }
                    if cs.is_some() || clear_mask != 0 {
                        guards.push(GuardSpec {
                            var_id: v,
                            parent_var: pvar,
                            clear_mask,
                            charset_mask: cs,
                            clear_typestate: 0,
                            on_true: negated,
                        });
                    }
                }
                return;
            }
            // Allowlist membership call: `set.contains(x)` / `set.has(x)` / `["a", "b"].includes(x)`
            if let Some((v, pvar, is_url)) = resolve_guarded_target(fb, args[0]) {
                let cs = parts
                    .receiver_node
                    .and_then(extract_literal_allowlist_strings)
                    .and_then(|lits| charset::charset_for_literal_allowlist(&lits))
                    .or_else(|| {
                        recv_opt.as_deref().and_then(|r| {
                            let norm = normalize_var_name(fb.language, r);
                            fb.var_ids
                                .get(&norm)
                                .and_then(|rv| fb.var_allowlist_charset.get(rv).copied())
                        })
                    });
                let clear_mask = if cs.is_some() {
                    ALL_INJECTION_HAZ
                } else if is_url {
                    HAZ_SSRF | HAZ_REDIRECT | HAZ_PATH | HAZ_CMDI | HAZ_SQLI | HAZ_XSS
                } else {
                    HAZ_SSRF | HAZ_PATH | HAZ_REDIRECT | HAZ_CMDI | HAZ_SQLI | HAZ_XSS
                };
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask,
                    charset_mask: cs,
                    clear_typestate: 0,
                    on_true: !negated,
                });
                return;
            }
        }

        // 1d. Built-in character-predicate guards (`x.isalnum()`, `x.isalpha()`, `x.isdigit()`, `x.isnumeric()`)
        if let Some(cs) = charset::charset_for_builtin_sanitizer(&callee_lower)
            && matches!(
                method_lower.as_str(),
                "isalnum"
                    | "isalpha"
                    | "isdigit"
                    | "isnumeric"
                    | "isdecimal"
                    | "is_alphanumeric"
                    | "is_numeric"
                    | "is_ascii_alphanumeric"
            )
        {
            let target_info = parts
                .receiver_node
                .and_then(|rn| resolve_guarded_target(fb, rn))
                .or_else(|| {
                    recv_opt.as_deref().and_then(|r| {
                        is_simple_ident(r.trim_start_matches('$')).then(|| {
                            let v = fb.get_or_alloc_var(r);
                            (v, fb.root_parent_var(v), fb.url_derived_vars.contains(&v))
                        })
                    })
                });
            if let Some((v, pvar, _)) = target_info {
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask: ALL_INJECTION_HAZ,
                    charset_mask: Some(cs),
                    clear_typestate: 0,
                    on_true: !negated,
                });
                return;
            }
        }

        // 1e. General catalog guard predicates (`isValid(x)`, `p.startswith(base)`, `is_relative_to(base)`, etc.)
        if let Some(clear_mask) = catalog::classify_guard_predicate(&callee_raw, &method) {
            let mut targets: Vec<(u16, Option<u16>, bool)> = Vec::new();
            let mut has_url_arg = false;
            if let Some(rn) = parts.receiver_node
                && let Some(t) = resolve_guarded_target(fb, rn)
            {
                has_url_arg |= t.2;
                targets.push(t);
            } else if let Some(ref recv) = recv_opt
                && is_simple_ident(recv.trim_start_matches('$'))
                && !recv.chars().all(|c| c.is_uppercase() || c == '_')
            {
                let v = fb.get_or_alloc_var(recv);
                let is_url = fb.url_derived_vars.contains(&v);
                has_url_arg |= is_url;
                targets.push((v, fb.root_parent_var(v), is_url));
            }
            for arg in args {
                if let Some(t) = resolve_guarded_target(fb, arg) {
                    has_url_arg |= t.2;
                    if !targets.iter().any(|(vid, _, _)| *vid == t.0) {
                        targets.push(t);
                    }
                }
            }
            let is_named_validator = method_lower.starts_with("is_safe")
                || method_lower.starts_with("issafe")
                || method_lower.starts_with("verify_")
                || method_lower.starts_with("validate")
                || method_lower.starts_with("is_valid")
                || method_lower.starts_with("isvalid");
            let guard_cs = is_named_validator
                .then(|| mnet_guard_mask_and_charset(&callee_lower, has_url_arg).1);
            for (v, pvar, is_url) in targets {
                let mut mask = clear_mask;
                if is_url {
                    mask |= HAZ_SSRF | HAZ_REDIRECT;
                }
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask: mask,
                    charset_mask: guard_cs,
                    clear_typestate: 0,
                    on_true: !negated,
                });
            }
            return;
        }

        // 1f. MNET0002 unseen boolean guard predicates (`is_allowed_origin(target)`,
        //     `host_in_allowlist(host)`, `validator.is_allowed_redirect(target)`, etc.)
        let recv_type_opt = fb.lookup_var_type(recv_opt.as_deref());
        let lang = if fb.language == "php_only" {
            "php"
        } else {
            fb.language
        };
        let mut has_url_arg = false;
        let mut targets: Vec<(u16, Option<u16>, bool)> = Vec::new();
        if let Some(rn) = parts.receiver_node
            && let Some(t) = resolve_guarded_target(fb, rn)
        {
            has_url_arg |= t.2;
            targets.push(t);
        } else if let Some(ref recv) = recv_opt
            && is_simple_ident(recv.trim_start_matches('$'))
            && !recv.chars().all(|c| c.is_uppercase() || c == '_')
            && !is_static_namespace_receiver(recv)
        {
            let v = fb.get_or_alloc_var(recv);
            let is_url = fb.url_derived_vars.contains(&v);
            has_url_arg |= is_url;
            targets.push((v, fb.root_parent_var(v), is_url));
        }
        let arg_count = args.len();
        for arg in args {
            if let Some(t) = resolve_guarded_target(fb, arg) {
                has_url_arg |= t.2;
                if !targets.iter().any(|(vid, _, _)| *vid == t.0) {
                    targets.push(t);
                }
            }
        }
        if !targets.is_empty() {
            let feat_input = mnet::CallFeatureInput {
                callee_name: &method,
                receiver_raw: recv_opt.as_deref().unwrap_or(""),
                receiver_type: recv_type_opt.as_deref().unwrap_or(""),
                arg_count,
                lang,
                has_url_arg,
                is_in_condition: true,
                ..Default::default()
            };
            if matches!(
                mnet::infer_unseen_api(&feat_input),
                Some(mnet::InferredApiRole::GuardPredicate)
            ) {
                let (clear_mask, guard_cs) =
                    mnet_guard_mask_and_charset(&callee_lower, has_url_arg);
                for (v, pvar, is_url) in targets {
                    let mut mask = clear_mask;
                    if is_url {
                        mask |= HAZ_SSRF | HAZ_REDIRECT;
                    }
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask: mask,
                        charset_mask: Some(guard_cs),
                        clear_typestate: 0,
                        on_true: !negated,
                    });
                }
            }
        }
        return;
    }

    // 2. Python two-token `not in` (`[lhs, "not", "in", rhs]`) and `is not None` (`[lhs, "is", "not", "None"]`)
    if kids.len() == 4 {
        let op1 = node_text(kids[1]).trim();
        let op2 = node_text(kids[2]).trim();
        if op1 == "not" && op2 == "in" {
            extract_in_guard(fb, kids[0], kids[3], !negated, guards);
            return;
        }
        if op1 == "is" && op2 == "not" && node_text(kids[3]).trim() == "None" {
            if let Some((v, _, _)) = resolve_guarded_target(fb, kids[0]) {
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: None,
                    clear_mask: 0,
                    charset_mask: None,
                    clear_typestate: TS_MAYBE_NULL,
                    on_true: !negated,
                });
            }
            return;
        }
    }

    // 3. Binary comparisons: `in`, `is None`, `==`, `!=`
    if kids.len() >= 3 {
        let op = node_text(kids[1]).trim();
        let lhs_t = node_text(kids[0]).trim();
        let rhs_t = node_text(kids[2]).trim();
        if op == "in" {
            extract_in_guard(fb, kids[0], kids[2], negated, guards);
        } else if op == "is" && rhs_t == "None" {
            if let Some((v, _, _)) = resolve_guarded_target(fb, kids[0]) {
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: None,
                    clear_mask: 0,
                    charset_mask: None,
                    clear_typestate: TS_MAYBE_NULL,
                    on_true: negated,
                });
            }
        } else if matches!(op, "==" | "===" | "!=" | "!==") {
            let is_eq = matches!(op, "==" | "===");
            let effective_on_true = if is_eq { !negated } else { negated };
            // Nullability guard (`x != null` / `x != None` / `x == None`)
            if matches!(rhs_t, "None" | "null" | "nil" | "undefined")
                && let Some((v, _, _)) = resolve_guarded_target(fb, kids[0])
            {
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: None,
                    clear_mask: 0,
                    charset_mask: None,
                    clear_typestate: TS_MAYBE_NULL,
                    on_true: !effective_on_true,
                });
                return;
            }
            if matches!(lhs_t, "None" | "null" | "nil" | "undefined")
                && let Some((v, _, _)) = resolve_guarded_target(fb, kids[2])
            {
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: None,
                    clear_mask: 0,
                    charset_mask: None,
                    clear_typestate: TS_MAYBE_NULL,
                    on_true: !effective_on_true,
                });
                return;
            }
            // Constant-literal equality guard (`x == "safe"` or `u.scheme == "https"`)
            if is_const_literal_text(rhs_t)
                && let Some((v, pvar, is_url)) = resolve_guarded_target(fb, kids[0])
            {
                let cs = is_quoted_string_literal_text(rhs_t)
                    .then(|| MapleCharSet128::from_bytes(unquote_string(rhs_t).as_bytes()));
                let clear_mask = if is_url && pvar.is_some() {
                    HAZ_SSRF | HAZ_REDIRECT
                } else {
                    ALL_INJECTION_HAZ
                };
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask,
                    charset_mask: cs,
                    clear_typestate: 0,
                    on_true: effective_on_true,
                });
            } else if is_const_literal_text(lhs_t)
                && let Some((v, pvar, _)) = resolve_guarded_target(fb, kids[2])
            {
                let cs = is_quoted_string_literal_text(lhs_t)
                    .then(|| MapleCharSet128::from_bytes(unquote_string(lhs_t).as_bytes()));
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: pvar,
                    clear_mask: ALL_INJECTION_HAZ,
                    charset_mask: cs,
                    clear_typestate: 0,
                    on_true: effective_on_true,
                });
            }
        }
    }
}

/// Handles both allowlist membership (`x in ("a", "b")`, `u.netloc in ALLOWED`) and
/// negative substring guards (`'../' in bar`, `'\n' in header`).
fn extract_in_guard(
    fb: &mut FnBuilder<'_>,
    lhs: NodeRef<'_, '_>,
    rhs: NodeRef<'_, '_>,
    negated: bool,
    guards: &mut Vec<GuardSpec>,
) {
    let lhs_t = node_text(lhs).trim();
    let rhs_t = node_text(rhs).trim();

    // Case 1: Negative substring guard (`if '../' in bar: return`) -> safe on FALSE!
    if is_quoted_string_literal_text(lhs_t)
        && let Some((v, pvar, _)) = resolve_guarded_target(fb, rhs)
    {
        let needle = unquote_string(lhs_t);
        let cs = charset::charset_for_removed_substring(&needle);
        let mut clear_mask = cs.map(charset::hazards_cleared_by_charset).unwrap_or(0);
        if needle.contains("..") {
            clear_mask |= HAZ_PATH;
        }
        if needle.contains('\r') || needle.contains('\n') {
            clear_mask |= HAZ_HEADER | HAZ_LOGI;
        }
        if cs.is_some() || clear_mask != 0 {
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask,
                charset_mask: cs,
                clear_typestate: 0,
                on_true: negated,
            });
        }
        return;
    }

    // Case 2: Allowlist membership (`if x not in ("a", "b"): return` / `if u.netloc not in ['google.com']: return`)
    if let Some((v, pvar, is_url)) = resolve_guarded_target(fb, lhs) {
        let cs = extract_literal_allowlist_strings(rhs)
            .and_then(|lits| charset::charset_for_literal_allowlist(&lits))
            .or_else(|| {
                is_simple_ident(rhs_t).then(|| {
                    let norm = normalize_var_name(fb.language, rhs_t);
                    fb.var_ids
                        .get(&norm)
                        .and_then(|rv| fb.var_allowlist_charset.get(rv).copied())
                })?
            });
        let clear_mask = if cs.is_some() {
            ALL_INJECTION_HAZ
        } else if is_url {
            HAZ_SSRF | HAZ_REDIRECT | HAZ_PATH | HAZ_CMDI | HAZ_SQLI | HAZ_XSS
        } else {
            HAZ_SSRF | HAZ_PATH | HAZ_REDIRECT | HAZ_CMDI | HAZ_SQLI | HAZ_XSS
        };
        guards.push(GuardSpec {
            var_id: v,
            parent_var: pvar,
            clear_mask,
            charset_mask: cs,
            clear_typestate: 0,
            on_true: !negated,
        });
    }
}

/// Extracts a quoted regex literal from an inline compiled-regex receiver expression such as
/// `regexp.MustCompile("^[a-z]+$")` or `Pattern.compile("^[a-z]+$")`.
fn extract_inline_regex_arg(recv_text: &str) -> Option<String> {
    let open = recv_text.find('(')?;
    let close = recv_text.rfind(')')?;
    if close <= open + 1 {
        return None;
    }
    let inner = recv_text[open + 1..close].trim();
    if is_quoted_string_literal_text(inner) {
        Some(unquote_string(inner))
    } else {
        None
    }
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
    let mut class_fields: Vec<HashMap<String, String>> = Vec::new();
    lower_flat_top_items(file, top, &mut class_stack, &mut class_fields, &items, lang);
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
    class_fields: &mut Vec<HashMap<String, String>>,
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

        // Annotations in Kotlin/Swift:
        // 3-token `["@", identifier("GetMapping"), parenthesized(...)]`
        // 2-token `["@", identifier("GetMapping")]`
        // or single-token `@GetMapping(...)`
        if txt == "@" && i + 1 < items.len() && items[i + 1].kind() == "identifier" {
            let ann_name = node_text(items[i + 1]).trim();
            if i + 2 < items.len() && items[i + 2].kind() == "parenthesized" {
                let ann_args = node_text(items[i + 2]).trim();
                pending_decs.push(format!("@{ann_name}{ann_args}"));
                i += 3;
            } else {
                pending_decs.push(format!("@{ann_name}"));
                i += 2;
            }
            continue;
        }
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
                    // Ruby `class Impl < Base`
                    if inner.len() >= 3 && node_text(inner[1]).trim() == "<" {
                        let parent_raw = node_text(inner[2]).trim();
                        if let Some(parent) = normalize_type_name(parent_raw) {
                            let h = TypeHierarchy {
                                child: cname.clone(),
                                parent,
                            };
                            if !file.hierarchies.contains(&h) {
                                file.hierarchies.push(h);
                            }
                        }
                    }
                    class_stack.push(cname);
                    class_fields.push(HashMap::new());
                    lower_flat_top_items(file, top, class_stack, class_fields, &inner[1..], lang);
                    class_fields.pop();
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
                    let is_ctor = name == "initialize";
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
                    fb.is_constructor = is_ctor;
                    fb.class_field_flows = file.class_fields.clone();
                    fb.seed_class_fields(class_fields);
                    fb.seed_params(&params, has_route);
                    let inner = flat_block_inner(node, lang);
                    lower_flat_fn_body(&mut fb, &inner, lang);
                    if fb.is_constructor && !fb.is_cur_terminated() {
                        let self_var = fb.get_or_alloc_var("self");
                        emit_return_inst(&mut fb, self_var, node_span(node));
                    }
                    let written_fields = std::mem::take(&mut fb.written_class_fields);
                    for (k, flow) in written_fields {
                        merge_field_flow(&mut file.class_fields, k, flow);
                    }
                    let (func, nested, direct) = fb.finish(file.functions.len() as u32);
                    file.direct_findings.extend(direct);
                    file.functions.push(func);
                    file.functions.extend(nested);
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
                // Extract Kotlin/Swift supertypes after `:` (`class Impl(x: T) : Base(x), Service`)
                if let Some(colon_off) = items[i + 2..bidx]
                    .iter()
                    .position(|n| node_text(*n).trim() == ":")
                {
                    let super_slice = &items[i + 2 + colon_off + 1..bidx];
                    for &sn in super_slice {
                        if sn.kind() == "identifier" {
                            let pt = node_text(sn).trim();
                            if let Some(parent) = normalize_type_name(pt)
                                && parent != cname
                            {
                                let h = TypeHierarchy {
                                    child: cname.clone(),
                                    parent,
                                };
                                if !file.hierarchies.contains(&h) {
                                    file.hierarchies.push(h);
                                }
                            }
                        }
                    }
                }
                class_stack.push(cname.clone());
                let mut fields = HashMap::new();
                // Extract Kotlin primary constructor fields `class Ctrl(private val svc: UserService)`
                if i + 2 < bidx && items[i + 2].kind() == "parenthesized" {
                    for (pidx, (pname, ptype)) in extract_flat_colon_params(items[i + 2], lang)
                        .into_iter()
                        .enumerate()
                    {
                        if let Some(clean_ty) = normalize_type_name(&ptype) {
                            fields.insert(pname.clone(), clean_ty);
                        }
                        let sm = if catalog::is_request_handle_param(&pname, &ptype) {
                            maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ
                        } else {
                            0
                        };
                        merge_field_flow(
                            &mut file.class_fields,
                            (cname.clone(), pname),
                            FieldFlow {
                                from_ctor_param: u8::try_from(pidx).ok(),
                                source_mask: sm,
                            },
                        );
                    }
                }
                class_fields.push(fields);
                let inner = flat_block_inner(items[bidx], lang);
                lower_flat_top_items(file, top, class_stack, class_fields, &inner, lang);
                class_fields.pop();
                class_stack.pop();
                pending_decs.clear();
                i = bidx + 1;
                continue;
            }
        }

        // Record Kotlin/Swift class field declarations (`val svc: UserService`, `let svc: UserService`)
        if matches!(lang, FlatLang::Kotlin | FlatLang::Swift)
            && !class_stack.is_empty()
            && matches!(txt, "val" | "var" | "let")
            && i + 3 < items.len()
            && items[i + 1].kind() == "identifier"
            && node_text(items[i + 2]).trim() == ":"
            && let Some(fields_map) = class_fields.last_mut()
        {
            let fname = node_text(items[i + 1]).trim().to_string();
            let ftype = node_text(items[i + 3]).trim();
            if let Some(clean_ty) = normalize_type_name(ftype) {
                fields_map.insert(fname, clean_ty);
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
            if let (Some(name), Some(pidx)) = (fn_name, paren_idx) {
                if let Some(bidx) = find_flat_body(items, pidx + 1) {
                    let params = extract_flat_colon_params(items[pidx], lang);
                    let class_name = class_stack.last().cloned();
                    let qualified_name = match &class_name {
                        Some(c) => format!("{c}.{name}"),
                        None => name.clone(),
                    };
                    let has_route = pending_decs
                        .iter()
                        .any(|d| catalog::is_entrypoint_decorator(d));
                    let is_entry = catalog::is_entrypoint_signature(
                        file.language,
                        &name,
                        &params,
                        &pending_decs,
                    );
                    let is_ctor = matches!(name.as_str(), "init" | "constructor");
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
                    fb.is_constructor = is_ctor;
                    fb.class_field_flows = file.class_fields.clone();
                    fb.seed_class_fields(class_fields);
                    fb.seed_params(&params, has_route);
                    let inner = flat_block_inner(items[bidx], lang);
                    lower_flat_fn_body(&mut fb, &inner, lang);
                    if fb.is_constructor && !fb.is_cur_terminated() {
                        let self_name = if lang == FlatLang::Swift {
                            "self"
                        } else {
                            "this"
                        };
                        let this_var = fb.get_or_alloc_var(self_name);
                        emit_return_inst(&mut fb, this_var, node_span(node));
                    }
                    let written_fields = std::mem::take(&mut fb.written_class_fields);
                    for (k, flow) in written_fields {
                        merge_field_flow(&mut file.class_fields, k, flow);
                    }
                    let (func, nested, direct) = fb.finish(file.functions.len() as u32);
                    file.direct_findings.extend(direct);
                    file.functions.push(func);
                    file.functions.extend(nested);
                    i = bidx + 1;
                    continue;
                } else if lang == FlatLang::Kotlin
                    && let Some(eq_idx) = find_flat_expr_body_eq(items, pidx + 1)
                {
                    // Kotlin single-expression function `fun foo(x: String) = bar(x)`
                    let end = find_flat_stmt_end(items, eq_idx);
                    let params = extract_flat_colon_params(items[pidx], lang);
                    let class_name = class_stack.last().cloned();
                    let qualified_name = match &class_name {
                        Some(c) => format!("{c}.{name}"),
                        None => name.clone(),
                    };
                    let has_route = pending_decs
                        .iter()
                        .any(|d| catalog::is_entrypoint_decorator(d));
                    let is_entry = catalog::is_entrypoint_signature(
                        file.language,
                        &name,
                        &params,
                        &pending_decs,
                    );
                    let end_byte = items
                        .get(end.saturating_sub(1))
                        .map_or(node_span(node).1, |n| node_span(*n).1);
                    let mut fb = FnBuilder::new(
                        "",
                        file.language,
                        file.file_id,
                        name,
                        qualified_name,
                        class_name,
                        (node_span(node).0, end_byte),
                        is_entry,
                        std::mem::take(&mut pending_decs),
                    );
                    fb.class_field_flows = file.class_fields.clone();
                    fb.seed_class_fields(class_fields);
                    fb.seed_params(&params, has_route);
                    let rhs_txt: String = items[eq_idx + 1..end]
                        .iter()
                        .map(|n| node_text(*n))
                        .collect();
                    if let Some(ty) = infer_type_from_rhs_text(&rhs_txt) {
                        fb.record_factory_return_type(&ty);
                    }
                    let rv = lower_flat_expr(
                        &mut fb,
                        &items[eq_idx + 1..end],
                        lang,
                        (node_span(node).0, end_byte),
                        0,
                    );
                    emit_return_inst(&mut fb, rv, (node_span(node).0, end_byte));
                    let (func, nested, direct) = fb.finish(file.functions.len() as u32);
                    file.direct_findings.extend(direct);
                    file.functions.push(func);
                    file.functions.extend(nested);
                    i = end;
                    continue;
                }
            }
        }

        // Top-level statement fallback
        let (consumed, _) = lower_flat_one_stmt(top, items, i, lang, 0);
        i += consumed.max(1);
    }
}

/// Lowers a Kotlin/Swift/Ruby function body and emits an implicit `OP_RETURN` for the final
/// tail expression statement if the function did not already terminate with `return`.
fn lower_flat_fn_body(fb: &mut FnBuilder<'_>, items: &[NodeRef<'_, '_>], lang: FlatLang) {
    let mut i = 0;
    let mut last_expr: Option<(u16, (u32, u32))> = None;
    while i < items.len() && !fb.is_cur_terminated() {
        let span = node_span(items[i]);
        let (consumed, expr_val) = lower_flat_one_stmt(fb, items, i, lang, 0);
        last_expr = expr_val.map(|v| (v, span));
        i += consumed.max(1);
    }
    if !fb.is_cur_terminated()
        && let Some((rv, rspan)) = last_expr
    {
        emit_return_inst(fb, rv, rspan);
    }
}

fn lower_flat_stmts(fb: &mut FnBuilder<'_>, items: &[NodeRef<'_, '_>], lang: FlatLang, depth: u32) {
    if depth > 64 {
        return;
    }
    let mut i = 0;
    while i < items.len() && !fb.is_cur_terminated() {
        let (consumed, _) = lower_flat_one_stmt(fb, items, i, lang, depth);
        i += consumed.max(1);
    }
}

fn lower_flat_one_stmt(
    fb: &mut FnBuilder<'_>,
    items: &[NodeRef<'_, '_>],
    i: usize,
    lang: FlatLang,
    depth: u32,
) -> (usize, Option<u16>) {
    let node = items[i];
    let kind = node.kind();
    let txt = node_text(node).trim();
    let span = node_span(node);

    // Ruby structured `if_expression` and `unless_expression` (negated conditional!)
    if lang == FlatLang::Ruby && matches!(kind, "if_expression" | "unless_expression") {
        let is_unless = kind == "unless_expression";
        let inner = flat_block_inner(node, lang);
        if inner.is_empty() {
            return (1, None);
        }
        // Split inner into condition (first line), primary branch, optional `else` branch
        let cond_end = find_flat_stmt_end(&inner, 0);
        let cond_slice = &inner[..cond_end];
        let prev_cond = fb.in_condition;
        fb.in_condition = true;
        let cond_var = lower_flat_expr(fb, cond_slice, lang, span, depth + 1);
        fb.in_condition = prev_cond;
        let guards = extract_flat_guard_sanitizers(fb, cond_slice, lang);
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

        // `tblk` = cond is TRUE; `fblk` = cond is FALSE.
        // For `if`: primary body runs on `tblk`, `else` on `fblk`.
        // For `unless`: primary body runs on `fblk` (e.g. `halt 400`), `else`/continuation on `tblk`!
        let then_end = else_pos.unwrap_or(inner.len());
        fb.switch_to(tblk);
        for g in &guards {
            if g.on_true {
                emit_guard_spec(fb, g, span);
            }
        }
        if is_unless {
            if let Some(ep) = else_pos {
                lower_flat_stmts(fb, &inner[ep + 1..], lang, depth + 1);
            }
        } else {
            lower_flat_stmts(fb, &inner[cond_end..then_end], lang, depth + 1);
        }
        let ttail = fb.cur_block;
        fb.connect_fallthrough(ttail, mblk);

        fb.switch_to(fblk);
        for g in &guards {
            if !g.on_true {
                emit_guard_spec(fb, g, span);
            }
        }
        if is_unless {
            lower_flat_stmts(fb, &inner[cond_end..then_end], lang, depth + 1);
        } else if let Some(ep) = else_pos {
            lower_flat_stmts(fb, &inner[ep + 1..], lang, depth + 1);
        }
        let ftail = fb.cur_block;
        fb.connect_fallthrough(ftail, mblk);
        fb.switch_to(mblk);
        return (1, None);
    }

    // Ruby terminating statements (`halt 400`, `raise ...`, `exit`, `abort`)
    if lang == FlatLang::Ruby && matches!(txt, "halt" | "raise" | "exit" | "abort") {
        let end = find_flat_stmt_end(items, i);
        if i + 1 < end {
            let _ = lower_flat_expr(fb, &items[i + 1..end], lang, span, depth + 1);
        }
        fb.mark_terminated();
        return (end - i, None);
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
            return (next_i - i, None);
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
            return ((j + 1) - i, None);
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
        emit_return_inst(fb, rv, span);
        return (end - i, None);
    }

    // `val x = expr` / `var x = expr` / `let x = expr` (with optional `: Type` annotation)
    if matches!(txt, "val" | "var" | "let") && i + 1 < items.len() {
        let end = find_flat_stmt_end(items, i);
        let name = node_text(items[i + 1]).trim();
        if i + 3 < end && node_text(items[i + 2]).trim() == ":" {
            fb.record_var_type(name, node_text(items[i + 3]).trim());
        }
        if let Some(eq_rel) = items[i + 2..end]
            .iter()
            .position(|n| node_text(*n).trim() == "=")
        {
            let rhs_start = i + 2 + eq_rel + 1;
            let rhs_slice = &items[rhs_start..end];
            let rhs_var = lower_flat_expr(fb, rhs_slice, lang, span, depth + 1);
            let rhs_raw: String = rhs_slice.iter().map(|n| node_text(*n)).collect();
            check_flat_direct_assign(fb, name, rhs_var, rhs_raw.trim(), span);
            if let Some(inferred_ty) = infer_type_from_rhs_text(rhs_raw.trim()) {
                fb.record_var_type(name, &inferred_ty);
            }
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
        return (end - i, None);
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
        return (end - i, None);
    }

    // Flat field assignment: `obj.field = expr` (e.g. Swift `proc.arguments = [...]`, `proc.executableURL = ...`)
    let stmt_end = find_flat_stmt_end(items, i);
    if kind == "identifier"
        && let Some(eq_rel) = items[i..stmt_end]
            .iter()
            .position(|n| matches!(node_text(*n).trim(), "=" | "+="))
        && eq_rel >= 3
        && items[i..i + eq_rel].iter().enumerate().all(|(idx, n)| {
            if idx % 2 == 0 {
                is_ident_node(*n) || node_text(*n).trim() == "self"
            } else {
                matches!(node_text(*n).trim(), "." | "?.")
            }
        })
    {
        let op = node_text(items[i + eq_rel]).trim();
        let obj_name = node_text(items[i]).trim();
        let field_name = node_text(items[i + eq_rel - 1]).trim();
        let lhs_full: String = items[i..i + eq_rel]
            .iter()
            .map(|n| node_text(*n).trim())
            .collect();
        let rhs_slice = &items[i + eq_rel + 1..stmt_end];
        let rhs_var = lower_flat_expr(fb, rhs_slice, lang, span, depth + 1);
        let rhs_raw: String = rhs_slice.iter().map(|n| node_text(*n)).collect();
        check_flat_direct_assign(fb, &lhs_full, rhs_var, rhs_raw.trim(), span);

        let obj_var = fb.get_or_alloc_var(obj_name);
        fb.emit(
            MapleInst {
                op: OP_STORE_KEY,
                aux: 1,
                dst: obj_var,
                src1: 0,
                src2: rhs_var,
                imm: fnv1a_56(field_name.as_bytes()),
            },
            span,
        );
        // Merge into receiver object so builder/process objects (`proc.arguments = [...]`,
        // `proc.executableURL = ...`) carry taint when `proc.run()` / `proc.launch()` executes!
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: 0,
                dst: obj_var,
                src1: obj_var,
                src2: rhs_var,
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(obj_var, obj_var, rhs_var);
        if op == "+=" || matches!(obj_name, "self" | "this") {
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
        return (stmt_end - i, None);
    }

    // Simple assignment: `x = expr` or `x += expr`
    if kind == "identifier"
        && i + 2 < stmt_end
        && matches!(node_text(items[i + 1]).trim(), "=" | "+=")
    {
        let op = node_text(items[i + 1]).trim();
        let rhs_slice = &items[i + 2..stmt_end];
        let rhs_var = lower_flat_expr(fb, rhs_slice, lang, span, depth + 1);
        let rhs_raw: String = rhs_slice.iter().map(|n| node_text(*n)).collect();
        check_flat_direct_assign(fb, txt, rhs_var, rhs_raw.trim(), span);
        if let Some(inferred_ty) = infer_type_from_rhs_text(rhs_raw.trim()) {
            fb.record_var_type(txt, &inferred_ty);
        }
        let dst = fb.get_or_alloc_var(txt);
        if op == "+=" {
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
        return (stmt_end - i, None);
    }

    // Expression / call statement spanning the current line
    if stmt_end > i {
        let v = lower_flat_expr(fb, &items[i..stmt_end], lang, span, depth + 1);
        return (stmt_end - i, Some(v));
    }
    (1, None)
}

fn check_flat_direct_assign(
    fb: &mut FnBuilder<'_>,
    lhs_name: &str,
    rhs_var: u16,
    rhs_raw: &str,
    span: (u32, u32),
) {
    if let Some(cs) = fb.var_const_str.get(&rhs_var).cloned() {
        if let Some(m) = catalog::check_direct_assignment(lhs_name, &cs) {
            fb.push_direct(m.rule_id, span, m.message, lhs_name);
        }
    } else if is_quoted_string_literal_text(rhs_raw) {
        let unq = unquote_string(rhs_raw);
        if let Some(m) = catalog::check_direct_assignment(lhs_name, &unq) {
            fb.push_direct(m.rule_id, span, m.message, lhs_name);
        }
    } else if is_bool_or_zero_one_literal(rhs_raw)
        && let Some(m) = catalog::check_direct_assignment(lhs_name, rhs_raw)
        && m.rule_id != 21
    {
        fb.push_direct(m.rule_id, span, m.message, lhs_name);
    }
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

    // Strip leading Swift/Kotlin prefix keywords (`try`, `try?`, `try!`, `await`)
    let slice = strip_flat_prefix_keywords(slice);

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

    // Array literal: `[elem1, elem2, ...]` (e.g., Swift `proc.arguments = ["-c", q]`)
    if slice.len() == 1 && slice[0].kind() == "bracketed" {
        let inner = flat_block_inner(slice[0], lang);
        let elem_slices = split_flat_args(&inner);
        let obj_var = fb.emit_unknown_clean(span);
        for (idx, esl) in elem_slices.into_iter().enumerate() {
            let ev = lower_flat_expr(fb, esl, lang, span, depth + 1);
            fb.emit(
                MapleInst {
                    op: OP_STORE_KEY,
                    aux: 1,
                    dst: obj_var,
                    src1: 0,
                    src2: ev,
                    imm: fnv1a_56(idx.to_string().as_bytes()),
                },
                span,
            );
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: obj_var,
                    src1: obj_var,
                    src2: ev,
                    imm: 0,
                },
                span,
            );
        }
        return obj_var;
    }

    // Trailing lambda / route block (`get("/orders/search") { ... }`, `routing { ... }`, `get '/s' do ... end`)
    if slice.len() >= 2
        && slice
            .last()
            .is_some_and(|n| matches!(n.kind(), "block" | "do_block"))
    {
        let blk = *slice.last().unwrap();
        let head = &slice[..slice.len() - 1];
        return lower_flat_trailing_lambda(fb, head, blk, lang, span, depth + 1);
    }

    // Precedence levels (lowest to highest, split at rightmost operator of lowest precedence)
    // Includes Kotlin Elvis `?:` and Swift nil-coalescing `??`!
    const PREC_LEVELS: &[&[&str]] = &[
        &["?:", "??"],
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
                let is_merge_op = matches!(t, "?:" | "??")
                    || (t == "+"
                        && (fb.var_const_str.contains_key(&lhs)
                            || fb.var_const_str.contains_key(&rhs)
                            || fb.var_template_str.contains_key(&lhs)
                            || fb.var_template_str.contains_key(&rhs)));
                if is_merge_op {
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

    // Check joined text for source expressions (e.g. `params["id"]`, `call.parameters["q"]`, `req.query["q"]`)
    let joined: String = slice.iter().map(|n| node_text(*n)).collect();
    if let Some(mask) = catalog::classify_source_expr(fb.language, &joined)
        && !slice.last().is_some_and(|n| n.kind() == "parenthesized")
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

    // Call expression: `[recv, ".", ] method, parenthesized` (supports chained calls like `sql.raw(q).all()`!)
    if slice.len() >= 2 && slice.last().is_some_and(|n| n.kind() == "parenthesized") {
        let arg_node = *slice.last().unwrap();
        let callee_slice = &slice[..slice.len() - 1];
        let callee_raw: String = callee_slice.iter().map(|n| node_text(*n).trim()).collect();

        // Check for compound chained receiver before the last `.` / `?.` / `::` (e.g. `sql.raw(q)` in `sql.raw(q).all()`)
        let recv_expr_var = callee_slice
            .iter()
            .rposition(|n| matches!(node_text(*n).trim(), "." | "?." | "::"))
            .and_then(|dot_idx| {
                let recv_sl = &callee_slice[..dot_idx];
                let has_compound = recv_sl
                    .iter()
                    .any(|n| matches!(n.kind(), "parenthesized" | "bracketed" | "block"));
                if has_compound {
                    Some(lower_flat_expr(fb, recv_sl, lang, span, depth + 1))
                } else {
                    None
                }
            });

        let arg_inner = flat_block_inner(arg_node, lang);
        let arg_slices = split_flat_args(&arg_inner);
        return lower_flat_call(
            fb,
            &callee_raw,
            recv_expr_var,
            &arg_slices,
            lang,
            span,
            depth + 1,
        );
    }

    // Subscript read: `d["b"]`, `a.b["k"]`, `foo(x)[0]`
    if slice.len() >= 2 && slice.last().is_some_and(|n| n.kind() == "bracketed") {
        let obj_slice = &slice[..slice.len() - 1];
        let obj_var = if obj_slice.len() == 1 && is_ident_node(obj_slice[0]) {
            fb.get_or_alloc_var(node_text(obj_slice[0]).trim())
        } else {
            lower_flat_expr(fb, obj_slice, lang, span, depth + 1)
        };
        let key_inner = flat_block_inner(*slice.last().unwrap(), lang);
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

    // Single atom (int literal, string literal with Kotlin `$ident`/`${expr}` or Swift `\(expr)`, identifier)
    if slice.len() == 1 {
        let atom = slice[0];
        let at = node_text(atom).trim();
        if let Some(n) = parse_int_or_bool_literal(atom.kind(), at) {
            return fb.emit_const_int(n, span);
        }
        if is_string_kind(atom.kind()) || at.starts_with('"') || at.starts_with('\'') {
            return lower_flat_string_atom(fb, atom, lang, span, depth + 1);
        }
        return fb.get_or_alloc_var(at);
    }

    // Dotted field access: `obj.field` (or chained `foo(x).bar`)
    if let Some(dot_idx) = slice
        .iter()
        .rposition(|n| matches!(node_text(*n).trim(), "." | "?."))
        && dot_idx > 0
        && dot_idx + 1 < slice.len()
    {
        let obj_var = lower_flat_expr(fb, &slice[..dot_idx], lang, span, depth + 1);
        let field_name = node_text(slice[dot_idx + 1]).trim();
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
        if dot_idx == 1
            && matches!(node_text(slice[0]).trim(), "self" | "this")
            && !fb.is_constructor
            && let Some(ref cls) = fb.class_name
            && let Some(&ff) = fb
                .class_field_flows
                .get(&(cls.clone(), field_name.to_string()))
            && (ff.from_ctor_param.is_some() || ff.source_mask != 0)
        {
            let base = if ff.source_mask != 0 {
                ff.source_mask | ALL_INJECTION_HAZ
            } else {
                maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ
            };
            let seed_mask = base | param_tag_bit(ff.from_ctor_param.unwrap_or(0));
            fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: seed_mask,
                },
                span,
            );
            fb.var_source_mask.insert(dst, seed_mask);
        }
        return dst;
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

fn lower_flat_string_atom(
    fb: &mut FnBuilder<'_>,
    atom: NodeRef<'_, '_>,
    lang: FlatLang,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    // 1. Walk structured CST string parts (`template_identifier` in Kotlin, `interpolation` in Swift)
    let mut tpl = String::new();
    let mut vars: Vec<u16> = Vec::new();
    let mut has_interp = false;
    collect_flat_string_parts(fb, atom, lang, &mut tpl, &mut vars, &mut has_interp, depth);
    if has_interp && !vars.is_empty() {
        let mut acc = fb.emit_const_str(&tpl, span);
        for v in vars {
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
            if let Some(&p) = fb.var_param_origin.get(&v) {
                fb.var_param_origin.insert(tmp, p);
            }
            acc = tmp;
        }
        fb.var_const_str.remove(&acc);
        fb.var_template_str.insert(acc, tpl);
        return acc;
    }

    // 2. Fallback for leaf/unstructured template strings (`${x}`, `$ident`, `\(x)`, `#{x}`)
    let at = node_text(atom).trim();
    let unq = unquote_string(at);
    let (open, close) = match lang {
        FlatLang::Kotlin => ("${", "}"),
        FlatLang::Swift => ("\\(", ")"),
        FlatLang::Ruby => ("#{", "}"),
    };
    if unq.contains(open) {
        let (tpl_s, var_names) = extract_braced_interpolations(&unq, open, close);
        if !var_names.is_empty() {
            let mut acc = fb.emit_const_str(&tpl_s, span);
            for vn in var_names {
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
                if let Some(&p) = fb.var_param_origin.get(&v) {
                    fb.var_param_origin.insert(tmp, p);
                }
                acc = tmp;
            }
            fb.var_const_str.remove(&acc);
            fb.var_template_str.insert(acc, tpl_s);
            return acc;
        }
    }
    if lang == FlatLang::Kotlin && unq.contains('$') {
        let (tpl_s, var_names) = extract_php_interpolations(&unq);
        if !var_names.is_empty() {
            let mut acc = fb.emit_const_str(&tpl_s, span);
            for vn in var_names {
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
                if let Some(&p) = fb.var_param_origin.get(&v) {
                    fb.var_param_origin.insert(tmp, p);
                }
                acc = tmp;
            }
            fb.var_const_str.remove(&acc);
            fb.var_template_str.insert(acc, tpl_s);
            return acc;
        }
    }

    fb.emit_const_str(&unq, span)
}

fn collect_flat_string_parts(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    lang: FlatLang,
    tpl: &mut String,
    vars: &mut Vec<u16>,
    has_interp: &mut bool,
    depth: u32,
) {
    if depth > 64 {
        return;
    }
    match node.kind() {
        "str_text" => {
            tpl.push_str(node_text(node));
            return;
        }
        "template_identifier" => {
            *has_interp = true;
            let raw = node_text(node).trim();
            let ident = raw.trim_start_matches('$');
            if !ident.is_empty() {
                vars.push(fb.get_or_alloc_var(ident));
            }
            tpl.push_str(TAINT_SENTINEL);
            return;
        }
        "interpolation" | "template_expression" | "string_interpolation" => {
            *has_interp = true;
            let inner = flat_block_inner(node, lang);
            let expr_slice: Vec<_> = inner
                .into_iter()
                .filter(|n| {
                    !matches!(
                        node_text(*n).trim(),
                        "\\(" | "${" | "#{" | "(" | ")" | "{" | "}" | ""
                    )
                })
                .collect();
            let v = if !expr_slice.is_empty() {
                lower_flat_expr(fb, &expr_slice, lang, node_span(node), depth + 1)
            } else {
                fb.emit_unknown_clean(node_span(node))
            };
            vars.push(v);
            tpl.push_str(TAINT_SENTINEL);
            return;
        }
        "str_open" | "str_close" => return,
        _ => {}
    }
    for ch in node.children() {
        collect_flat_string_parts(fb, ch, lang, tpl, vars, has_interp, depth + 1);
    }
}

fn lower_flat_trailing_lambda(
    fb: &mut FnBuilder<'_>,
    head: &[NodeRef<'_, '_>],
    blk: NodeRef<'_, '_>,
    lang: FlatLang,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let inner = flat_block_inner(blk, lang);
    // Detect HTTP route verb call (`get("/orders/search")`, `post("/...")`, `app.get("/...")`,
    // `get '/search'`, etc.)
    let verb_leaf = head
        .iter()
        .take_while(|n| !matches!(n.kind(), "parenthesized" | "string" | "string_literal"))
        .filter(|n| is_ident_node(**n))
        .last()
        .map(|n| node_text(*n).trim().to_ascii_lowercase())
        .unwrap_or_default();
    let is_http_route_verb = matches!(
        verb_leaf.as_str(),
        "get" | "post" | "put" | "delete" | "patch" | "route" | "head" | "options"
    );

    if is_http_route_verb {
        // Lower route handler trailing block as an independent entrypoint function so its `return`
        // never terminates sibling routes and route params/handles are seeded!
        let idx = fb.nested_functions.len();
        let route_name = format!("__route_{verb_leaf}_{idx}");
        let qualified = format!("{}.{route_name}", fb.qualified_name);
        let mut child_fb = FnBuilder::new(
            "",
            fb.language,
            fb.file_id,
            route_name,
            qualified,
            fb.class_name.clone(),
            node_span(blk),
            true,
            vec![format!("@{verb_leaf}")],
        );
        child_fb.var_types = fb.var_types.clone();

        // Parse optional closure header (`req in ...` for Swift, `param -> ...` for Kotlin)
        let mut body_start = 0usize;
        let mut closure_params: Vec<(String, String)> = Vec::new();
        if let Some(in_pos) = inner
            .iter()
            .take(8)
            .position(|n| matches!(node_text(*n).trim(), "in" | "->"))
        {
            for &p in &inner[..in_pos] {
                if is_ident_node(p) {
                    let pn = node_text(p).trim().to_string();
                    closure_params.push((pn, String::new()));
                }
            }
            body_start = in_pos + 1;
        }
        if !closure_params.is_empty() {
            child_fb.seed_params(&closure_params, true);
        }
        lower_flat_fn_body(&mut child_fb, &inner[body_start..], lang);
        let (func, nested, direct) = child_fb.finish(0);
        fb.direct_findings.extend(direct);
        fb.nested_functions.push(func);
        fb.nested_functions.extend(nested);
        return fb.emit_unknown_clean(span);
    }

    // Ruby `Nokogiri::XML(data) { |c| c.nonet.nodtdload }` safe configuration block:
    // suppresses XXE when the config block disables network / DTD loading without enabling `noent`.
    let head_text: String = head.iter().map(|n| node_text(*n)).collect();
    let blk_text = node_text(blk).to_ascii_lowercase();
    if lang == FlatLang::Ruby
        && head_text.to_ascii_lowercase().contains("nokogiri::xml")
        && (blk_text.contains("nonet") || blk_text.contains("nodtdload"))
        && !blk_text.contains("noent")
    {
        return fb.emit_unknown_clean(span);
    }

    // Ruby / Kotlin / Swift iterator blocks (`items.each { |tok| ... }`, `items.map { |x| ... }`):
    // bind block parameters (`|tok|`) from the receiver iterable before lowering the block body!
    let mut body_start = 0usize;
    let mut block_params: Vec<String> = Vec::new();
    if lang == FlatLang::Ruby
        && inner.first().is_some_and(|n| node_text(*n).trim() == "|")
        && let Some(close_bar) = inner
            .iter()
            .skip(1)
            .take(8)
            .position(|n| node_text(*n).trim() == "|")
    {
        for &p in &inner[1..=close_bar] {
            if is_ident_node(p) {
                block_params.push(node_text(p).trim().to_string());
            }
        }
        body_start = close_bar + 2;
    }

    let is_iter_block = matches!(
        verb_leaf.as_str(),
        "each"
            | "each_with_index"
            | "map"
            | "flat_map"
            | "select"
            | "filter"
            | "collect"
            | "foreach"
    );
    if is_iter_block
        && !block_params.is_empty()
        && let Some(dot_idx) = head
            .iter()
            .rposition(|n| matches!(node_text(*n).trim(), "." | "?."))
        && dot_idx > 0
    {
        let iter_var = lower_flat_expr(fb, &head[..dot_idx], lang, span, depth + 1);
        for bp in &block_params {
            let dst = fb.get_or_alloc_var(bp);
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: iter_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, iter_var);
        }
    } else if head.len() >= 2 && head.last().is_some_and(|n| n.kind() == "parenthesized") {
        let _ = lower_flat_expr(fb, head, lang, span, depth + 1);
    }

    let saved_term = fb.is_cur_terminated();
    lower_flat_stmts(fb, &inner[body_start..], lang, depth + 1);
    if !saved_term && let Some(t) = fb.terminated.get_mut(fb.cur_block as usize) {
        *t = false;
    }
    fb.emit_unknown_clean(span)
}

/// Extracts guard sanitizers / charset allowlists from flat-grammar conditions (Ruby `unless`/`if`,
/// e.g. `%w[ls cat].include?(x)`, `ALLOWED.include?(x)`, `x =~ /\A[a-z0-9_-]+\z/`).
fn extract_flat_guard_sanitizers(
    fb: &mut FnBuilder<'_>,
    cond: &[NodeRef<'_, '_>],
    lang: FlatLang,
) -> Vec<GuardSpec> {
    let mut guards = Vec::new();
    let mut slice = cond;
    let mut negated = false;
    while !slice.is_empty() && matches!(node_text(slice[0]).trim(), "!" | "not") {
        negated = !negated;
        slice = &slice[1..];
    }
    if slice.is_empty() {
        return guards;
    }
    let full: String = slice.iter().map(|n| node_text(*n)).collect();
    let full_trim = full.trim();

    // 1. Ruby `%w[ls cat].include?(x)` / `["a", "b"].include?(x)` / `ALLOWED.include?(x)`
    if let Some(inc_pos) = slice
        .iter()
        .position(|n| matches!(node_text(*n).trim(), "include?" | "contains"))
        && let Some(arg_paren) = slice.get(inc_pos + 1)
        && arg_paren.kind() == "parenthesized"
    {
        let arg_inner = flat_block_inner(*arg_paren, lang);
        if let Some(target_node) = arg_inner.iter().find(|n| is_ident_node(**n)) {
            let tname = node_text(*target_node).trim();
            let v = fb.get_or_alloc_var(tname);
            let pvar = fb.root_parent_var(v);
            let recv_text: String = slice[..inc_pos].iter().map(|n| node_text(*n)).collect();
            let recv_trim = recv_text.trim().trim_end_matches('.');
            let cs = parse_ruby_percent_words(recv_trim)
                .and_then(|lits| charset::charset_for_literal_allowlist(&lits))
                .or_else(|| {
                    is_simple_ident(recv_trim).then(|| {
                        let norm = normalize_var_name(fb.language, recv_trim);
                        fb.var_ids
                            .get(&norm)
                            .and_then(|rv| fb.var_allowlist_charset.get(rv).copied())
                    })?
                });
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask: if cs.is_some() {
                    ALL_INJECTION_HAZ
                } else {
                    HAZ_SSRF | HAZ_PATH | HAZ_REDIRECT | HAZ_CMDI | HAZ_SQLI | HAZ_XSS
                },
                charset_mask: cs,
                clear_typestate: 0,
                on_true: !negated,
            });
            return guards;
        }
    }

    // 2. Ruby regex guard `x =~ /\A[a-z0-9_-]+\z/` or `x !~ /.../`
    if let Some(op_idx) = slice
        .iter()
        .position(|n| matches!(node_text(*n).trim(), "=~" | "!~"))
        && op_idx > 0
        && op_idx + 1 < slice.len()
    {
        let is_not_match = node_text(slice[op_idx]).trim() == "!~";
        let lhs_t = node_text(slice[op_idx - 1]).trim();
        let rhs_t: String = slice[op_idx + 1..].iter().map(|n| node_text(*n)).collect();
        if is_simple_ident(lhs_t)
            && let Some(cs) = charset::compile_anchored_regex_charset(rhs_t.trim(), true, true)
        {
            let v = fb.get_or_alloc_var(lhs_t);
            let pvar = fb.root_parent_var(v);
            let mut clear_mask = charset::hazards_cleared_by_charset(cs);
            if fb.url_derived_vars.contains(&v) {
                clear_mask |= HAZ_SSRF | HAZ_REDIRECT;
            }
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask,
                charset_mask: Some(cs),
                clear_typestate: 0,
                on_true: if is_not_match { negated } else { !negated },
            });
            return guards;
        }
    }

    // 3. Flat-grammar boolean guard predicate call (`is_safe_redirect_url(target)`,
    //    `verify_allowed_host(host)`, `is_whitelisted_host(host)`) via catalog or MNET0002
    if slice.len() >= 2
        && let Some(arg_paren) = slice.last()
        && arg_paren.kind() == "parenthesized"
    {
        let callee_raw: String = slice[..slice.len() - 1]
            .iter()
            .map(|n| node_text(*n))
            .collect();
        let callee_raw = callee_raw.trim();
        let (recv_opt, method) = split_callee(callee_raw);
        if !method.is_empty() {
            let arg_inner = flat_block_inner(*arg_paren, lang);
            let mut targets: Vec<(u16, Option<u16>, bool)> = Vec::new();
            let mut has_url_arg = false;
            let mut arg_count = 0usize;
            for seg in split_flat_args(&arg_inner) {
                arg_count += 1;
                if seg.len() == 1 && is_ident_node(seg[0]) {
                    let tname = node_text(seg[0]).trim();
                    let v = fb.get_or_alloc_var(tname);
                    let is_url = fb.url_derived_vars.contains(&v);
                    has_url_arg |= is_url;
                    if !targets.iter().any(|(vid, _, _)| *vid == v) {
                        targets.push((v, fb.root_parent_var(v), is_url));
                    }
                }
            }
            if !targets.is_empty() {
                let callee_lower = callee_raw.to_ascii_lowercase();
                let recv_type_opt = fb.lookup_var_type(recv_opt.as_deref());
                let matched_clear =
                    catalog::classify_guard_predicate(callee_raw, &method).or_else(|| {
                        let feat_input = mnet::CallFeatureInput {
                            callee_name: &method,
                            receiver_raw: recv_opt.as_deref().unwrap_or(""),
                            receiver_type: recv_type_opt.as_deref().unwrap_or(""),
                            arg_count,
                            lang: fb.language,
                            has_url_arg,
                            is_in_condition: true,
                            ..Default::default()
                        };
                        matches!(
                            mnet::infer_unseen_api(&feat_input),
                            Some(mnet::InferredApiRole::GuardPredicate)
                        )
                        .then(|| mnet_guard_mask_and_charset(&callee_lower, has_url_arg).0)
                    });
                if let Some(clear_mask) = matched_clear {
                    let guard_cs = mnet_guard_mask_and_charset(&callee_lower, has_url_arg).1;
                    for (v, pvar, is_url) in targets {
                        let mut mask = clear_mask;
                        if is_url {
                            mask |= HAZ_SSRF | HAZ_REDIRECT;
                        }
                        guards.push(GuardSpec {
                            var_id: v,
                            parent_var: pvar,
                            clear_mask: mask,
                            charset_mask: Some(guard_cs),
                            clear_typestate: 0,
                            on_true: !negated,
                        });
                    }
                }
            }
        }
    }

    let _ = full_trim;
    guards
}

fn parse_ruby_percent_words(s: &str) -> Option<Vec<String>> {
    let trimmed = s.trim();
    for (open, close) in [
        ("%w[", "]"),
        ("%W[", "]"),
        ("%w(", ")"),
        ("%W(", ")"),
        ("%w{", "}"),
        ("%W{", "}"),
    ] {
        if let Some(inner) = trimmed
            .strip_prefix(open)
            .and_then(|rest| rest.strip_suffix(close))
        {
            let words: Vec<String> = inner.split_whitespace().map(ToString::to_string).collect();
            return (!words.is_empty()).then_some(words);
        }
    }
    None
}

fn strip_flat_prefix_keywords<'a, 't, 'g>(
    mut slice: &'a [NodeRef<'t, 'g>],
) -> &'a [NodeRef<'t, 'g>] {
    while !slice.is_empty() {
        let t = node_text(slice[0]).trim();
        if matches!(t, "try" | "try?" | "try!" | "await") {
            slice = &slice[1..];
            // Handle tokenized `try` + `?` / `try` + `!`
            if !slice.is_empty() && matches!(node_text(slice[0]).trim(), "?" | "!") {
                slice = &slice[1..];
            }
            continue;
        }
        break;
    }
    slice
}

fn lower_flat_call(
    fb: &mut FnBuilder<'_>,
    callee_raw: &str,
    recv_expr_var: Option<u16>,
    arg_slices: &[&[NodeRef<'_, '_>]],
    lang: FlatLang,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let (recv_opt, method) = split_callee(callee_raw);
    let recv_str = recv_opt.as_deref();
    let recv_type_opt = fb
        .lookup_var_type(recv_str)
        .or_else(|| recv_str.and_then(infer_type_from_rhs_text));
    let callee_lower = callee_raw.to_ascii_lowercase();
    let method_lower = method.to_ascii_lowercase();

    let mut arg_vars = Vec::new();
    let mut arg_texts = Vec::new();
    let mut arg_const_strs = Vec::new();
    for sl in arg_slices {
        // Keep full labeled text (`contentsOf: url`, `contentsOfFile: p`, `body: x`, `sql: q`)
        // in `arg_texts` for catalog matching, while stripping `label:` for expression lowering!
        let full_text: String = sl.iter().map(|n| node_text(*n)).collect();
        let expr_sl = if sl.len() >= 3 && node_text(sl[1]).trim() == ":" {
            &sl[2..]
        } else {
            *sl
        };
        let v = lower_flat_expr(fb, expr_sl, lang, span, depth + 1);
        arg_texts.push(full_text.trim().to_string());
        arg_const_strs.push(fb.var_const_str.get(&v).cloned());
        arg_vars.push(v);
    }

    if let Some(m) = catalog::check_direct_call(callee_raw, &method, &arg_texts, &arg_const_strs) {
        fb.push_direct(m.rule_id, span, m.message, callee_raw);
    }
    if let Some(mask) = catalog::classify_source_call_with_type(
        fb.language,
        callee_raw,
        recv_str,
        recv_type_opt.as_deref(),
        &method,
    ) {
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
            .or(recv_expr_var)
            .or_else(|| recv_str.map(|r| fb.get_or_alloc_var(r)))
            .unwrap_or_else(|| fb.emit_unknown_clean(span));
        let san_var = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst: san_var,
                src1: inp,
                src2: 0,
                imm: clear,
            },
            span,
        );
        if let Some(cs) = charset::charset_for_builtin_sanitizer(&callee_lower) {
            let mask_idx = fb.intern_charset_mask(cs);
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_INTERSECT,
                    aux: 0,
                    dst,
                    src1: san_var,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
            return dst;
        }
        return san_var;
    }
    if let Some(spec) = catalog::classify_sink_with_type(
        fb.language,
        callee_raw,
        recv_str,
        recv_type_opt.as_deref(),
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
        } else if !arg_vars.is_empty() {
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
        } else if let Some(rv) = recv_expr_var
            .or_else(|| recv_str.and_then(|r| is_simple_ident(r).then(|| fb.get_or_alloc_var(r))))
        {
            // 0-arg receiver sink (`proc.run()`, `proc.launch()`)
            emit_sink_inst(
                fb,
                spec.rule_id,
                spec.hazard_mask,
                spec.secondary_lang,
                rv,
                span,
            );
        }

        if catalog::is_value_returning_sink(&callee_lower, &method_lower) {
            let mut acc_opt = recv_expr_var;
            for &av in &arg_vars {
                acc_opt = Some(match acc_opt {
                    None => av,
                    Some(prev) => {
                        let tmp = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_MERGE,
                                aux: 0,
                                dst: tmp,
                                src1: prev,
                                src2: av,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_merge_metadata(tmp, prev, av);
                        tmp
                    }
                });
            }
            if let Some(acc) = acc_opt {
                return acc;
            }
        }
        return fb.emit_unknown_clean(span);
    }

    // Pure taint-preserving transformers in Kotlin/Swift/Ruby
    if catalog::is_taint_preserving_transformer(&callee_lower, &method_lower) {
        return lower_taint_preserving_transformer(
            fb,
            &method_lower,
            recv_str,
            recv_expr_var,
            &arg_vars,
            &arg_const_strs,
            span,
        );
    }

    let recv_var = recv_expr_var
        .or_else(|| recv_str.and_then(|r| is_simple_ident(r).then(|| fb.get_or_alloc_var(r))));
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
    let mut emitted_spec_sinks: Vec<(u16, u32)> = Vec::new();
    for &av in &arg_vars {
        if !fb.var_const_str.contains_key(&av)
            && let Some(tpl) = fb.var_template_str.get(&av).cloned()
            && let Some((rule_id, haz, sec_lang)) = classify_embedded_template_sink(&tpl)
        {
            let (sblk, slocal) = emit_sink_inst(fb, rule_id, haz, Some(sec_lang), av, span);
            fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
            emitted_spec_sinks.push((av, rule_id));
        }
    }
    let is_ctor_call = (recv_opt.is_none()
        && lang != FlatLang::Ruby
        && method
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_uppercase()))
        || (method == "new"
            && recv_str.is_some_and(|r| r.chars().next().is_some_and(|c| c.is_ascii_uppercase())));
    if is_ctor_call && !arg_vars.is_empty() {
        for &av in &arg_vars {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: ret_var,
                    src1: ret_var,
                    src2: av,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(ret_var, ret_var, av);
        }
    }
    if !is_ctor_call {
        apply_mnet_speculative_inference(
            fb,
            cs_idx,
            &method,
            recv_str,
            recv_type_opt.as_deref(),
            recv_var,
            &arg_vars,
            &arg_texts,
            &arg_const_strs,
            ret_var,
            &emitted_spec_sinks,
            span,
        );
    }
    let receiver_source_call = recv_var.and_then(|rv| fb.var_from_call.get(&rv).copied());
    fb.call_sites.push(PendingCallSite {
        inst_idx: 0,
        callee_raw: callee_raw.to_string(),
        receiver_name: recv_opt,
        receiver_type: recv_type_opt,
        method_name: method,
        receiver_var: recv_var,
        arg_vars,
        ret_var,
        arg_param_map,
        arg_sanitize_mask,
        ret_reaches_caller_ret: false,
        start_byte: span.0,
        end_byte: span.1,
        receiver_source_call,
        speculative_sink_insts: Vec::new(),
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

fn find_flat_expr_body_eq(items: &[NodeRef<'_, '_>], start: usize) -> Option<usize> {
    let limit = (start + 16).min(items.len());
    for (off, item) in items[start..limit].iter().enumerate() {
        let t = node_text(*item).trim();
        if t == "=" {
            return Some(start + off);
        }
        if matches!(
            item.kind(),
            "block" | ";" | "class" | "fun" | "func" | "import"
        ) {
            return None;
        }
    }
    None
}

fn extract_flat_colon_params(paren: NodeRef<'_, '_>, lang: FlatLang) -> Vec<(String, String)> {
    let inner = flat_block_inner(paren, lang);
    let mut out = Vec::new();
    let mut pending_ann = String::new();
    let mut idx = 0usize;
    while idx < inner.len() {
        let item = inner[idx];
        let t = node_text(item).trim();
        if t == "," {
            pending_ann.clear();
            idx += 1;
            continue;
        }
        // Collect Kotlin parameter annotations (`@RequestParam`, `@PathVariable`, `@RequestBody`, `@RequestHeader`)
        if t == "@" && idx + 1 < inner.len() && inner[idx + 1].kind() == "identifier" {
            let ann = node_text(inner[idx + 1]).trim();
            if !pending_ann.is_empty() {
                pending_ann.push(' ');
            }
            pending_ann.push('@');
            pending_ann.push_str(ann);
            if idx + 2 < inner.len() && inner[idx + 2].kind() == "parenthesized" {
                pending_ann.push_str(node_text(inner[idx + 2]).trim());
                idx += 3;
            } else {
                idx += 2;
            }
            continue;
        }
        if t.starts_with('@') {
            if !pending_ann.is_empty() {
                pending_ann.push(' ');
            }
            pending_ann.push_str(t);
            idx += 1;
            continue;
        }
        if item.kind() == "identifier"
            && idx + 1 < inner.len()
            && node_text(inner[idx + 1]).trim() == ":"
        {
            let pname = t.to_string();
            let raw_ty = inner
                .get(idx + 2)
                .map(|n| node_text(*n).trim().to_string())
                .unwrap_or_default();
            let ptype = if pending_ann.is_empty() {
                raw_ty
            } else {
                format!("{pending_ann} {raw_ty}")
            };
            pending_ann.clear();
            if !pname.is_empty() && !out.iter().any(|(n, _)| n == &pname) {
                out.push((pname, ptype));
            }
            idx += 3;
            continue;
        }
        idx += 1;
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

struct CallParts<'t, 'g> {
    callee_raw: String,
    args: Vec<NodeRef<'t, 'g>>,
    /// Compound receiver expression (call, `new`, subscript, parenthesized, or chained member
    /// access) that must be lowered BEFORE evaluating the outer call!
    receiver_node: Option<NodeRef<'t, 'g>>,
    /// Direct callable expression being invoked without a member separator (`make_reader(x)()`,
    /// `(lambda: raw)()`).
    callee_expr_node: Option<NodeRef<'t, 'g>>,
    /// Comma-separated token slices for Rust `macro_token_group` invocations (e.g. `format!(...)`).
    macro_arg_slices: Vec<Vec<NodeRef<'t, 'g>>>,
}

fn decompose_call<'t, 'g>(node: NodeRef<'t, 'g>) -> Option<CallParts<'t, 'g>> {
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
        let receiver_node = extract_compound_receiver(&kids[..1]);
        let callee_expr_node = if receiver_node.is_none() {
            extract_direct_callee_expr(&kids[..1])
        } else {
            None
        };
        return (!callee_raw.is_empty()).then_some(CallParts {
            callee_raw,
            args,
            receiver_node,
            callee_expr_node,
            macro_arg_slices: Vec::new(),
        });
    }

    // Rust `primary_expression` / `statement_primary_expression` macro invocation:
    // `[path, "!", macro_token_group]` (e.g. `format!("SELECT ... {}", x)`)
    if matches!(
        kind,
        "primary_expression" | "statement_primary_expression" | "macro_invocation"
    ) && kids.len() >= 3
        && node_text(kids[1]).trim() == "!"
    {
        let path_txt = node_text(kids[0]).trim();
        if !path_txt.is_empty() {
            let callee_raw = format!("{path_txt}!");
            let group = *kids.last().unwrap();
            let macro_arg_slices = collect_rust_macro_arg_slices(group);
            let args = if macro_arg_slices.is_empty() {
                collect_arg_nodes(group)
            } else {
                Vec::new()
            };
            return Some(CallParts {
                callee_raw,
                args,
                receiver_node: None,
                callee_expr_node: None,
                macro_arg_slices,
            });
        }
    }

    // Rust `macro_invocation` (fallback form)
    if kind == "macro_invocation" {
        let raw = node_text(node).trim();
        let open = raw.find('(')?;
        let callee_raw = raw[..open].trim().to_string();
        let args_node = kids.last().copied()?;
        let args = collect_arg_nodes(args_node);
        return Some(CallParts {
            callee_raw,
            args,
            receiver_node: None,
            callee_expr_node: None,
            macro_arg_slices: Vec::new(),
        });
    }

    // Java/C#/TS/PHP `new Foo(a, b)` (including TS `primary_expression` starting with `"new"`)
    if matches!(
        kind,
        "object_creation_expression" | "new_expression" | "class_instance_creation_expression"
    ) || (matches!(kind, "primary_expression" | "statement_primary_expression")
        && node_text(kids[0]).trim() == "new")
    {
        let raw = node_text(node).trim();
        let open = raw.find('(')?;
        let callee_raw = raw[..open]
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
        return (!callee_raw.is_empty()).then_some(CallParts {
            callee_raw,
            args,
            receiver_node: None,
            callee_expr_node: None,
            macro_arg_slices: Vec::new(),
        });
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
            let callee_slice = &kids[..kids.len() - 1];
            let callee_raw: String = callee_slice.iter().map(|k| node_text(*k)).collect();
            let callee_raw = callee_raw.trim().to_string();
            if !callee_raw.is_empty() {
                let receiver_node = extract_compound_receiver(callee_slice);
                let callee_expr_node = if receiver_node.is_none() {
                    extract_direct_callee_expr(callee_slice)
                } else {
                    None
                };
                return Some(CallParts {
                    callee_raw,
                    args: collect_arg_nodes(last),
                    receiver_node,
                    callee_expr_node,
                    macro_arg_slices: Vec::new(),
                });
            }
        }
        if kids.len() >= 3
            && node_text(last).trim() == ")"
            && let Some(open_idx) = kids.iter().rposition(|k| node_text(*k).trim() == "(")
            && open_idx > 0
        {
            let callee_slice = &kids[..open_idx];
            let callee_raw: String = callee_slice.iter().map(|k| node_text(*k)).collect();
            let callee_raw = callee_raw.trim().to_string();
            if !callee_raw.is_empty() {
                let mut args = Vec::new();
                for &mid in &kids[open_idx + 1..kids.len() - 1] {
                    args.extend(collect_arg_nodes(mid));
                }
                let receiver_node = extract_compound_receiver(callee_slice);
                let callee_expr_node = if receiver_node.is_none() {
                    extract_direct_callee_expr(callee_slice)
                } else {
                    None
                };
                return Some(CallParts {
                    callee_raw,
                    args,
                    receiver_node,
                    callee_expr_node,
                    macro_arg_slices: Vec::new(),
                });
            }
        }
    }

    None
}

fn extract_direct_callee_expr<'t, 'g>(callee_slice: &[NodeRef<'t, 'g>]) -> Option<NodeRef<'t, 'g>> {
    if callee_slice.len() != 1 {
        return None;
    }
    let u = unwrap_transparent_expr(callee_slice[0]);
    if decompose_call(u).is_some()
        || matches!(u.kind(), "arrow_function" | "lambda_expression" | "lambda")
    {
        return Some(callee_slice[0]);
    }
    None
}

/// Extracts the compound receiver expression node from a call's callee slice (e.g., `new Random()`
/// in `new Random().nextFloat()`, `cur.execute(sql)` in `cur.execute(sql).fetchall()`,
/// `Command::new("sh").arg("-c")` in `...arg(cmd)`).
fn extract_compound_receiver<'t, 'g>(callee_slice: &[NodeRef<'t, 'g>]) -> Option<NodeRef<'t, 'g>> {
    // Case 1: Flat multi-child callee `[recv_node, ".", method_ident]` (e.g. Java `s_nq_postfix`,
    //         `non_qual_postfix`, Python `postfix`).
    if callee_slice.len() >= 3
        && let Some(sep_idx) = callee_slice
            .iter()
            .rposition(|k| matches!(node_text(*k).trim(), "." | "?." | "->" | "::"))
        && sep_idx == 1
    {
        let recv = callee_slice[0];
        if is_compound_receiver_node(recv) {
            return Some(recv);
        }
        return None;
    }

    // Case 2: Single wrapped callee node (e.g. TS `member_expression` / Rust `postfix_expression`
    //         `[recv_postfix, ".", ident]`, Go `selector_expression`).
    if callee_slice.len() == 1 {
        let mut cur = callee_slice[0];
        for _ in 0..16 {
            let kids: Vec<_> = cur
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if kids.len() == 1 {
                cur = kids[0];
                continue;
            }
            if kids.len() >= 3
                && let Some(sep_idx) = kids
                    .iter()
                    .rposition(|k| matches!(node_text(*k).trim(), "." | "?." | "->" | "::"))
                && sep_idx == 1
            {
                let recv = kids[0];
                if is_compound_receiver_node(recv) {
                    return Some(recv);
                }
            }
            break;
        }
    }

    None
}

fn is_compound_receiver_node(node: NodeRef<'_, '_>) -> bool {
    let unwrapped = unwrap_transparent_expr(node);
    let kind = unwrapped.kind();
    if matches!(
        kind,
        "call_expression"
            | "statement_call_expression"
            | "object_creation_expression"
            | "new_expression"
            | "class_instance_creation_expression"
            | "arrow_function"
            | "lambda_expression"
            | "string"
            | "string_literal"
            | "formatted_string"
            | "template_string"
    ) {
        return true;
    }
    if decompose_call(unwrapped).is_some() || decompose_subscript(unwrapped).is_some() {
        return true;
    }
    let txt = node_text(unwrapped).trim();
    txt.contains('(') || txt.contains('[')
}

fn collect_rust_macro_arg_slices<'t, 'g>(group: NodeRef<'t, 'g>) -> Vec<Vec<NodeRef<'t, 'g>>> {
    let mut tokens: Vec<NodeRef<'t, 'g>> = Vec::new();
    let mut stack = vec![group];
    while let Some(cur) = stack.pop() {
        let k = cur.kind();
        if k == "macro_token_tree" {
            tokens.push(cur);
            continue;
        }
        let t = node_text(cur).trim();
        if matches!(t, "(" | ")" | "[" | "]" | "{" | "}" | "") && cur.children().next().is_none() {
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    let mut out = Vec::new();
    let mut cur_slice = Vec::new();
    for tok in tokens {
        if node_text(tok).trim() == "," {
            if !cur_slice.is_empty() {
                out.push(std::mem::take(&mut cur_slice));
            }
        } else {
            cur_slice.push(tok);
        }
    }
    if !cur_slice.is_empty() {
        out.push(cur_slice);
    }
    out
}

fn lower_macro_arg_slice(
    fb: &mut FnBuilder<'_>,
    slice: &[NodeRef<'_, '_>],
    span: (u32, u32),
    depth: u32,
) -> u16 {
    if slice.is_empty() {
        return fb.emit_unknown_clean(span);
    }
    if slice.len() == 1 {
        return lower_expr(fb, slice[0], depth + 1);
    }
    let joined: String = slice.iter().map(|n| node_text(*n).trim()).collect();
    if let Some((obj_t, field_n)) = decompose_field_lhs(&joined) {
        let obj_v = fb.get_or_alloc_var(&obj_t);
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_LOAD_KEY,
                aux: 1,
                dst,
                src1: obj_v,
                src2: 0,
                imm: fnv1a_56(field_n.as_bytes()),
            },
            span,
        );
        return dst;
    }
    let mut acc: Option<u16> = None;
    for &tok in slice {
        let tt = node_text(tok).trim();
        if matches!(tt, "&" | "mut" | "." | "::" | "(" | ")" | "*" | "ref") {
            continue;
        }
        let v = lower_expr(fb, tok, depth + 1);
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
                fb.emit_merge_metadata(tmp, prev, v);
                tmp
            }
        });
    }
    acc.unwrap_or_else(|| fb.emit_unknown_clean(span))
}

fn collect_arg_nodes<'t, 'g>(container: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    let mut out = Vec::new();
    let mut stack = vec![container];
    while let Some(cur) = stack.pop() {
        let k = cur.kind();
        let t = node_text(cur).trim();
        if matches!(t, "(" | ")" | "[" | "]" | "{" | "}" | "," | "") {
            continue;
        }
        if matches!(
            k,
            "argument"
                | "call_argument"
                | "expression"
                | "assignment_expression"
                | "var_init"
                | "list_item"
        ) {
            out.push(cur);
            continue;
        }
        if matches!(
            k,
            "arguments"
                | "arguments_inner"
                | "argument_list"
                | "argument_items"
                | "argument_expression_list"
                | "call_arguments"
                | "expression_list"
                | "token_tree"
                | "list"
                | "array_initializer"
                | "array_init_vals"
                | "array_literal"
                | "tuple_items"
                | "tuple_suffix"
                | "items"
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
            | "formatted_string"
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
            | "character_literal"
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
        "switch_statement"
            | "switch_expression"
            | "match_statement"
            | "match_expression"
            | "case_expression"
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
    if kind == "statement_node"
        && node
            .children()
            .next()
            .is_some_and(|c| c.kind() == "foreach_head")
    {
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
            && !is_terminating_jump_node(cur)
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
    let orig = raw.trim();
    let after_prefix = orig.trim_start_matches(['b', 'B', 'r', 'R', 'f', 'F', 'u', 'U']);
    if let Some(inner) = after_prefix
        .strip_prefix("\"\"\"")
        .and_then(|t| t.strip_suffix("\"\"\""))
    {
        return inner.to_string();
    }
    if let Some(inner) = after_prefix
        .strip_prefix("'''")
        .and_then(|t| t.strip_suffix("'''"))
    {
        return inner.to_string();
    }
    for q in ['"', '\'', '`'] {
        if let Some(inner) = after_prefix.strip_prefix(q).and_then(|t| t.strip_suffix(q)) {
            return inner.to_string();
        }
    }
    orig.to_string()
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

// -----------------------------------------------------------------------------
// General PL Type Tracking, Literal Guards & Secondary Sink Template Classifiers
// -----------------------------------------------------------------------------

fn unwrap_transparent_expr<'t, 'g>(mut node: NodeRef<'t, 'g>) -> NodeRef<'t, 'g> {
    for _ in 0..48 {
        let kind = node.kind();
        if is_literal_kind(kind)
            || is_ident_kind(kind)
            || matches!(kind, "arrow_function" | "lambda_expression")
        {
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
    node
}

fn normalize_type_name(raw: &str) -> Option<String> {
    let trimmed = raw
        .trim()
        .trim_start_matches('&')
        .trim_start_matches("mut ")
        .trim_start_matches('*')
        .trim_end_matches('?')
        .trim_end_matches('!')
        .trim_end_matches("[]")
        .trim();
    if trimmed.is_empty() {
        return None;
    }
    // Strip generics (`List<String>` -> `List`, `JdbcTemplate<...>` -> `JdbcTemplate`)
    let no_gen = trimmed.split('<').next().unwrap_or(trimmed).trim();
    let leaf = no_gen
        .rsplit(['.', ':', ' '])
        .find(|s| !s.is_empty())
        .unwrap_or(no_gen)
        .trim();
    if leaf.is_empty()
        || matches!(
            leaf,
            "var"
                | "val"
                | "let"
                | "const"
                | "final"
                | "private"
                | "public"
                | "protected"
                | "static"
                | "auto"
                | "any"
                | "void"
                | "int"
                | "long"
                | "float"
                | "double"
                | "bool"
                | "boolean"
                | "string"
                | "String"
                | "str"
                | "i32"
                | "u32"
                | "usize"
        )
    {
        return None;
    }
    is_simple_ident(leaf).then(|| leaf.to_string())
}

fn extract_param_type_name(param_name: &str, raw_param_text: &str) -> Option<String> {
    let t = raw_param_text.trim();
    if t.is_empty() {
        return None;
    }
    // Colon-typed languages (`name: Type` in TS, Python, Rust, Kotlin, Swift)
    if let Some((_, after_colon)) = t.split_once(':') {
        return normalize_type_name(after_colon.split('=').next().unwrap_or(after_colon));
    }
    // Prefix-typed languages (`InitialDirContext idc`, `final HttpServletRequest req`, `r *http.Request`)
    let parts: Vec<&str> = t
        .split_whitespace()
        .filter(|tok| !tok.starts_with('@') && !tok.starts_with('['))
        .collect();
    if parts.len() >= 2 {
        if parts[0] == param_name {
            // Go `r *http.Request`
            return normalize_type_name(parts[1]);
        }
        if *parts.last().unwrap() == param_name {
            return normalize_type_name(parts[parts.len() - 2]);
        }
    }
    normalize_type_name(t)
}

fn record_typed_decl_into(node: NodeRef<'_, '_>, out: &mut HashMap<String, String>) {
    let ty_node = child_of_kind(node, "unann_type")
        .or_else(|| child_of_kind(node, "type"))
        .or_else(|| child_of_kind(node, "type_specifier"))
        .or_else(|| child_of_kind(node, "primitive_type"));
    let Some(ty_node) = ty_node else {
        return;
    };
    let Some(clean_ty) = normalize_type_name(node_text(ty_node)) else {
        return;
    };
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if matches!(ck, "var_decl" | "variable_declarator" | "init_declarator") {
            if let Some(id) = find_first(cur, is_ident_node) {
                let vname = node_text(id).trim();
                if !vname.is_empty() {
                    out.insert(vname.to_string(), clean_ty.clone());
                }
            }
            continue;
        }
        if cur.byte_range() == ty_node.byte_range() {
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
}

fn record_ts_field_member(node: NodeRef<'_, '_>, out: &mut HashMap<String, String>) {
    let mut fname = None;
    let mut ftype = None;
    for ch in node.children() {
        let ck = ch.kind();
        if ck.contains("decorator") || ck.contains("modifier") {
            continue;
        }
        if fname.is_none() && matches!(ck, "identifier" | "identifier_name" | "identifier_token") {
            if let Some(id) = find_first(ch, is_ident_node) {
                fname = Some(node_text(id).trim().to_string());
            }
        } else if ck == "type" || ck == "optional_type" {
            let raw_ty = node_text(ch).trim().trim_start_matches(':').trim();
            ftype = normalize_type_name(raw_ty);
        }
    }
    if let (Some(n), Some(ty)) = (fname, ftype) {
        out.insert(n, ty);
    }
}

fn infer_type_from_rhs_text(rhs: &str) -> Option<String> {
    let mut t = rhs.trim();
    if let Some(rest) = t.strip_prefix("await ") {
        t = rest.trim();
    }
    if t.starts_with('(') && t.ends_with(')') && t.len() >= 2 {
        t = t[1..t.len() - 1].trim();
    }
    if t.is_empty() {
        return None;
    }
    // `new Foo(...)`
    if let Some(rest) = t.strip_prefix("new ") {
        let head = rest.split(['(', '<', '{', ' ']).next().unwrap_or("");
        return normalize_type_name(head);
    }
    // `Command::new(...)`, `std::process::Command::new(...)`, Ruby `Wrapper.new(...)`
    if let Some(before) = t.split("::new(").next()
        && t.contains("::new(")
    {
        return normalize_type_name(before);
    }
    if let Some(before) = t.split(".new(").next()
        && t.contains(".new(")
    {
        return normalize_type_name(before);
    }
    let lower = t.to_ascii_lowercase();
    if lower.contains("newxpath(") {
        return Some("XPath".to_string());
    }
    if lower.contains("getwriter(") {
        return Some("PrintWriter".to_string());
    }
    if lower.contains("getsession(") {
        return Some("HttpSession".to_string());
    }
    if lower.contains("configparser(") {
        return Some("ConfigParser".to_string());
    }
    if lower.contains("newdocumentbuilder(") {
        return Some("DocumentBuilder".to_string());
    }
    if lower.contains("newsaxparser(") {
        return Some("SAXParser".to_string());
    }
    // Constructor call starting with uppercase identifier: `Process()`, `ProcessBuilder(...)`, `JdbcTemplate(...)`
    if let Some(open) = t.find('(') {
        let callee = t[..open].trim();
        let leaf = callee.rsplit(['.', ':']).next().unwrap_or(callee).trim();
        if leaf.chars().next().is_some_and(|c| c.is_ascii_uppercase()) && is_simple_ident(leaf) {
            return normalize_type_name(leaf);
        }
    }
    None
}

fn is_quoted_string_literal_text(s: &str) -> bool {
    let t = s.trim();
    let t = t.trim_start_matches(['b', 'B', 'r', 'R', 'u', 'U']);
    t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"'))
            || (t.starts_with('\'') && t.ends_with('\''))
            || (t.starts_with('`') && t.ends_with('`') && !t.contains("${")))
}

fn is_bool_or_zero_one_literal(s: &str) -> bool {
    let t = s.trim();
    matches!(t, "true" | "false" | "True" | "False" | "0" | "1")
}

fn is_slice_node(key_node: NodeRef<'_, '_>) -> bool {
    if key_node.kind() == "slice_expression"
        || find_first(key_node, |n| n.kind() == "slice_expression").is_some()
    {
        return true;
    }
    let t = node_text(key_node).trim();
    // Ignore quoted strings (`"a:b"`) and Ruby symbols (`:key`), detect `a:b`, `:b`, `a:`, `::2`
    if t.starts_with('"') || t.starts_with('\'') || t.starts_with('`') {
        return false;
    }
    if let Some(rest) = t.strip_prefix(':')
        && is_simple_ident(rest)
    {
        return false;
    }
    t.contains(':')
}

fn is_static_namespace_receiver(recv: &str) -> bool {
    let r = recv.trim();
    if matches!(
        r,
        "String"
            | "Strings"
            | "fmt"
            | "str"
            | "os"
            | "os.path"
            | "path"
            | "filepath"
            | "URLDecoder"
            | "URLEncoder"
            | "Base64"
            | "base64"
            | "JSON"
            | "json"
            | "urllib"
            | "urllib.parse"
            | "Path"
            | "Paths"
            | "PathBuf"
            | "std::path::Path"
            | "Files"
            | "File"
            | "Objects"
            | "Arrays"
            | "Collections"
            | "Buffer"
            | "Encoding"
            | "Convert"
            | "HttpUtility"
            | "WebUtility"
    ) {
        return true;
    }
    // Single UpperCamelCase class name (e.g. `URLDecoder`, `Base64`, `StringUtils`)
    is_simple_ident(r) && r.chars().next().is_some_and(|c| c.is_ascii_uppercase())
}

fn extract_out_param_var(arg_text: &str) -> Option<String> {
    let cleaned = arg_text
        .trim()
        .trim_start_matches('&')
        .trim_start_matches('*')
        .trim_start_matches("mut ")
        .trim();
    if is_simple_ident(cleaned) {
        Some(cleaned.to_string())
    } else {
        None
    }
}

fn looks_like_html_template(tpl: &str) -> bool {
    let lower = tpl.to_ascii_lowercase();
    const HTML_MARKERS: &[&str] = &[
        "<html",
        "<body",
        "<div",
        "<span",
        "<p>",
        "<p ",
        "<h1",
        "<h2",
        "<h3",
        "<h4",
        "<a ",
        "<img",
        "<script",
        "<iframe",
        "<form",
        "<input",
        "<table",
        "<ul",
        "<li",
        "<section",
        "<title",
        "<pre",
        "<strong",
        "<!doctype",
    ];
    HTML_MARKERS.iter().any(|m| lower.contains(m))
}

/// Classifies a dynamic template string (containing `TAINT_SENTINEL`) passed to an unresolved
/// external call as a secondary-parser candidate for SQL, HTML/XSS, or Bash/CMDi.
fn classify_embedded_template_sink(tpl: &str) -> Option<(u32, u64, &'static str)> {
    if !tpl.contains(TAINT_SENTINEL) {
        return None;
    }
    let upper = tpl.to_ascii_uppercase();
    if (upper.contains("SELECT ") && upper.contains(" FROM "))
        || upper.contains("INSERT INTO ")
        || (upper.contains("UPDATE ") && upper.contains(" SET "))
        || upper.contains("DELETE FROM ")
    {
        return Some((1, HAZ_SQLI, "sql"));
    }
    if looks_like_html_template(tpl) {
        return Some((3, maple_abi::HAZ_XSS, "html"));
    }
    let lower = tpl.to_ascii_lowercase();
    if lower.contains("; ")
        || lower.contains("&&")
        || lower.contains("| ")
        || lower.contains("sh -c")
        || lower.contains("bash -c")
        || lower.contains("rm -")
        || lower.contains("grep ")
        || lower.contains("curl ")
        || lower.contains("wget ")
    {
        return Some((2, HAZ_CMDI, "bash"));
    }
    None
}

// -----------------------------------------------------------------------------
// Heap / Class-Field, Type Hierarchy, Callback, Buffer Out-Param & MNET Helpers
// -----------------------------------------------------------------------------

fn merge_field_flow(
    map: &mut HashMap<(String, String), FieldFlow>,
    key: (String, String),
    flow: FieldFlow,
) {
    map.entry(key)
        .and_modify(|existing| {
            if existing.from_ctor_param.is_none() {
                existing.from_ctor_param = flow.from_ctor_param;
            }
            existing.source_mask |= flow.source_mask;
        })
        .or_insert(flow);
}

fn is_abstract_or_stub_body(language: &str, body: NodeRef<'_, '_>) -> bool {
    let t = node_text(body).trim();
    if t.is_empty() || t == ";" || t == "{}" {
        return true;
    }
    if language == "python" {
        let stripped = t.trim_start_matches(':').trim();
        if matches!(stripped, "pass" | "...") || stripped.starts_with("raise NotImplementedError") {
            return true;
        }
    }
    if t.starts_with('{') && t.ends_with('}') && t[1..t.len() - 1].trim().is_empty() {
        return true;
    }
    false
}

fn is_non_factory_builtin_type(ty: &str) -> bool {
    matches!(
        ty,
        "String"
            | "str"
            | "Int"
            | "Integer"
            | "Long"
            | "Double"
            | "Float"
            | "Boolean"
            | "Bool"
            | "Object"
            | "Any"
            | "Void"
            | "Unit"
            | "None"
            | "True"
            | "False"
            | "Array"
            | "List"
            | "ArrayList"
            | "LinkedList"
            | "Map"
            | "HashMap"
            | "Set"
            | "HashSet"
            | "Vec"
            | "Option"
            | "Result"
            | "Error"
            | "Exception"
            | "RuntimeException"
            | "Promise"
            | "Future"
    )
}

fn record_factory_return_from_expr(fb: &mut FnBuilder<'_>, expr: NodeRef<'_, '_>) {
    let txt = node_text(expr).trim();
    if let Some(ty) = infer_type_from_rhs_text(txt) {
        fb.record_factory_return_type(&ty);
        return;
    }
    let trimmed = txt.trim_start_matches('$');
    if is_simple_ident(trimmed)
        && let Some(ty) = fb.lookup_var_type(Some(txt))
    {
        fb.record_factory_return_type(&ty);
    }
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut angle: i32 = 0;
    let mut paren: i32 = 0;
    let mut bracket: i32 = 0;
    let mut start = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '<' => angle += 1,
            '>' => angle = (angle - 1).max(0),
            '(' => paren += 1,
            ')' => paren = (paren - 1).max(0),
            '[' => bracket += 1,
            ']' => bracket = (bracket - 1).max(0),
            ',' if angle == 0 && paren == 0 && bracket == 0 => {
                let piece = s[start..idx].trim();
                if !piece.is_empty() {
                    parts.push(piece);
                }
                start = idx + 1;
            }
            _ => {}
        }
    }
    let tail = s[start..].trim();
    if !tail.is_empty() {
        parts.push(tail);
    }
    parts
}

fn clean_parent_type_item(raw: &str) -> Option<String> {
    let mut s = raw.trim();
    for kw in [
        "public ",
        "private ",
        "protected ",
        "virtual ",
        "override ",
        "final ",
        "readonly ",
    ] {
        while let Some(rest) = s.strip_prefix(kw) {
            s = rest.trim_start();
        }
    }
    // Strip constructor args `Base(x)` or generic args `Service<String>`
    let head = s
        .split(['(', '<', '{', ' ', '\t', '\n'])
        .next()
        .unwrap_or("");
    let cleaned = normalize_type_name(head)?;
    if matches!(
        cleaned.as_str(),
        "object" | "Object" | "ABC" | "Protocol" | "Generic" | "Serializable" | "Cloneable"
    ) {
        return None;
    }
    Some(cleaned)
}

fn extract_keyword_parent_list(header: &str, keyword: &str, stop_keywords: &[&str]) -> Vec<String> {
    let mut out = Vec::new();
    let needle = format!(" {keyword} ");
    let Some(pos) = header.find(&needle) else {
        return out;
    };
    let mut rest = &header[pos + needle.len()..];
    for stop in stop_keywords {
        let stop_needle = format!(" {stop} ");
        if let Some(sp) = rest.find(&stop_needle) {
            rest = &rest[..sp];
        }
    }
    for part in split_top_level_commas(rest) {
        if let Some(p) = clean_parent_type_item(part)
            && !out.contains(&p)
        {
            out.push(p);
        }
    }
    out
}

/// Extracts `TypeHierarchy { child, parent }` edges from class/interface/struct/impl headers
/// across Java, TypeScript, JavaScript, Python, Rust, C#, C++, and PHP.
fn extract_type_hierarchies(
    language: &str,
    child_name: &str,
    node: NodeRef<'_, '_>,
) -> Vec<TypeHierarchy> {
    let mut out = Vec::new();
    let txt = node_text(node);

    // Rust `impl<T> Trait<T> for ConcreteStruct<T> where ... {`
    if node.kind() == "impl_item" {
        let head = txt.split('{').next().unwrap_or(txt);
        let head = head.split(" where ").next().unwrap_or(head).trim();
        if let Some((left, _right)) = head.split_once(" for ") {
            let mut trait_part = left.trim().trim_start_matches("impl").trim();
            // Skip leading generic parameter list `impl<T, U> Trait for Struct`
            if trait_part.starts_with('<') {
                let mut depth = 0i32;
                let mut end_idx = None;
                for (idx, ch) in trait_part.char_indices() {
                    if ch == '<' {
                        depth += 1;
                    } else if ch == '>' {
                        depth -= 1;
                        if depth == 0 {
                            end_idx = Some(idx + 1);
                            break;
                        }
                    }
                }
                if let Some(ei) = end_idx {
                    trait_part = trait_part[ei..].trim();
                }
            }
            if let Some(parent) = clean_parent_type_item(trait_part)
                && parent != child_name
            {
                out.push(TypeHierarchy {
                    child: child_name.to_string(),
                    parent,
                });
            }
        }
        return out;
    }

    // Python `class Impl(Service, Base):`
    if language == "python" {
        let first_line = txt.lines().next().unwrap_or(txt);
        let head = first_line.split(':').next().unwrap_or(first_line);
        if let Some(open) = head.find('(')
            && let Some(close) = head.rfind(')')
            && close > open
        {
            let bases = &head[open + 1..close];
            for part in split_top_level_commas(bases) {
                if part.contains('=') {
                    continue;
                }
                if let Some(parent) = clean_parent_type_item(part)
                    && parent != child_name
                {
                    out.push(TypeHierarchy {
                        child: child_name.to_string(),
                        parent,
                    });
                }
            }
        }
        return out;
    }

    // Brace-delimited header for Java, TS, JS, PHP, C#, C++
    let header_raw = txt.split('{').next().unwrap_or(txt);
    let header = header_raw.split_whitespace().collect::<Vec<_>>().join(" ");

    if matches!(
        language,
        "java" | "typescript" | "javascript" | "php" | "php_only"
    ) {
        let padded = format!(" {header} ");
        for parent in
            extract_keyword_parent_list(&padded, "extends", &["implements", "permits", "where"])
        {
            if parent != child_name {
                out.push(TypeHierarchy {
                    child: child_name.to_string(),
                    parent,
                });
            }
        }
        for parent in
            extract_keyword_parent_list(&padded, "implements", &["extends", "permits", "where"])
        {
            if parent != child_name && !out.iter().any(|h| h.parent == parent) {
                out.push(TypeHierarchy {
                    child: child_name.to_string(),
                    parent,
                });
            }
        }
        return out;
    }

    // C# / C++ `class Impl : Base, IService`
    if matches!(language, "csharp" | "cpp" | "c") {
        let before_where = header.split(" where ").next().unwrap_or(&header);
        // Find single `:` (not `::`) after the class name
        let bytes = before_where.as_bytes();
        let mut colon_pos = None;
        let mut idx = 0usize;
        while idx < bytes.len() {
            if bytes[idx] == b':' {
                if idx + 1 < bytes.len() && bytes[idx + 1] == b':' {
                    idx += 2;
                    continue;
                }
                colon_pos = Some(idx);
                break;
            }
            idx += 1;
        }
        if let Some(cp) = colon_pos {
            let bases = &before_where[cp + 1..];
            for part in split_top_level_commas(bases) {
                if let Some(parent) = clean_parent_type_item(part)
                    && parent != child_name
                {
                    out.push(TypeHierarchy {
                        child: child_name.to_string(),
                        parent,
                    });
                }
            }
        }
    }

    out
}

/// Pre-scans constructors and setters inside a class node for `this.field = param` / `self.field = param`
/// assignments so peer methods declared BEFORE the constructor still see `class_fields` provenance.
fn prescan_class_field_flows(
    language: &str,
    class_name: &str,
    class_node: NodeRef<'_, '_>,
    out: &mut HashMap<(String, String), FieldFlow>,
) {
    let mut stack = vec![class_node];
    while let Some(cur) = stack.pop() {
        if is_function_node(language, cur)
            || (cur.kind() == "class_member"
                && matches!(language, "typescript" | "javascript")
                && find_first(cur, |n| n.kind() == "runtime_parameters").is_some())
        {
            if let Some((fn_name, params, Some(body))) = extract_function_parts(language, cur) {
                let is_ctor = cur.kind() == "constructor_declaration"
                    || matches!(
                        fn_name.as_str(),
                        "constructor" | "__init__" | "__construct" | "initialize" | "init"
                    )
                    || (fn_name == class_name && matches!(language, "java" | "csharp" | "cpp"));
                let is_setter = fn_name.to_ascii_lowercase().starts_with("set");
                if is_ctor || is_setter {
                    let mut param_map: HashMap<String, (u8, u64)> = HashMap::new();
                    let mut p_idx = 0u8;
                    for (pname, ptype) in &params {
                        let norm = normalize_var_name(language, pname);
                        if norm.is_empty() || matches!(norm.as_str(), "self" | "cls" | "this") {
                            continue;
                        }
                        let sm = if catalog::is_request_handle_param(&norm, ptype) {
                            maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ
                        } else {
                            0
                        };
                        param_map.insert(norm, (p_idx, sm));
                        p_idx = p_idx.saturating_add(1);
                    }
                    let mut bstack = vec![body];
                    while let Some(bn) = bstack.pop() {
                        let bk = bn.kind();
                        if matches!(
                            bk,
                            "assignment"
                                | "assignment_expression"
                                | "statement_assignment"
                                | "statement_assignment_expression"
                                | "s_assign"
                                | "assigned_operand"
                                | "assignment_statement"
                        ) {
                            let bt = node_text(bn);
                            if let Some((lhs_raw, rhs_raw)) = bt.split_once('=')
                                && !rhs_raw.starts_with('=')
                                && let Some((obj_t, field_n)) = decompose_field_lhs(lhs_raw.trim())
                                && matches!(obj_t.as_str(), "self" | "this" | "$this")
                            {
                                let rhs_clean = rhs_raw.trim().trim_end_matches(';').trim();
                                let rhs_norm = normalize_var_name(language, rhs_clean);
                                if let Some(&(pi, sm)) = param_map.get(&rhs_norm) {
                                    merge_field_flow(
                                        out,
                                        (class_name.to_string(), field_n),
                                        FieldFlow {
                                            from_ctor_param: Some(pi),
                                            source_mask: sm,
                                        },
                                    );
                                }
                            }
                            continue;
                        }
                        push_children_rev(&mut bstack, bn);
                    }
                }
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
}

/// Emits `OP_ARG` + `OP_CALL_SUMMARY` + `PendingCallSite` for a direct higher-order callback invocation.
fn emit_direct_callback_call(
    fb: &mut FnBuilder<'_>,
    cb_callee: &str,
    payload_args: &[u16],
    span: (u32, u32),
) -> u16 {
    let (recv_opt, method_name) = split_callee(cb_callee);
    let recv_type_opt = fb.lookup_var_type(recv_opt.as_deref());
    let receiver_var = recv_opt.as_deref().and_then(|r| {
        if is_simple_ident(r.trim_start_matches('$')) {
            fb.var_ids.get(&normalize_var_name(fb.language, r)).copied()
        } else {
            None
        }
    });
    let mut arg_param_map = [MAPLE_ARG_NONE; MAPLE_MAX_PARAMS];
    let mut arg_sanitize_mask = 0u64;
    let capped = payload_args.len().min(MAPLE_MAX_PARAMS);
    for (idx, &av) in payload_args.iter().take(capped).enumerate() {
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
            src1: receiver_var.unwrap_or(u16::MAX),
            src2: 0,
            imm: u32::MAX as u64,
        },
        span,
    );
    let cs_idx = fb.call_sites.len();
    let receiver_source_call = receiver_var.and_then(|rv| fb.var_from_call.get(&rv).copied());
    fb.call_sites.push(PendingCallSite {
        inst_idx: 0,
        callee_raw: cb_callee.to_string(),
        receiver_name: recv_opt,
        receiver_type: recv_type_opt,
        method_name,
        receiver_var,
        arg_vars: payload_args.to_vec(),
        ret_var,
        arg_param_map,
        arg_sanitize_mask,
        ret_reaches_caller_ret: false,
        start_byte: span.0,
        end_byte: span.1,
        receiver_source_call,
        speculative_sink_insts: Vec::new(),
    });
    fb.call_locs.push((cs_idx, blk, local_off));
    ret_var
}

fn is_callable_callback_ref(fb: &FnBuilder<'_>, raw: &str) -> bool {
    let t = raw.trim();
    if t.is_empty()
        || is_quoted_string_literal_text(t)
        || matches!(
            t,
            "None" | "True" | "False" | "null" | "true" | "false" | "undefined" | "nil"
        )
        || t.chars().next().is_some_and(|c| c.is_ascii_digit())
    {
        return false;
    }
    // Accept simple ident or dotted/scoped `mod.handler` / `self.handler`
    let valid_path = t
        .split(['.', ':'])
        .all(|seg| seg.is_empty() || is_simple_ident(seg.trim_start_matches('$')));
    if !valid_path {
        return false;
    }
    let norm = normalize_var_name(fb.language, t);
    if fb.var_lambda_fn.contains_key(&norm) {
        return true;
    }
    // Reject function parameters (data values) unless explicitly bound to a lambda, while allowing
    // workspace function identifiers even if `lower_expr` provisionally allocated them in `var_ids`.
    t.contains('.') || t.contains("::") || !fb.param_names.iter().any(|p| p == &norm)
}

/// Attaches or dispatches higher-order callbacks such as:
/// - `JSONDecoder(object_hook=_revive_typed).decode(data)` (chained receiver callback)
/// - `json.loads(data, object_hook=_revive_typed)` / `JSON.parse(data, reviver)`
/// - `items.map(handler)` / `items.forEach(handler)` / `map(handler, items)`
#[allow(clippy::too_many_arguments)]
fn dispatch_higher_order_callbacks(
    fb: &mut FnBuilder<'_>,
    callee_lower: &str,
    method_lower: &str,
    receiver_var: Option<u16>,
    arg_vars: &[u16],
    arg_texts: &[String],
    mut ret_var: u16,
    span: (u32, u32),
) -> u16 {
    let mut kwarg_callbacks: Vec<(String, usize)> = Vec::new();
    let mut non_cb_arg_vars: Vec<u16> = Vec::new();

    for (idx, atxt) in arg_texts.iter().enumerate() {
        let mut matched_cb = false;
        if let Some((k, v)) = atxt.split_once('=')
            && !v.starts_with('=')
        {
            let kl = k.trim().to_ascii_lowercase();
            let vr = v.trim();
            let is_cb_key = matches!(
                kl.as_str(),
                "object_hook"
                    | "object_pairs_hook"
                    | "parse_float"
                    | "parse_int"
                    | "parse_constant"
                    | "callback"
                    | "cb"
                    | "handler"
                    | "hook"
                    | "reviver"
                    | "fn"
                    | "func"
                    | "mapper"
                    | "transform"
                    | "default"
                    | "key"
                    | "on_data"
                    | "on_message"
            );
            if is_cb_key {
                if let Some(&av) = arg_vars.get(idx)
                    && let Some(lname) = fb.tmp_lambda_fn.get(&av).cloned()
                {
                    kwarg_callbacks.push((lname, idx));
                    matched_cb = true;
                } else if is_callable_callback_ref(fb, vr) {
                    let norm = normalize_var_name(fb.language, vr);
                    let cb = fb
                        .var_lambda_fn
                        .get(&norm)
                        .cloned()
                        .unwrap_or_else(|| vr.to_string());
                    kwarg_callbacks.push((cb, idx));
                    matched_cb = true;
                }
            }
        }
        if !matched_cb && let Some(&av) = arg_vars.get(idx) {
            non_cb_arg_vars.push(av);
        }
    }

    // 1. Dispatch callbacks attached to the receiver (e.g. `JSONDecoder(object_hook=f).decode(data)`)
    if let Some(rv) = receiver_var
        && let Some(attached) = fb.var_attached_callbacks.get(&rv).cloned()
        && !non_cb_arg_vars.is_empty()
    {
        for cb in attached {
            let cb_ret = emit_direct_callback_call(fb, &cb, &non_cb_arg_vars, span);
            let merged = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: merged,
                    src1: ret_var,
                    src2: cb_ret,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(merged, ret_var, cb_ret);
            ret_var = merged;
        }
    }

    // 2. Kwarg callbacks: if there are data args, invoke immediately; otherwise attach to `ret_var`!
    if !kwarg_callbacks.is_empty() {
        if !non_cb_arg_vars.is_empty() {
            for (cb, _) in kwarg_callbacks {
                let cb_ret = emit_direct_callback_call(fb, &cb, &non_cb_arg_vars, span);
                let merged = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: merged,
                        src1: ret_var,
                        src2: cb_ret,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(merged, ret_var, cb_ret);
                ret_var = merged;
            }
        } else {
            let entry = fb.var_attached_callbacks.entry(ret_var).or_default();
            for (cb, _) in kwarg_callbacks {
                if !entry.contains(&cb) {
                    entry.push(cb);
                }
            }
        }
    }

    // 3. Receiver higher-order collection/promise methods (`items.map(handler)`, `p.then(handler)`)
    if matches!(
        method_lower,
        "map"
            | "flatmap"
            | "flat_map"
            | "foreach"
            | "for_each"
            | "filter"
            | "then"
            | "each"
            | "collect"
            | "transform"
    ) && let (Some(rv), Some(&a0), Some(a0_txt)) =
        (receiver_var, arg_vars.first(), arg_texts.first())
    {
        let cb_opt = fb.tmp_lambda_fn.get(&a0).cloned().or_else(|| {
            if is_callable_callback_ref(fb, a0_txt) {
                let norm = normalize_var_name(fb.language, a0_txt);
                Some(
                    fb.var_lambda_fn
                        .get(&norm)
                        .cloned()
                        .unwrap_or_else(|| a0_txt.trim().to_string()),
                )
            } else {
                None
            }
        });
        if let Some(cb) = cb_opt {
            let cb_ret = emit_direct_callback_call(fb, &cb, &[rv], span);
            let merged = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: merged,
                    src1: ret_var,
                    src2: cb_ret,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(merged, ret_var, cb_ret);
            ret_var = merged;
        }
    }

    // 4. Standalone functional calls: `map(handler, items)`, `filter(handler, items)`, `JSON.parse(data, reviver)`
    if matches!(
        callee_lower,
        "map" | "filter" | "reduce" | "functools.reduce" | "array_map" | "array_filter"
    ) && arg_vars.len() >= 2
    {
        let a0 = arg_vars[0];
        let a0_txt = &arg_texts[0];
        let cb_opt = fb.tmp_lambda_fn.get(&a0).cloned().or_else(|| {
            if is_callable_callback_ref(fb, a0_txt) {
                Some(a0_txt.trim().to_string())
            } else {
                None
            }
        });
        if let Some(cb) = cb_opt {
            let cb_ret = emit_direct_callback_call(fb, &cb, &arg_vars[1..], span);
            let merged = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: merged,
                    src1: ret_var,
                    src2: cb_ret,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(merged, ret_var, cb_ret);
            ret_var = merged;
        }
    } else if callee_lower == "json.parse" && arg_vars.len() >= 2 {
        let a1 = arg_vars[1];
        let a1_txt = &arg_texts[1];
        let cb_opt = fb.tmp_lambda_fn.get(&a1).cloned().or_else(|| {
            if is_callable_callback_ref(fb, a1_txt) {
                Some(a1_txt.trim().to_string())
            } else {
                None
            }
        });
        if let Some(cb) = cb_opt {
            let cb_ret = emit_direct_callback_call(fb, &cb, &[arg_vars[0]], span);
            let merged = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: merged,
                    src1: ret_var,
                    src2: cb_ret,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(merged, ret_var, cb_ret);
            ret_var = merged;
        }
    }

    ret_var
}

/// Substitutes printf/Go/Rust/Python format placeholders (`%s`, `%v`, `%q`, `%d`, `%.64s`, `{}`)
/// with either the corresponding constant string arg or `TAINT_SENTINEL`.
fn format_template_with_args(fmt_str: &str, val_args: &[u16], fb: &FnBuilder<'_>) -> String {
    let bytes = fmt_str.as_bytes();
    let mut out = String::with_capacity(fmt_str.len() + 32);
    let mut i = 0usize;
    let mut arg_idx = 0usize;

    let next_val = |idx: &mut usize| -> String {
        let cur = *idx;
        *idx += 1;
        if let Some(&av) = val_args.get(cur)
            && let Some(cs) = fb.var_const_str.get(&av)
        {
            return cs.clone();
        }
        TAINT_SENTINEL.to_string()
    };

    while i < bytes.len() {
        if bytes[i] == b'%' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'%' {
                out.push('%');
                i += 2;
                continue;
            }
            let mut j = i + 1;
            // Flags
            while j < bytes.len() && matches!(bytes[j], b'-' | b'+' | b' ' | b'#' | b'0') {
                j += 1;
            }
            // Width
            if j < bytes.len() && bytes[j] == b'*' {
                j += 1;
            } else {
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    j += 1;
                }
            }
            // Precision
            if j < bytes.len() && bytes[j] == b'.' {
                j += 1;
                if j < bytes.len() && bytes[j] == b'*' {
                    j += 1;
                } else {
                    while j < bytes.len() && bytes[j].is_ascii_digit() {
                        j += 1;
                    }
                }
            }
            // Length modifiers
            while j < bytes.len() && matches!(bytes[j], b'l' | b'h' | b'z' | b't' | b'j') {
                j += 1;
            }
            if j < bytes.len()
                && matches!(
                    bytes[j],
                    b's' | b'v'
                        | b'q'
                        | b'd'
                        | b'i'
                        | b'u'
                        | b'x'
                        | b'X'
                        | b'o'
                        | b'f'
                        | b'F'
                        | b'e'
                        | b'E'
                        | b'g'
                        | b'G'
                        | b'c'
                        | b'p'
                        | b'T'
                )
            {
                out.push_str(&next_val(&mut arg_idx));
                i = j + 1;
                continue;
            }
        }
        if bytes[i] == b'{' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'}' {
                out.push_str(&next_val(&mut arg_idx));
                i += 2;
                continue;
            }
            if let Some(close_off) = fmt_str[i + 1..].find('}') {
                let inner = &fmt_str[i + 1..i + 1 + close_off];
                if !inner.is_empty()
                    && (inner.chars().all(|c| c.is_ascii_digit()) || inner.starts_with(':'))
                {
                    let val = if let Ok(pos) = inner.parse::<usize>() {
                        val_args
                            .get(pos)
                            .and_then(|av| fb.var_const_str.get(av))
                            .cloned()
                            .unwrap_or_else(|| TAINT_SENTINEL.to_string())
                    } else {
                        next_val(&mut arg_idx)
                    };
                    out.push_str(&val);
                    i += close_off + 2;
                    continue;
                }
            }
        }
        if let Some(ch) = fmt_str[i..].chars().next() {
            out.push(ch);
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    out
}

fn is_buffer_target(fb: &FnBuilder<'_>, raw_arg: &str) -> bool {
    let trimmed = raw_arg.trim();
    if trimmed.starts_with('&') {
        return true;
    }
    if let Some(name) = extract_out_param_var(trimmed) {
        if let Some(&v) = fb.var_ids.get(&normalize_var_name(fb.language, &name))
            && fb.buffer_vars.contains(&v)
        {
            return true;
        }
        if let Some(ty) = fb.lookup_var_type(Some(&name)) {
            let tl = ty.to_ascii_lowercase();
            return tl.contains("buffer") || tl.contains("builder") || tl.contains("stringwriter");
        }
    }
    false
}

/// Lowers C/C++/Go pointer & buffer out-param formatters/writers:
/// `snprintf(buf, size, fmt, args...)`, `sprintf(buf, fmt, args...)`,
/// `fmt.Fprintf(&buf, fmt, args...)`, `io.WriteString(&buf, s)`, `buf.WriteString(s)`,
/// `strcpy(buf, src)`, `strcat(buf, src)`.
#[allow(clippy::too_many_arguments)]
fn try_lower_buffer_out_param_call(
    fb: &mut FnBuilder<'_>,
    callee_lower: &str,
    method_lower: &str,
    recv_str: Option<&str>,
    resolved_recv_var: Option<u16>,
    arg_vars: &[u16],
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
    span: (u32, u32),
) -> Option<u16> {
    // 1. C/C++ `snprintf(buf, size, fmt, args...)` / `vsnprintf(buf, size, fmt, ...)`
    if matches!(method_lower, "snprintf" | "vsnprintf" | "_snprintf") && arg_vars.len() >= 3 {
        let buf_name = extract_out_param_var(&arg_texts[0])?;
        let buf_var = fb.get_or_alloc_var(&buf_name);
        fb.buffer_vars.insert(buf_var);
        for &av in &arg_vars[2..] {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: buf_var,
                    src1: buf_var,
                    src2: av,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(buf_var, buf_var, av);
        }
        if let Some(Some(fs)) = arg_const_strs.get(2) {
            let tpl = format_template_with_args(fs, &arg_vars[3..], fb);
            fb.var_const_str.remove(&buf_var);
            fb.var_template_str.insert(buf_var, tpl);
        }
        return Some(fb.emit_unknown_clean(span));
    }

    // 2. C/C++ `sprintf(buf, fmt, args...)` / `vsprintf` / `asprintf(&buf, fmt, args...)`
    if (matches!(method_lower, "sprintf" | "vsprintf" | "asprintf")
        && arg_vars.len() >= 2
        && (matches!(fb.language, "c" | "cpp")
            || method_lower == "asprintf"
            || arg_texts[0].trim_start().starts_with('&'))
        && !is_quoted_string_literal_text(&arg_texts[0]))
    {
        let buf_name = extract_out_param_var(&arg_texts[0])?;
        let buf_var = fb.get_or_alloc_var(&buf_name);
        fb.buffer_vars.insert(buf_var);
        for &av in &arg_vars[1..] {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: buf_var,
                    src1: buf_var,
                    src2: av,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(buf_var, buf_var, av);
        }
        if let Some(Some(fs)) = arg_const_strs.get(1) {
            let tpl = format_template_with_args(fs, &arg_vars[2..], fb);
            fb.var_const_str.remove(&buf_var);
            fb.var_template_str.insert(buf_var, tpl);
        }
        return Some(fb.emit_unknown_clean(span));
    }

    // 3. Go `fmt.Fprintf(&buf, fmt, args...)` / `fmt.Fprint(&buf, ...)` / `fmt.Fprintln(&buf, ...)`
    if matches!(callee_lower, "fmt.fprintf" | "fmt.fprint" | "fmt.fprintln")
        && arg_vars.len() >= 2
        && is_buffer_target(fb, &arg_texts[0])
    {
        let buf_name = extract_out_param_var(&arg_texts[0])?;
        let buf_var = fb.get_or_alloc_var(&buf_name);
        fb.buffer_vars.insert(buf_var);
        let prev_tpl = fb
            .var_template_str
            .get(&buf_var)
            .cloned()
            .unwrap_or_default();
        for &av in &arg_vars[1..] {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: buf_var,
                    src1: buf_var,
                    src2: av,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(buf_var, buf_var, av);
        }
        if callee_lower == "fmt.fprintf"
            && let Some(Some(fs)) = arg_const_strs.get(1)
        {
            let piece = format_template_with_args(fs, &arg_vars[2..], fb);
            fb.var_const_str.remove(&buf_var);
            fb.var_template_str
                .insert(buf_var, format!("{prev_tpl}{piece}"));
        }
        return Some(fb.emit_unknown_clean(span));
    }

    // 4. `io.WriteString(&buf, s)` / `WriteString(&buf, s)` / `buf.WriteString(s)`
    if method_lower == "writestring" {
        if arg_vars.len() >= 2 && is_buffer_target(fb, &arg_texts[0]) {
            let buf_name = extract_out_param_var(&arg_texts[0])?;
            let buf_var = fb.get_or_alloc_var(&buf_name);
            fb.buffer_vars.insert(buf_var);
            let prev_tpl = fb
                .var_template_str
                .get(&buf_var)
                .cloned()
                .unwrap_or_default();
            let src_v = arg_vars[1];
            let piece = fb
                .var_template_str
                .get(&src_v)
                .cloned()
                .unwrap_or_else(|| TAINT_SENTINEL.to_string());
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: buf_var,
                    src1: buf_var,
                    src2: src_v,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(buf_var, buf_var, src_v);
            fb.var_template_str
                .insert(buf_var, format!("{prev_tpl}{piece}"));
            return Some(fb.emit_unknown_clean(span));
        }
        if arg_vars.len() == 1
            && let Some(r) = recv_str
            && !matches!(
                r.to_ascii_lowercase().as_str(),
                "w" | "rw" | "res" | "resp" | "response"
            )
            && let Some(buf_var) = resolved_recv_var
        {
            fb.buffer_vars.insert(buf_var);
            let prev_tpl = fb
                .var_template_str
                .get(&buf_var)
                .cloned()
                .unwrap_or_default();
            let src_v = arg_vars[0];
            let piece = fb
                .var_template_str
                .get(&src_v)
                .cloned()
                .unwrap_or_else(|| TAINT_SENTINEL.to_string());
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: buf_var,
                    src1: buf_var,
                    src2: src_v,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(buf_var, buf_var, src_v);
            fb.var_template_str
                .insert(buf_var, format!("{prev_tpl}{piece}"));
            return Some(fb.emit_unknown_clean(span));
        }
    }

    // 5. C/C++ `strcpy`/`strncpy` and `strcat`/`strncat`
    if matches!(fb.language, "c" | "cpp")
        && matches!(method_lower, "strcpy" | "strncpy" | "strcat" | "strncat")
        && arg_vars.len() >= 2
    {
        let buf_name = extract_out_param_var(&arg_texts[0])?;
        let buf_var = fb.get_or_alloc_var(&buf_name);
        let src_v = arg_vars[1];
        if matches!(method_lower, "strcpy" | "strncpy") {
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst: buf_var,
                    src1: src_v,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(buf_var, src_v);
        } else {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst: buf_var,
                    src1: buf_var,
                    src2: src_v,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(buf_var, buf_var, src_v);
        }
        return Some(buf_var);
    }

    None
}

fn looks_like_sql_text(s: &str) -> bool {
    let upper = s.to_ascii_uppercase();
    (upper.contains("SELECT ") && upper.contains(" FROM "))
        || upper.contains("INSERT INTO ")
        || (upper.contains("UPDATE ") && upper.contains(" SET "))
        || upper.contains("DELETE FROM ")
}

fn looks_like_bash_text(s: &str) -> bool {
    let lower = s.to_ascii_lowercase();
    lower.contains("; ")
        || lower.contains("&&")
        || lower.contains("| ")
        || lower.contains("sh -c")
        || lower.contains("bash -c")
        || lower.contains("rm -")
        || lower.contains("grep ")
        || lower.contains("curl ")
        || lower.contains("wget ")
}

/// Derives domain-specific hazard clear mask and conservative `MapleCharSet128` for a
/// guard predicate classified by `MNET0002` (`MNET_CLS_GUARD_PRED`) or named validator.
fn mnet_guard_mask_and_charset(callee_lower: &str, has_url_arg: bool) -> (u64, MapleCharSet128) {
    if has_url_arg
        || callee_lower.contains("url")
        || callee_lower.contains("uri")
        || callee_lower.contains("redirect")
        || callee_lower.contains("host")
        || callee_lower.contains("domain")
        || callee_lower.contains("origin")
        || callee_lower.contains("scheme")
        || callee_lower.contains("ssrf")
    {
        return (
            HAZ_SSRF | HAZ_REDIRECT,
            MapleCharSet128::urlencoded_alphabet().union(MapleCharSet128::from_bytes(b":/?#=&@")),
        );
    }
    if callee_lower.contains("path")
        || callee_lower.contains("file")
        || callee_lower.contains("dir")
    {
        return (
            HAZ_PATH,
            MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"_.-")),
        );
    }
    if callee_lower.contains("html")
        || callee_lower.contains("xss")
        || callee_lower.contains("markup")
    {
        return (HAZ_XSS, MapleCharSet128::after_html_escape());
    }
    if callee_lower.contains("sql")
        || callee_lower.contains("column")
        || callee_lower.contains("table")
    {
        return (
            HAZ_SQLI,
            MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"_-")),
        );
    }
    if callee_lower.contains("cmd") || callee_lower.contains("shell") {
        return (
            HAZ_CMDI,
            MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"_.-/")),
        );
    }
    (
        ALL_INJECTION_HAZ,
        MapleCharSet128::alnum().union(MapleCharSet128::from_bytes(b"_.-")),
    )
}

/// Selects the primary data input variable for a sanitizer call, skipping leading DB/context
/// handles in C/PHP-style `(conn, input, ...)` APIs such as `PQescapeLiteral(conn, str, len)`.
fn select_sanitizer_input_var(
    arg_vars: &[u16],
    arg_texts: &[String],
    receiver_var: Option<u16>,
    recv_str: Option<&str>,
) -> Option<u16> {
    if arg_vars.len() >= 2
        && let Some(first_txt) = arg_texts.first()
    {
        let norm = first_txt
            .trim()
            .trim_start_matches(['&', '*', '$'])
            .to_ascii_lowercase();
        let leaf = norm.rsplit(['.', ':', '>']).next().unwrap_or(&norm);
        if matches!(
            leaf,
            "conn"
                | "connection"
                | "db"
                | "dbh"
                | "pg"
                | "pgconn"
                | "mysql"
                | "mysqli"
                | "pdo"
                | "link"
                | "ctx"
                | "context"
                | "handle"
                | "session"
                | "client"
        ) {
            return Some(arg_vars[1]);
        }
    }
    arg_vars.first().copied().or_else(|| {
        receiver_var.filter(|_| recv_str.is_none_or(|r| !is_static_namespace_receiver(r)))
    })
}

/// Invokes the embedded INT8 assembly micro-classifier (`mnet::infer_unseen_api`) on calls
/// that did NOT match `catalog.rs`'s deterministic tables, tagging every emitted speculative
/// `OP_SOURCE`/`OP_SINK`/`OP_MERGE`/`OP_SANITIZE`/`OP_CHARSET_INTERSECT`/`OP_TYPESTATE` in
/// `fb.speculative_sink_locs` so `linker.rs` neutralizes them to `OP_NOP` if the call resolves
/// to a defined workspace function!
#[allow(clippy::too_many_arguments)]
fn apply_mnet_speculative_inference(
    fb: &mut FnBuilder<'_>,
    cs_idx: usize,
    method_name: &str,
    recv_str: Option<&str>,
    recv_type: Option<&str>,
    receiver_var: Option<u16>,
    arg_vars: &[u16],
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
    ret_var: u16,
    already_emitted_sinks: &[(u16, u32)],
    span: (u32, u32),
) {
    let mut has_sql_tpl = false;
    let mut has_html_tpl = false;
    let mut has_bash_tpl = false;
    let mut has_url_arg = false;
    let mut has_out_ref = false;

    for (idx, &av) in arg_vars.iter().enumerate() {
        if let Some(tpl) = fb.var_template_str.get(&av) {
            if looks_like_sql_text(tpl) {
                has_sql_tpl = true;
            }
            if looks_like_html_template(tpl) {
                has_html_tpl = true;
            }
            if looks_like_bash_text(tpl) {
                has_bash_tpl = true;
            }
        }
        if fb.url_derived_vars.contains(&av) {
            has_url_arg = true;
        }
        if let Some(Some(cs)) = arg_const_strs.get(idx) {
            let cl = cs.to_ascii_lowercase();
            if cl.starts_with("http://") || cl.starts_with("https://") {
                has_url_arg = true;
            }
        }
        if let Some(atxt) = arg_texts.get(idx) {
            let t = atxt.trim();
            if t.starts_with('&') || t.starts_with("out ") || t.starts_with("ref ") {
                has_out_ref = true;
            }
        }
    }

    let lang = if fb.language == "php_only" {
        "php"
    } else {
        fb.language
    };

    let feat_input = mnet::CallFeatureInput {
        callee_name: method_name,
        receiver_raw: recv_str.unwrap_or(""),
        receiver_type: recv_type.unwrap_or(""),
        arg_count: arg_vars.len(),
        lang,
        has_sql_tpl,
        has_html_tpl,
        has_bash_tpl,
        has_url_arg,
        is_in_condition: fb.in_condition,
        has_out_ref,
    };

    let Some(role) = mnet::infer_unseen_api(&feat_input) else {
        return;
    };

    match role {
        mnet::InferredApiRole::SourceHttp => {
            let mask = maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ;
            let (sblk, slocal) = fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: ret_var,
                    src1: 0,
                    src2: 0,
                    imm: mask,
                },
                span,
            );
            fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
        }
        mnet::InferredApiRole::SourceEnvFile => {
            let mask = maple_abi::BIT_ENV_VAR | maple_abi::BIT_FILE_INPUT | ALL_INJECTION_HAZ;
            let (sblk, slocal) = fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: ret_var,
                    src1: 0,
                    src2: 0,
                    imm: mask,
                },
                span,
            );
            fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
        }
        mnet::InferredApiRole::Sink {
            rule_id,
            hazard_mask,
            secondary_lang,
        } => {
            // Respect parameterized-query safety: if arg 0 is a static SQL string literal
            // (e.g. `cursor.execute("SELECT * FROM users WHERE id = ?", (uid,))`) or a
            // non-shell argv list for CMDi, never emit a false speculative sink!
            if rule_id == 1 && arg_const_strs.first().and_then(|o| o.as_deref()).is_some() {
                return;
            }
            if rule_id == 2
                && let Some(&a0) = arg_vars.first()
                && is_safe_non_shell_argv(fb, a0)
            {
                return;
            }
            if !arg_vars.is_empty() {
                for &av in arg_vars {
                    if fb.var_const_str.contains_key(&av)
                        || fb.var_const_int.contains_key(&av)
                        || already_emitted_sinks.contains(&(av, rule_id))
                    {
                        continue;
                    }
                    let (sblk, slocal) =
                        emit_sink_inst(fb, rule_id, hazard_mask, secondary_lang, av, span);
                    fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
                }
            } else if let Some(rv) = receiver_var {
                let (sblk, slocal) =
                    emit_sink_inst(fb, rule_id, hazard_mask, secondary_lang, rv, span);
                fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
            }
        }
        mnet::InferredApiRole::Propagator => {
            if let Some(rv) = receiver_var
                && recv_str.is_none_or(|r| !is_static_namespace_receiver(r))
            {
                let (sblk, slocal) = fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: ret_var,
                        src1: ret_var,
                        src2: rv,
                        imm: 0,
                    },
                    span,
                );
                fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
                fb.emit_merge_metadata(ret_var, ret_var, rv);
            }
            for &av in arg_vars {
                let (sblk, slocal) = fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: ret_var,
                        src1: ret_var,
                        src2: av,
                        imm: 0,
                    },
                    span,
                );
                fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
                fb.emit_merge_metadata(ret_var, ret_var, av);
            }
        }
        mnet::InferredApiRole::Sanitize {
            clear_hazards,
            charset,
        } => {
            if let Some(input_var) =
                select_sanitizer_input_var(arg_vars, arg_texts, receiver_var, recv_str)
            {
                let tmp = fb.alloc_tmp();
                let (sblk1, slocal1) = fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: tmp,
                        src1: input_var,
                        src2: 0,
                        imm: clear_hazards,
                    },
                    span,
                );
                fb.speculative_sink_locs.push((cs_idx, sblk1, slocal1));

                let mask_idx = fb.intern_charset_mask(charset);
                let (sblk2, slocal2) = fb.emit(
                    MapleInst {
                        op: OP_CHARSET_INTERSECT,
                        aux: 0,
                        dst: ret_var,
                        src1: tmp,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
                fb.speculative_sink_locs.push((cs_idx, sblk2, slocal2));
                if let Some(&p) = fb.var_param_origin.get(&input_var) {
                    fb.var_param_origin.insert(ret_var, p);
                }
            }
        }
        mnet::InferredApiRole::GuardPredicate => {
            // Guard predicates return a clean boolean validation result; path-sensitive
            // `OP_GUARD_SANITIZE` + `OP_CHARSET_GUARD` are emitted on the validated branch
            // inside `extract_guard_sanitizers` / `extract_flat_guard_sanitizers`.
        }
        mnet::InferredApiRole::SafeDeserXml => {
            let (sblk1, slocal1) = fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst: ret_var,
                    src1: 0,
                    src2: 0,
                    imm: TS_DESER_SAFE,
                },
                span,
            );
            fb.speculative_sink_locs.push((cs_idx, sblk1, slocal1));
            fb.safe_deser_vars.insert(ret_var);

            if let Some(rv) = receiver_var {
                let (sblk2, slocal2) = fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst: rv,
                        src1: 0,
                        src2: 0,
                        imm: TS_XML_UNSAFE,
                    },
                    span,
                );
                fb.speculative_sink_locs.push((cs_idx, sblk2, slocal2));
            }
        }
    }
}
