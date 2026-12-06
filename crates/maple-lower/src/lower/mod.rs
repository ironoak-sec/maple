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

mod bash;
mod builder;
mod call;
mod expr;
mod flat;
mod guards;
mod helpers;
mod stmt;

use std::collections::{HashMap, HashSet};

use ironoak::{NodeRef, Tree};
use maple_abi::{
    ALL_INJECTION_HAZ, BIN_ADD, BIN_AND, BIN_DIV, BIN_EQ, BIN_GE, BIN_GT, BIN_LE, BIN_LT, BIN_MOD,
    BIN_MUL, BIN_NE, BIN_OR, BIN_SUB, BIN_XOR, CONST_TOP_VAL, HAZ_CMDI, HAZ_CODEI, HAZ_HEADER,
    HAZ_LDAPI, HAZ_LOGI, HAZ_MEM_OOB, HAZ_PATH, HAZ_REDIRECT, HAZ_SQLI, HAZ_SSRF, HAZ_TRUSTBOUND,
    HAZ_XPATHI, HAZ_XSS, HAZ_XXE, INT_CHECK_I32_RANGE, INT_CHECK_IN_BOUNDS, INT_CHECK_NONZERO,
    INT_CHECK_SIZE_LE, MAPLE_ARG_NONE, MAPLE_MAX_PARAMS, MAPLE_NO_BLOCK, MERGE_STR_CONCAT,
    MapleBlock, MapleCharSet128, MapleInst, OP_ARG, OP_BRANCH_CONST, OP_CALL_SUMMARY,
    OP_CHARSET_GUARD, OP_CHARSET_INTERSECT, OP_CONST_BINOP, OP_COPY, OP_GUARD_SANITIZE,
    OP_INT_CHECK, OP_KILL, OP_LOAD_KEY, OP_MERGE, OP_NOP, OP_RETURN, OP_SANITIZE, OP_SINK,
    OP_SOURCE, OP_STORE_FIELD_SUMMARY, OP_STORE_KEY, OP_TYPESTATE, TS_ALLOCATED,
    TS_COOKIE_NO_SECURE, TS_DESER_SAFE, TS_FIXED_BUF, TS_FREED, TS_MAYBE_NULL, TS_OP_CHECK,
    TS_OP_CLEAR, TS_OP_SET, TS_PTR_OFFSET, TS_XML_UNSAFE, fnv1a_56, pack_const_int, pack_const_str,
    param_tag_bit,
};

use crate::{catalog, charset, effects, mnet};

pub(crate) use helpers::{contains_real_html_tag, is_quoted_string_literal_text, split_callee};

use bash::*;
use builder::*;
use call::*;
use expr::*;
use flat::*;
use guards::*;
use helpers::*;
use stmt::*;

/// Compact zero-allocation bitflags tracked per string variable during lowering.
const STR_FLAG_IS_STR: u8 = 1 << 0;

const STR_FLAG_DYNAMIC: u8 = 1 << 1;

const STR_FLAG_URL_PREFIX: u8 = 1 << 2;

const STR_FLAG_HINT_SQL: u8 = 1 << 3;

const STR_FLAG_HINT_HTML: u8 = 1 << 4;

const STR_FLAG_HINT_BASH: u8 = 1 << 5;

const STR_FLAG_HINT_REDIRECT: u8 = 1 << 6;

/// Maximum ordered element registers tracked per list/array variable for IR-native joins and indexing.
const MAX_LIST_TRACKED_ITEMS: usize = 16;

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
    /// Register IDs of formal parameters `0..N` (1:1 with `param_names`).
    pub param_vars: Vec<u16>,
    pub num_params: u32,
    pub num_vars: u32,
    pub is_entrypoint: bool,
    /// `true` when this function/method is lexically private/protected/static/nested (never a public library root).
    pub is_non_public: bool,
    /// `true` when this function/method has a concrete body (`false` for abstract/interface decls).
    pub has_body: bool,
    /// Concrete class names returned by this function (e.g. `return new Impl()` -> `["Impl"]`).
    pub factory_returns: Vec<String>,
    pub decorators: Vec<String>,
    pub blocks: Vec<MapleBlock>,
    pub insts: Vec<MapleInst>,
    /// Exact `(start_byte, end_byte)` in source for every instruction in `insts`.
    pub inst_spans: Vec<(u32, u32)>,
    /// Sorted `(global_inst_idx, string_literal)` for `OP_KILL` constant strings emitted in `insts`.
    pub const_strs: Vec<(u32, String)>,
    /// Inter-procedural call sites awaiting resolution by `link_workspace`.
    pub call_sites: Vec<PendingCallSite>,
    /// Deduplicated 128-bit ASCII character-set masks referenced by `OP_CHARSET_*` instructions.
    pub charset_masks: Vec<MapleCharSet128>,
    /// Basic block indices directly terminated by a built-in `noreturn` call (`abort`, `exit`, etc.).
    pub noreturn_blocks: Vec<u16>,
    /// Bitmask of `param_tag_bit(p)` for compile-time typed directory parameters (`File`, `Path`,
    /// `URL`, `PathBuf`, `Dir`) proven as relational path confinement bases (`cand ⊆ destDir`).
    pub guarded_dir_param_bits: u64,
    /// `true` when this class method returns a member field of its enclosing class (`return v;` /
    /// `return this->v;`), so resolved zero-arg virtual/instance getters preserve receiver taint.
    pub returns_receiver_field: bool,
    /// Sorted `(global_inst_idx, var_id)` pairs recording variables proven at that exact sink/call
    /// program point to have `\n` ONLY from a trailing-newline regex end anchor (`$` without `/D`
    /// in PHP, Python `$`, or `\Z`) whose regex body itself forbids `\n`.
    pub trailing_only_nl_sinks: Vec<(u32, u16)>,
}

/// Call site emitted with `OP_CALL_SUMMARY.imm = u32::MAX` pending cross-file linking.
#[derive(Clone, Debug)]
pub struct PendingCallSite {
    pub inst_idx: u32,
    /// Basic block index in which `OP_CALL_SUMMARY` was emitted.
    pub block_idx: u16,
    pub callee_raw: String,
    pub receiver_name: Option<String>,
    /// Declared or inferred static type name of `receiver_name`, if known (e.g. `UserService`).
    pub receiver_type: Option<String>,
    pub method_name: String,
    pub receiver_var: Option<u16>,
    pub arg_vars: Vec<u16>,
    /// Optional keyword/named-argument labels (1:1 with `arg_vars` when present, e.g. Python `kw=val`).
    pub arg_kw_names: Vec<Option<String>>,
    pub ret_var: u16,
    pub arg_param_map: [u8; MAPLE_MAX_PARAMS],
    pub arg_sanitize_mask: u64,
    pub ret_reaches_caller_ret: bool,
    pub start_byte: u32,
    pub end_byte: u32,
    /// Resolved target global function IDs populated by `link_workspace`.
    pub resolved_targets: Vec<u32>,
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

/// Shared read-only per-file lowering context (static `.properties`/`.ini` resources,
/// pre-scanned file-local function definitions, C/C++ `#define` macros, and verified validators).
struct FileLowerCtx<'s> {
    resource_properties: Option<&'s HashMap<String, String>>,
    defined_fns: HashSet<String>,
    c_char_validators: HashMap<String, MapleCharSet128>,
    c_freeing_fns: HashSet<String>,
    c_obj_macros: HashMap<String, String>,
    c_fn_macros: HashMap<String, (String, String)>,
    c_fn_ptr_aliases: HashMap<String, String>,
    file_global_vars: HashSet<String>,
    module_const_strs: HashMap<String, String>,
    module_var_types: HashMap<String, String>,
    /// Java 16+ `record` positional component names (`RecordName -> [comp0, comp1, ...]`).
    java_record_components: HashMap<String, Vec<String>>,
    /// Java 16+ `record` methods explicitly overridden in the record body (`(RecordName, method)`).
    java_record_overridden_methods: HashSet<(String, String)>,
    /// Body-driven in-place class field sanitizer methods (`(ClassName, method_name) -> FieldSanitizerEffect`).
    /// Strictly populated ONLY for straight-line unconditional `$this->f = <builtin_san>($this->f)`
    /// methods with no subsequent overwrites or subclass overrides.
    class_field_sanitizers: HashMap<(String, String), FieldSanitizerEffect>,
    /// Concrete methods defined on classes in this file (`(ClassName, method_name)`), so local
    /// user-defined class getters (`$sanitizer->getData()`) are NEVER misclassified as external
    /// framework HTTP sources by `catalog::classify_source_call_with_args`.
    defined_class_methods: HashSet<(String, String)>,
    go_imports_math_rand: bool,
    php_has_expat_ext_entity: bool,
}

/// Verified straight-line in-place field sanitization effect of a class method
/// (`$this->field = <sanitizer>($this->field)`).
#[derive(Clone, Debug)]
struct FieldSanitizerEffect {
    field_name: String,
    clear_mask: u64,
    charset: Option<MapleCharSet128>,
    /// `true` iff EVERY field of the class is sanitized by this method and the class is not
    /// subclassed in this file (so sanitizing the receiver slot cannot mask another unsanitized field).
    all_fields_sanitized: bool,
}

/// Directly lowers an Ironoak CST [`Tree`] into a [`LoweredFile`] of Maple Micro-IR CFGs.
pub fn lower_file(
    file_id: u32,
    path: impl Into<String>,
    language: &'static str,
    tree: &Tree<'_>,
) -> LoweredFile {
    lower_file_with_properties(file_id, path, language, tree, None)
}

/// Directly lowers an Ironoak CST [`Tree`] into a [`LoweredFile`] of Maple Micro-IR CFGs,
/// resolving static `.properties` / `.ini` configuration lookups against `resource_properties`.
pub fn lower_file_with_properties(
    file_id: u32,
    path: impl Into<String>,
    language: &'static str,
    tree: &Tree<'_>,
    resource_properties: Option<&HashMap<String, String>>,
) -> LoweredFile {
    let path = path.into();
    let source = tree.source();
    let root = tree.root();

    let file_ctx = prescan_file_lower_ctx(language, source, root, resource_properties);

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
        &file_ctx,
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
    // and always flush nested functions (e.g. inline route lambdas), local imports, and direct findings.
    file.imports
        .extend(std::mem::take(&mut top_builder.local_imports));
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

/// Fast single-pass pre-scan collecting file-local function definitions, C/C++ `#define` macros,
/// verified C `<ctype.h>` char-class validator functions, and C freeing helpers.
fn prescan_file_lower_ctx<'s>(
    language: &'static str,
    source: &str,
    root: NodeRef<'_, '_>,
    resource_properties: Option<&'s HashMap<String, String>>,
) -> FileLowerCtx<'s> {
    let mut defined_fns = HashSet::new();
    let mut c_char_validators = HashMap::new();
    let mut c_freeing_fns = HashSet::new();
    let mut c_obj_macros = HashMap::new();
    let mut c_fn_macros = HashMap::new();
    let mut c_fn_ptr_aliases = HashMap::new();
    let mut file_global_vars = HashSet::new();
    let mut module_const_strs = HashMap::new();
    let mut module_var_types = HashMap::new();
    let mut java_record_components = HashMap::new();
    let mut java_record_overridden_methods = HashSet::new();
    let mut class_field_sanitizers = HashMap::new();
    let mut defined_class_methods = HashSet::new();
    let mut go_imports_math_rand = false;
    let mut php_has_expat_ext_entity = false;

    // Prescan top-level immutable ALL_CAPS string constants (`BASE_DIR = "/var/app/uploads/"`,
    // `const BASE_DIR = "..."`) and class-level Java/C# constants (`static final String BASE_DIR = "..."`,
    // `private const string BASE_DIR = "..."`, `public static readonly string BASE_DIR = "..."`).
    //
    // SOUNDNESS:
    // 1. NEVER accept bare indented `const ` or `final ` (those are method-local in JS/TS/Java/Rust).
    // 2. Track EVERY assignment to an ALL_CAPS identifier anywhere in the file (including non-literal
    //    or method-local assignments): if a name is assigned more than once, evict it from
    //    `module_const_strs` so conflicting definitions NEVER poison sibling functions!
    let mut seen_const_names: HashSet<String> = HashSet::new();
    let mut conflicted_const_names: HashSet<String> = HashSet::new();
    for line in source.lines() {
        let is_indented = line.starts_with([' ', '\t']);
        let raw_trimmed = line.trim().trim_end_matches(';').trim();
        if let Some((raw_lhs, raw_rhs)) = raw_trimmed.split_once('=')
            && !raw_rhs.starts_with('=')
            && !raw_lhs.ends_with(['!', '<', '>', ':', '+', '-', '*', '/', '%', '&', '|', '^'])
        {
            let is_all_caps = |s: &str| {
                s.len() >= 2
                    && s.bytes()
                        .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
                    && s.bytes().any(|b| b.is_ascii_uppercase())
            };
            let lhs_before_colon = raw_lhs
                .split(':')
                .next()
                .unwrap_or(raw_lhs)
                .split_whitespace()
                .last()
                .unwrap_or("");
            let lhs_last = raw_lhs
                .split_whitespace()
                .last()
                .unwrap_or("")
                .trim_end_matches(':');
            let cand_name = if is_all_caps(lhs_before_colon) {
                Some(lhs_before_colon)
            } else if is_all_caps(lhs_last) {
                Some(lhs_last)
            } else {
                None
            };
            if let Some(cname) = cand_name
                && !seen_const_names.insert(cname.to_string())
            {
                conflicted_const_names.insert(cname.to_string());
                module_const_strs.remove(cname);
            }
        }

        let (has_visibility, after_vis) = if let Some(rest) = raw_trimmed.strip_prefix("public ") {
            (true, rest.trim())
        } else if let Some(rest) = raw_trimmed.strip_prefix("private ") {
            (true, rest.trim())
        } else if let Some(rest) = raw_trimmed.strip_prefix("protected ") {
            (true, rest.trim())
        } else if let Some(rest) = raw_trimmed.strip_prefix("export ") {
            (false, rest.trim())
        } else {
            (false, raw_trimmed)
        };
        let (is_class_const_decl, after_qual) = if let Some(rest) =
            after_vis.strip_prefix("static final ")
        {
            (true, rest.trim())
        } else if let Some(rest) = after_vis.strip_prefix("final static ") {
            (true, rest.trim())
        } else if has_visibility && let Some(rest) = after_vis.strip_prefix("const ") {
            (true, rest.trim())
        } else if has_visibility && let Some(rest) = after_vis.strip_prefix("static readonly ") {
            (true, rest.trim())
        } else if !is_indented
            && let Some(rest) = after_vis
                .strip_prefix("const ")
                .or_else(|| after_vis.strip_prefix("final "))
        {
            (false, rest.trim())
        } else {
            (false, after_vis)
        };
        if is_indented && !is_class_const_decl {
            continue;
        }
        let trimmed = after_qual
            .strip_prefix("String ")
            .or_else(|| after_qual.strip_prefix("string "))
            .unwrap_or(after_qual)
            .trim();
        if let Some((lhs, rhs)) = trimmed.split_once('=') {
            let lhs = lhs.trim();
            let rhs = rhs.trim();
            if !rhs.starts_with('=')
                && lhs.len() >= 2
                && lhs
                    .bytes()
                    .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
                && lhs.bytes().any(|b| b.is_ascii_uppercase())
                && is_quoted_string_literal_text(rhs)
            {
                if !conflicted_const_names.contains(lhs) {
                    module_const_strs.insert(lhs.to_string(), unquote_string(rhs));
                }
            } else if !is_indented
                && language == "python"
                && !rhs.starts_with('=')
                && is_simple_ident(lhs)
                && (rhs.starts_with("re.compile(") || rhs.starts_with("regex.compile("))
            {
                module_var_types.insert(lhs.to_string(), "re.Pattern".to_string());
            }
        }
    }

    if is_c_or_cpp(language) {
        // Pre-seed standard C integer limit macros (overridable by file `#define`s)
        c_obj_macros.insert("INT_MAX".to_string(), "2147483647".to_string());
        c_obj_macros.insert("INT_MIN".to_string(), "-2147483648".to_string());
        c_obj_macros.insert("INT32_MAX".to_string(), "2147483647".to_string());
        c_obj_macros.insert("INT32_MIN".to_string(), "-2147483648".to_string());
        c_obj_macros.insert("SHRT_MAX".to_string(), "32767".to_string());
        c_obj_macros.insert("SHRT_MIN".to_string(), "-32768".to_string());
        c_obj_macros.insert("UINT_MAX".to_string(), "4294967295".to_string());
        parse_c_define_macros(source, &mut c_obj_macros, &mut c_fn_macros);
    }

    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if is_function_node(language, cur) {
            if let Some((name, params, body_opt)) = extract_function_parts(language, cur) {
                defined_fns.insert(name.clone());
                if is_c_or_cpp(language)
                    && let Some(body) = body_opt
                {
                    if let Some((param_name, _)) = params.first()
                        && let Some(cs) = extract_c_validator_fn_charset(body, param_name)
                    {
                        c_char_validators.insert(name.clone(), cs);
                    }
                    let body_txt = node_text(body);
                    if body_txt.contains("free(")
                        || body_txt.contains("free (")
                        || body_txt.contains("delete ")
                        || body_txt.contains("delete[")
                    {
                        c_freeing_fns.insert(name);
                    }
                }
            }
            continue;
        }
        if is_c_or_cpp(language)
            && cur.kind() == "declaration"
            && cur.parent().is_some_and(|p| {
                matches!(
                    p.kind(),
                    "source_file"
                        | "top_item"
                        | "top_items"
                        | "translation_unit"
                        | "external_declaration"
                        | "external_declarations"
                        | "declaration_list"
                        | "declaration_seq"
                        | "preproc_conditional"
                        | "linkage_specification"
                        | "namespace_body"
                )
            })
        {
            let mut matched_fn_ptr = false;
            for ch in cur.children() {
                if matches!(
                    ch.kind(),
                    "init_declarator" | "init_declarator_list" | "unresolved_init_declarator"
                ) {
                    if let Some((alias, target)) = extract_c_fn_ptr_alias(node_text(ch)) {
                        file_global_vars.insert(alias.clone());
                        c_fn_ptr_aliases.insert(alias, target);
                        matched_fn_ptr = true;
                    } else if !node_text(ch).contains('(') {
                        for id in collect_identifiers_vec(ch) {
                            file_global_vars.insert(id);
                        }
                    }
                }
            }
            if !matched_fn_ptr && let Some((alias, target)) = extract_c_fn_ptr_alias(node_text(cur))
            {
                c_fn_ptr_aliases.insert(alias, target);
            }
        }
        if language == "go"
            && matches!(cur.kind(), "import_spec" | "import_declaration")
            && (node_text(cur).contains("\"math/rand\"")
                || node_text(cur).contains("\"math/rand/v2\""))
        {
            go_imports_math_rand = true;
        }
        push_children_rev(&mut stack, cur);
    }

    if matches!(language, "php" | "php_only")
        && source
            .to_ascii_lowercase()
            .contains("xml_set_external_entity_ref_handler")
    {
        let mut pstack = vec![root];
        while let Some(cur) = pstack.pop() {
            if let Some(parts) = decompose_call(cur)
                && catalog::is_php_expat_unsafe_config(&parts.callee_raw.to_ascii_lowercase())
            {
                php_has_expat_ext_entity = true;
                break;
            }
            push_children_rev(&mut pstack, cur);
        }
    }

    if language == "java" {
        prescan_java_records(
            root,
            &mut java_record_components,
            &mut java_record_overridden_methods,
        );
    }
    if matches!(
        language,
        "php" | "php_only" | "python" | "java" | "csharp" | "javascript" | "typescript"
    ) {
        prescan_class_field_sanitizers(
            language,
            root,
            &mut class_field_sanitizers,
            &mut defined_class_methods,
        );
    }

    FileLowerCtx {
        resource_properties,
        defined_fns,
        c_char_validators,
        c_freeing_fns,
        c_obj_macros,
        c_fn_macros,
        c_fn_ptr_aliases,
        file_global_vars,
        module_const_strs,
        module_var_types,
        java_record_components,
        java_record_overridden_methods,
        class_field_sanitizers,
        defined_class_methods,
        go_imports_math_rand,
        php_has_expat_ext_entity,
    }
}

/// Prescans Java 16+ `record Name(Type a, Type b) { ... }` declarations into positional component
/// lists and records any explicitly overridden zero-arg methods inside the record body.
fn prescan_java_records(
    root: NodeRef<'_, '_>,
    components_out: &mut HashMap<String, Vec<String>>,
    overridden_out: &mut HashSet<(String, String)>,
) {
    let mut stack = vec![root];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "record_declaration"
            && let Some(rec_name) = extract_type_name("java", cur)
        {
            let mut comps = Vec::new();
            if let Some(opt_params) = cur.children().find(|c| {
                matches!(
                    c.kind(),
                    "opt_params" | "formal_parameters" | "parameters" | "parameter_list"
                )
            }) {
                let mut pstack = vec![opt_params];
                while let Some(pcur) = pstack.pop() {
                    if matches!(pcur.kind(), "parameter" | "formal_parameter") {
                        let pkids: Vec<_> = pcur.children().collect();
                        if let Some(ident) = pkids.into_iter().rev().find_map(|c| {
                            if c.kind() == "ident" || is_ident_node(c) {
                                Some(node_text(c).trim().to_string())
                            } else {
                                None
                            }
                        }) && is_simple_ident(&ident)
                        {
                            comps.push(ident);
                        }
                        continue;
                    }
                    push_children_rev(&mut pstack, pcur);
                }
            }
            if !comps.is_empty() {
                components_out.insert(rec_name.clone(), comps);
            }
            if let Some(body) = cur.children().find(|c| c.kind() == "class_body") {
                let mut bstack = vec![body];
                while let Some(bcur) = bstack.pop() {
                    if bcur.kind() == "method_declaration" {
                        if let Some((mname, _, _)) = extract_function_parts("java", bcur) {
                            overridden_out.insert((rec_name.clone(), mname));
                        }
                        continue;
                    }
                    push_children_rev(&mut bstack, bcur);
                }
            }
        }
        push_children_rev(&mut stack, cur);
    }
}

/// Extracts all return expression nodes from a Go `return e0, e1, ...` statement.
fn collect_go_return_exprs<'t, 'g>(node: NodeRef<'t, 'g>) -> Vec<NodeRef<'t, 'g>> {
    let mut out = Vec::new();
    let mut saw_return = false;
    for child in node.children() {
        let t = node_text(child).trim();
        if t == "return" || child.kind() == "return" || child.kind() == "keyword_return" {
            saw_return = true;
            continue;
        }
        if !saw_return || matches!(t, ";" | "," | "" | "\n") {
            continue;
        }
        if child.kind() == "expression_list" {
            let mut estack = vec![child];
            while let Some(cur) = estack.pop() {
                if cur.kind() == "expression_list" {
                    let kids: Vec<_> = cur.children().collect();
                    for k in kids.into_iter().rev() {
                        let kt = node_text(k).trim();
                        if !kt.is_empty() && kt != "," {
                            estack.push(k);
                        }
                    }
                } else {
                    out.push(cur);
                }
            }
        } else {
            out.push(child);
        }
    }
    out
}

/// Returns the non-trivial Go return slot indices (`>= 1`, up to 3) present in `body` so we only
/// synthesize per-slot return projections when slot `k >= 1` can carry dynamic/parameter values.
fn collect_go_nontrivial_return_slots(body: NodeRef<'_, '_>) -> Vec<usize> {
    let mut slots: Vec<usize> = Vec::new();
    let mut stack = vec![body];
    while let Some(cur) = stack.pop() {
        if matches!(cur.kind(), "function_literal" | "func_literal") {
            continue;
        }
        if cur.kind() == "return_statement" {
            let exprs = collect_go_return_exprs(cur);
            for (idx, expr) in exprs.iter().enumerate().skip(1).take(3) {
                let txt = node_text(*expr).trim();
                let is_trivial_const = matches!(txt, "nil" | "true" | "false" | "")
                    || is_quoted_string_literal_text(txt)
                    || txt.parse::<i64>().is_ok()
                    || txt.parse::<f64>().is_ok();
                if !is_trivial_const && !slots.contains(&idx) {
                    slots.push(idx);
                }
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    slots.sort_unstable();
    slots
}

/// Extracts `(fn_ptr_ident, target_fn_ident)` from a file-scope C/C++ function-pointer
/// initializer such as `static void (*zmalloc_oom_handler)(size_t) = zmalloc_default_oom;`.
fn extract_c_fn_ptr_alias(decl_text: &str) -> Option<(String, String)> {
    let trimmed = decl_text.trim().trim_end_matches(';').trim();
    let (lhs, rhs_raw) = trimmed.split_once('=')?;
    let rhs = rhs_raw.trim().trim_start_matches('&').trim();
    if !is_simple_ident(rhs) || matches!(rhs, "NULL" | "nullptr") {
        return None;
    }
    let bytes = lhs.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'(' {
            let mut j = i + 1;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'*' {
                j += 1;
                if let Some(rel_close) = lhs[j..].find(')') {
                    let inside = lhs[j..j + rel_close].trim();
                    let ident = inside
                        .split_whitespace()
                        .last()
                        .unwrap_or("")
                        .trim_start_matches('*');
                    let after_close = lhs[j + rel_close + 1..].trim_start();
                    if is_simple_ident(ident) && after_close.starts_with('(') {
                        return Some((ident.to_string(), rhs.to_string()));
                    }
                }
            }
        }
        i += 1;
    }
    None
}

/// Parses lightweight top-level C/C++ `#define NAME VALUE` and 1-parameter `#define NAME(x) BODY`
/// directives into object-like and function-like macro maps.
fn parse_c_define_macros(
    source: &str,
    obj_macros: &mut HashMap<String, String>,
    fn_macros: &mut HashMap<String, (String, String)>,
) {
    for raw_line in source.lines() {
        let trimmed = raw_line.trim_start();
        let Some(rest) = trimmed.strip_prefix('#') else {
            continue;
        };
        let rest = rest.trim_start();
        let Some(after_def) = rest.strip_prefix("define") else {
            continue;
        };
        if !after_def.starts_with(|c: char| c.is_ascii_whitespace()) {
            continue;
        }
        let body = after_def.trim_start();
        let name_end = body
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .unwrap_or(body.len());
        if name_end == 0 {
            continue;
        }
        let name = &body[..name_end];
        if !is_simple_ident(name) {
            continue;
        }
        let tail = &body[name_end..];
        // Strip trailing line or inline block comments from the macro expansion
        let strip_comment = |s: &str| -> String {
            let s = s.split("//").next().unwrap_or(s);
            let s = if let Some(idx) = s.find("/*") {
                &s[..idx]
            } else {
                s
            };
            s.trim().trim_end_matches('\\').trim().to_string()
        };
        if let Some(after_lp) = tail.strip_prefix('(') {
            // Function-like macro: `#define NAME(param) BODY` (only single-param macros)
            if let Some(rp) = after_lp.find(')') {
                let param = after_lp[..rp].trim();
                let expansion = strip_comment(&after_lp[rp + 1..]);
                if is_simple_ident(param) && !expansion.is_empty() {
                    fn_macros.insert(name.to_string(), (param.to_string(), expansion));
                }
            }
        } else if tail.starts_with(|c: char| c.is_ascii_whitespace()) {
            let expansion = strip_comment(tail);
            if !expansion.is_empty() {
                obj_macros.insert(name.to_string(), expansion);
            }
        }
    }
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
    if file.language == "python"
        && (matches!(kind, "import_statement" | "import_from_statement")
            || (kind == "simple_statement" && {
                let trimmed = text.trim();
                trimmed.starts_with("import ") || trimmed.starts_with("from ")
            }))
    {
        extract_python_import(file, node);
        return;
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
                let mod_allowlists = top.collect_named_allowlists();
                let mod_regexes = top.collect_named_regexes();
                let empty_bash = HashMap::new();
                lower_function_node(
                    file,
                    route_handlers,
                    class_stack,
                    class_fields,
                    &mod_allowlists,
                    &mod_regexes,
                    &empty_bash,
                    top.file_ctx,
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
        let mod_allowlists = top.collect_named_allowlists();
        let mod_regexes = top.collect_named_regexes();
        let bash_enclosing_taint = if file.language == "bash" {
            top.collect_bash_tainted_vars()
        } else {
            HashMap::new()
        };
        lower_function_node(
            file,
            route_handlers,
            class_stack,
            class_fields,
            &mod_allowlists,
            &mod_regexes,
            &bash_enclosing_taint,
            top.file_ctx,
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

    // Bash `command` wrapping a `compound_command` (`while_statement`) + sibling `redirects`
    // (e.g. `while read -r line; do ... done <<< "$QUERY_STRING"`): keep them together in `lower_stmt`!
    if file.language == "bash"
        && kind == "command"
        && find_first(node, |n| n.kind() == "while_statement").is_some()
        && find_first(node, |n| matches!(n.kind(), "redirects" | "redirect")).is_some()
    {
        lower_stmt(top, node, 0);
        return;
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
        "constructor_definition" if language == "cpp" => node
            .parent()
            .is_none_or(|p| p.kind() != "constructor_definition"),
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
        | "open_if_statement"
        | "matched_if_statement"
        | "unmatched_if_statement"
        | "selection_statement"
        | "switch_statement"
        | "unmatched_switch_statement"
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
        | "do_while_statement"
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
        | "var_spec"
        | "const_spec"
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
fn lower_function_node<'s, 't, 'g>(
    file: &mut LoweredFile,
    route_handlers: &mut HashSet<String>,
    class_stack: &[String],
    class_fields: &[HashMap<String, String>],
    module_allowlists: &HashMap<String, MapleCharSet128>,
    module_regexes: &HashMap<String, MapleCharSet128>,
    bash_enclosing_taint: &HashMap<String, u64>,
    file_ctx: &'s FileLowerCtx<'s>,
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
    let is_koa_entry = matches!(file.language, "javascript" | "typescript")
        && params.len() == 1
        && body_opt.is_some_and(|b| is_koa_ctx_handler(&params[0].0, node_text(b)));
    let is_entry = is_koa_entry
        || catalog::is_entrypoint_signature(file.language, &name, &params, &all_decorators);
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
        file_ctx,
    );
    fb.source = "";
    fb.is_constructor = is_ctor;
    fb.is_non_public = extract_is_non_public(file.language, node);
    fb.has_body = has_body;
    fb.class_field_flows = file.class_fields.clone();
    fb.module_allowlists = module_allowlists.clone();
    fb.module_regexes = module_regexes.clone();
    fb.seed_class_fields(class_fields);
    fb.seed_params(&params, has_route_dec);

    // PHP 8 Constructor Property Promotion (`public function __construct(private string $cmd, ...)`):
    // NEVER forge `BIT_HTTP_PARAM` for plain non-source promoted params (`source_mask == 0`,
    // use `from_ctor_param` + `OP_STORE_FIELD_SUMMARY` + `OP_STORE_KEY` on `$this`!).
    if matches!(file.language, "php" | "php_only") && is_ctor {
        let this_var = fb.get_or_alloc_var("this");
        for (pidx, (pname, ptype)) in params.iter().enumerate() {
            if !is_php_promoted_param_type(ptype) {
                continue;
            }
            let norm = normalize_var_name(file.language, pname);
            if norm.is_empty() {
                continue;
            }
            let sm = if catalog::is_request_handle_param(&norm, ptype) {
                maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ
            } else {
                0
            };
            fb.record_class_field_flow(
                &norm,
                FieldFlow {
                    from_ctor_param: u8::try_from(pidx).ok(),
                    source_mask: sm,
                },
            );
            if let Some(&pv) = fb.param_vars.get(pidx) {
                fb.emit(
                    MapleInst {
                        op: OP_STORE_KEY,
                        aux: 1,
                        dst: this_var,
                        src1: 0,
                        src2: pv,
                        imm: fnv1a_56(norm.as_bytes()),
                    },
                    span,
                );
                fb.emit(
                    MapleInst {
                        op: OP_STORE_FIELD_SUMMARY,
                        aux: 0,
                        dst: 0,
                        src1: this_var,
                        src2: pv,
                        imm: 0,
                    },
                    span,
                );
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: this_var,
                        src1: this_var,
                        src2: pv,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(this_var, this_var, pv);
            }
        }
    }

    // C++ constructor member-initializer lists (`HeldValue(const std::string &s) : v(s) {}`):
    // lower each `member_initializer(field, arg)` into `OP_STORE_KEY` + `OP_STORE_FIELD_SUMMARY` + `OP_MERGE` on `this`.
    if file.language == "cpp"
        && is_ctor
        && let Some(cil) = find_first(node, |n| n.kind() == "constructor_initializer_list")
    {
        let this_var = fb.get_or_alloc_var("this");
        let mut istack = vec![cil];
        while let Some(cur) = istack.pop() {
            if cur.kind() == "member_initializer" {
                let mkids: Vec<_> = cur
                    .children()
                    .filter(|c| !node_text(*c).trim().is_empty())
                    .collect();
                if mkids.len() >= 2
                    && let Some(fname_node) = find_first(mkids[0], is_ident_node)
                {
                    let fname = node_text(fname_node).trim().to_string();
                    let args = collect_cpp_init_args(mkids[1]);
                    if let Some(&arg_n) = args.first() {
                        let av = lower_expr(&mut fb, arg_n, 0);
                        let from_ctor_param = fb.var_param_origin.get(&av).copied();
                        let sm = fb.var_source_mask.get(&av).copied().unwrap_or(0);
                        fb.record_class_field_flow(
                            &fname,
                            FieldFlow {
                                from_ctor_param,
                                source_mask: sm,
                            },
                        );
                        fb.emit(
                            MapleInst {
                                op: OP_STORE_KEY,
                                aux: 1,
                                dst: this_var,
                                src1: 0,
                                src2: av,
                                imm: fnv1a_56(fname.as_bytes()),
                            },
                            span,
                        );
                        fb.emit(
                            MapleInst {
                                op: OP_STORE_FIELD_SUMMARY,
                                aux: 0,
                                dst: 0,
                                src1: this_var,
                                src2: av,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit(
                            MapleInst {
                                op: OP_MERGE,
                                aux: 0,
                                dst: this_var,
                                src1: this_var,
                                src2: av,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_merge_metadata(this_var, this_var, av);
                    }
                }
                continue;
            }
            push_children_rev(&mut istack, cur);
        }
    }

    // Track whether a non-constructor class method returns an instance member field (`return v;` / `return this->v;`).
    if fb.class_name.is_some()
        && !is_ctor
        && let Some(body) = body_opt
        && method_returns_class_field(file.language, body, class_fields, &params)
    {
        fb.returns_receiver_field = true;
    }

    if let Some(body) = body_opt {
        if file.language == "bash" && !bash_enclosing_taint.is_empty() {
            seed_bash_dynamic_scope_vars(&mut fb, bash_enclosing_taint, body, span);
        }
        scan_route_registration(body, route_handlers);
        if is_c_or_cpp(file.language) {
            let fn_name_clone = fb.name.clone();
            check_c_uncontrolled_recursion(&mut fb, &fn_name_clone, &params, body);
        }
        if file.language == "rust" {
            lower_rust_fn_body(&mut fb, body, 0);
        } else {
            lower_stmt(&mut fb, body, 0);
        }
    }

    // Emit escape summary calls for any escaped lambda whose captured variable was mutated after escape!
    if !fb.is_cur_terminated() {
        flush_escaped_mutated_lambdas(&mut fb, span);
    }

    // Emit C/C++ CWE-401 memory leak checks at function fallthrough exit (if not terminated).
    if is_c_or_cpp(fb.language) && !fb.is_cur_terminated() {
        emit_c_memory_leak_checks(&mut fb, None, None, span);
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
    file.imports.extend(std::mem::take(&mut fb.local_imports));

    let (func, nested, direct) = fb.finish(file.functions.len() as u32);
    let go_proj_base = (file.language == "go").then(|| {
        (
            func.name.clone(),
            func.qualified_name.clone(),
            func.class_name.clone(),
        )
    });
    file.direct_findings.extend(direct);
    file.functions.push(func);
    file.functions.extend(nested);

    // Go Multi-Return Per-Slot Projection Theorem:
    // When a Go function returns multiple values (`return e0, e1, ...`) and slot `k >= 1` is
    // non-trivial (not `nil`/literal), emit a sink-suppressed projection `name.__ret_slot_{k}`
    // whose `OP_RETURN` selects expression `k`. Callers `a, b := fn(x)` query `fn` for slot 0
    // and `fn.__ret_slot_1` for slot 1, achieving exact per-slot taint & charset precision!
    if let Some((bname, bqual, bcls)) = go_proj_base
        && let Some(body) = body_opt
    {
        for slot_idx in collect_go_nontrivial_return_slots(body) {
            let proj_name = format!("{bname}.__ret_slot_{slot_idx}");
            let proj_qual = format!("{bqual}.__ret_slot_{slot_idx}");
            let mut pfb = FnBuilder::new(
                "",
                file.language,
                file.file_id,
                proj_name,
                proj_qual,
                bcls.clone(),
                span,
                false,
                Vec::new(),
                file_ctx,
            );
            pfb.is_non_public = true;
            pfb.has_body = true;
            pfb.return_slot_index = slot_idx;
            pfb.suppress_sinks = true;
            pfb.class_field_flows = file.class_fields.clone();
            pfb.module_allowlists = module_allowlists.clone();
            pfb.module_regexes = module_regexes.clone();
            pfb.seed_class_fields(class_fields);
            pfb.seed_params(&params, false);
            lower_stmt(&mut pfb, body, 0);
            let (pfunc, _, _) = pfb.finish(0);
            file.functions.push(pfunc);
        }
    }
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
    let is_koa_entry = matches!(parent_fb.language, "javascript" | "typescript")
        && params.len() == 1
        && body_opt.is_some_and(|b| is_koa_ctx_handler(&params[0].0, node_text(b)));
    let is_entry = is_koa_entry
        || catalog::is_entrypoint_signature(parent_fb.language, &name, &params, &all_decorators);
    let qualified_name = format!("{}.{name}", parent_fb.qualified_name);
    let span = node_span(node);

    // Hybrid Lambda Lifting (Challenger 3.1): collect referenced parent variables so `child_fb`
    // receives them as synthetic formal parameters (`__capture_*`, overflowing into slot 7 if
    // `explicit + captured > MAPLE_MAX_PARAMS`). Direct calls pass CURRENT parent registers via
    // `OP_ARG`, and escape sites (HOF / return) emit a single synthetic escape call!
    let mut captured_names: Vec<String> = Vec::new();
    let mut anon_field_captures: Vec<(String, String)> = Vec::new();
    if !is_entry && let Some(body) = body_opt {
        let inner_param_set: HashSet<String> = params
            .iter()
            .map(|(p, _)| normalize_var_name(parent_fb.language, p))
            .collect();
        let ref_names = if parent_fb.language == "bash" {
            extract_bash_referenced_vars(node_text(body))
        } else {
            collect_identifiers_vec(body)
        };
        let norm_self = normalize_var_name(parent_fb.language, &name);
        for id in ref_names {
            let norm = normalize_var_name(parent_fb.language, &id);
            if inner_param_set.contains(&norm) || norm == norm_self {
                continue;
            }
            if parent_fb.var_ids.contains_key(&norm) && !captured_names.contains(&norm) {
                captured_names.push(norm);
            }
        }
        // For local anonymous class methods, capture synthetic parent registers holding each
        // constructor-initialized field (`$this->field`) referenced in the method body so both
        // sinks inside methods (`system($this->v)`) and field mutations work with exact precision!
        if let Some(ref cls) = parent_fb.class_name {
            let mut matching_fields: Vec<(String, String)> = parent_fb
                .anon_ctor_field_vars
                .iter()
                .filter(|((c, _), _)| c == cls)
                .map(|((_, f), synth_var)| (f.clone(), synth_var.clone()))
                .collect();
            matching_fields.sort();
            let body_txt = node_text(body);
            for (field, synth_var) in matching_fields {
                if body_txt.contains(&field)
                    && parent_fb.var_ids.contains_key(&synth_var)
                    && !captured_names.contains(&synth_var)
                {
                    captured_names.push(synth_var.clone());
                    anon_field_captures.push((field, synth_var));
                }
            }
        }
    }

    let mut child_fb = FnBuilder::new(
        "",
        parent_fb.language,
        parent_fb.file_id,
        name.clone(),
        qualified_name,
        parent_fb.class_name.clone(),
        span,
        is_entry,
        all_decorators,
        parent_fb.file_ctx,
    );
    child_fb.is_non_public = !has_route_dec;
    let is_nested_ctor = node.kind() == "constructor_declaration"
        || matches!(
            name.as_str(),
            "constructor" | "__init__" | "__construct" | "initialize" | "init"
        );
    child_fb.is_constructor = is_nested_ctor;
    child_fb.class_field_flows = parent_fb.class_field_flows.clone();
    child_fb.var_types = parent_fb.var_types.clone();
    for (k, v) in &parent_fb.var_lambda_fn {
        if !params
            .iter()
            .any(|(p, _)| normalize_var_name(parent_fb.language, p) == *k)
        {
            child_fb.var_lambda_fn.insert(k.clone(), v.clone());
        }
    }
    child_fb.module_allowlists = parent_fb.collect_named_allowlists();
    child_fb.module_regexes = parent_fb.collect_named_regexes();
    child_fb.seed_params(&params, has_route_dec);
    if matches!(parent_fb.language, "php" | "php_only") && is_nested_ctor {
        let this_var = child_fb.get_or_alloc_var("this");
        for (pidx, (pname, ptype)) in params.iter().enumerate() {
            if !is_php_promoted_param_type(ptype) {
                continue;
            }
            let norm = normalize_var_name(parent_fb.language, pname);
            if norm.is_empty() {
                continue;
            }
            child_fb.record_class_field_flow(
                &norm,
                FieldFlow {
                    from_ctor_param: u8::try_from(pidx).ok(),
                    source_mask: 0,
                },
            );
            if let Some(&pv) = child_fb.param_vars.get(pidx) {
                child_fb.emit(
                    MapleInst {
                        op: OP_STORE_KEY,
                        aux: 1,
                        dst: this_var,
                        src1: 0,
                        src2: pv,
                        imm: fnv1a_56(norm.as_bytes()),
                    },
                    span,
                );
                child_fb.emit(
                    MapleInst {
                        op: OP_STORE_FIELD_SUMMARY,
                        aux: 0,
                        dst: 0,
                        src1: this_var,
                        src2: pv,
                        imm: 0,
                    },
                    span,
                );
            }
        }
    }
    if child_fb.class_name.is_some()
        && !is_nested_ctor
        && let Some(body) = body_opt
        && method_returns_class_field(parent_fb.language, body, &[], &params)
    {
        child_fb.returns_receiver_field = true;
    }
    if !is_entry && parent_fb.language != "bash" && !captured_names.is_empty() {
        seed_lifted_captures(&mut child_fb, params.len(), &captured_names, span);
        if !anon_field_captures.is_empty() {
            let this_var = child_fb.get_or_alloc_var("this");
            for (field, synth_var) in &anon_field_captures {
                if let Some(&cap_v) = child_fb.var_ids.get(synth_var) {
                    child_fb.emit(
                        MapleInst {
                            op: OP_STORE_KEY,
                            aux: 1,
                            dst: this_var,
                            src1: 0,
                            src2: cap_v,
                            imm: fnv1a_56(field.as_bytes()),
                        },
                        span,
                    );
                }
            }
        }
        let lifted_info = LiftedLambdaInfo {
            callee_name: name.clone(),
            explicit_params: params.len(),
            captured_names,
            escaped: false,
            mutated_after_escape: false,
        };
        if let Some(ref cls) = parent_fb.class_name {
            parent_fb
                .lifted_lambdas
                .insert(format!("{cls}.{name}"), lifted_info);
        } else {
            let fn_var = parent_fb.get_or_alloc_var(&name);
            let norm_name = normalize_var_name(parent_fb.language, &name);
            parent_fb.var_lambda_fn.insert(norm_name, name.clone());
            parent_fb.tmp_lambda_fn.insert(fn_var, name.clone());
            parent_fb.lifted_lambdas.insert(name, lifted_info);
        }
    }
    if let Some(body) = body_opt {
        // Bash uses dynamic scoping: propagate enclosing tainted variables referenced
        // in the nested helper body into `child_fb`!
        if parent_fb.language == "bash" {
            let enclosing = parent_fb.collect_bash_tainted_vars();
            if !enclosing.is_empty() {
                seed_bash_dynamic_scope_vars(&mut child_fb, &enclosing, body, span);
            }
        }
        if parent_fb.language == "rust" {
            lower_rust_fn_body(&mut child_fb, body, 0);
        } else {
            lower_stmt(&mut child_fb, body, 0);
        }
    }
    parent_fb
        .local_imports
        .extend(std::mem::take(&mut child_fb.local_imports));
    let (func, nested, direct) = child_fb.finish(0);
    parent_fb.direct_findings.extend(direct);
    parent_fb.nested_functions.push(func);
    parent_fb.nested_functions.extend(nested);
}

/// Lowers a Rust function body block, emitting an implicit `OP_RETURN` for a trailing
/// expression (`block_tail` or final semicolon-less expression) if the block did not
/// already terminate with `return`.
fn lower_rust_fn_body(fb: &mut FnBuilder<'_>, body: NodeRef<'_, '_>, depth: u32) {
    let (leading_stmts, tail_node) = flatten_rust_block_items(body);
    for child in leading_stmts {
        if fb.is_cur_terminated() {
            break;
        }
        lower_stmt(fb, child, depth + 1);
    }
    if !fb.is_cur_terminated()
        && let Some(tail) = tail_node
    {
        let inner_tail = unwrap_transparent_expr(tail);
        if is_return_node(inner_tail)
            || is_terminating_jump_node(inner_tail)
            || is_loop_node(inner_tail)
        {
            lower_stmt(fb, inner_tail, depth + 1);
        } else if is_if_node(inner_tail)
            || is_switch_node(inner_tail)
            || is_block_container(inner_tail.kind())
        {
            if let Some(rv) = lower_rust_block_value(fb, inner_tail, depth + 1)
                && !fb.is_cur_terminated()
            {
                emit_return_inst(fb, rv, node_span(tail));
            }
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
            let params_node = find_first(node, |n| {
                matches!(n.kind(), "parameters" | "parameter_list")
            });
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
                if matches!(
                    cur.kind(),
                    "type_parameters"
                        | "type_parameter_list"
                        | "type_arguments"
                        | "type_argument_list"
                ) {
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
                        // Prefer a direct `identifier` child before any `=` default initializer
                        // (handles C# `out string res`, `ref int n`, `[FromQuery] string id = DEF`).
                        let direct_id = cur
                            .children()
                            .take_while(|c| node_text(*c).trim() != "=")
                            .filter(|c| c.kind() == "identifier")
                            .last()
                            .map(|c| node_text(c).trim().to_string());
                        let pn = direct_id.or_else(|| collect_identifiers_vec(cur).last().cloned());
                        if let Some(pn) = pn {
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
                        // Extract the exact Rust type annotation (`type` child of `parameter`)
                        // rather than the full `name: Type` text, so `headers: HeaderMap` yields
                        // type `"HeaderMap"` and `body: Bytes` yields type `"Bytes"`.
                        let pt = child_of_kind(cur, "type")
                            .map(|t| node_text(t).trim().to_string())
                            .unwrap_or_else(|| {
                                let raw = node_text(cur).trim();
                                // Fallback: split at first single `:` (not `::`)
                                let bytes = raw.as_bytes();
                                let mut i = 0usize;
                                while i < bytes.len() {
                                    if bytes[i] == b':' {
                                        if i + 1 < bytes.len() && bytes[i + 1] == b':' {
                                            i += 2;
                                            continue;
                                        }
                                        let rhs = raw[i + 1..].trim();
                                        if !rhs.is_empty() {
                                            return rhs.to_string();
                                        }
                                        break;
                                    }
                                    i += 1;
                                }
                                raw.to_string()
                            });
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
                                    matches!(
                                        n.kind(),
                                        "identifier"
                                            | "ident"
                                            | "keyword_self"
                                            | "keyword_raw"
                                            | "keyword_default"
                                            | "keyword_union"
                                    )
                                })
                            })
                        } else {
                            find_first(cur, |n| n.kind() == "pattern").and_then(|pat| {
                                find_first(pat, |n| {
                                    matches!(
                                        n.kind(),
                                        "identifier"
                                            | "ident"
                                            | "keyword_self"
                                            | "keyword_raw"
                                            | "keyword_default"
                                            | "keyword_union"
                                    )
                                })
                            })
                        }
                        .or_else(|| {
                            find_first(cur, |n| {
                                matches!(
                                    n.kind(),
                                    "identifier"
                                        | "ident"
                                        | "keyword_self"
                                        | "keyword_raw"
                                        | "keyword_default"
                                        | "keyword_union"
                                )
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
            // In PHP 7+, keywords (`require`, `include`, `match`, `list`, `default`, `clone`, etc.)
            // are legal method names (`public static function require(string $path)`). Extract the
            // token immediately following `keyword_function` (before `parameters` / `(`) so keyword
            // method names are never skipped in favor of the first parameter identifier!
            let mut saw_fn_kw = false;
            let mut name_opt: Option<String> = None;
            for ch in node.children() {
                let ck = ch.kind();
                if ck == "keyword_function" {
                    saw_fn_kw = true;
                    continue;
                }
                if !saw_fn_kw {
                    continue;
                }
                if matches!(ck, "parameters" | "punct_(" | "block") {
                    break;
                }
                let t = node_text(ch).trim();
                if !t.is_empty() && t != "&" && is_simple_ident(t) {
                    name_opt = Some(t.to_string());
                    break;
                }
            }
            let name = match name_opt {
                Some(n) => n,
                None => {
                    let name_node = find_first(node, |n| n.kind() == "identifier")?;
                    node_text(name_node).trim().to_string()
                }
            };
            let mut params = Vec::new();
            if let Some(pnode) = find_first(node, |n| n.kind() == "parameters") {
                let mut stack = vec![pnode];
                while let Some(cur) = stack.pop() {
                    if cur.kind() == "parameter" {
                        if let Some(vnode) = find_first(cur, |n| {
                            matches!(n.kind(), "parameter_variable" | "variable_name")
                        }) {
                            let pn = node_text(vnode).trim().trim_start_matches('$').to_string();
                            let full = node_text(cur).trim();
                            // Preserve raw type/modifier prefix before `$name` (including PHP 8
                            // `private`/`protected`/`public`/`readonly`, `?int`, `int|string`, etc.)
                            let pt = full
                                .split_once('$')
                                .map(|(prefix, _)| prefix.trim().trim_end_matches('&').trim())
                                .unwrap_or("")
                                .to_string();
                            params.push((pn, pt));
                        }
                        continue;
                    }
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
            if node.kind() == "constructor_definition" {
                let inner_ctor = child_of_kind(node, "constructor_definition").unwrap_or(node);
                let name_node = find_first(inner_ctor, |n| {
                    matches!(
                        n.kind(),
                        "type_identifier" | "identifier" | "ordinary_identifier"
                    )
                })?;
                let name = node_text(name_node).trim().to_string();
                let mut params = Vec::new();
                if let Some(plist) = find_first(inner_ctor, |n| n.kind() == "parameter_list") {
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
                let body = find_first(inner_ctor, |n| n.kind() == "compound_statement");
                return Some((name, params, body));
            }
            let decl = find_first(node, |n| n.kind() == "function_declarator").unwrap_or(node);
            let name_node = find_first(decl, |n| n.kind() == "declarator_name")
                .and_then(|dn| {
                    find_first(dn, |n| {
                        matches!(n.kind(), "identifier" | "ordinary_identifier")
                    })
                })
                .or_else(|| {
                    find_first(decl, |n| {
                        matches!(n.kind(), "identifier" | "ordinary_identifier")
                    })
                })?;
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
    extract_python_import_into(&mut file.imports, node);
}

fn extract_python_import_into(imports: &mut Vec<FileImport>, node: NodeRef<'_, '_>) {
    let raw = node_text(node).trim();
    let span = node_span(node);
    let push_unique = |imports: &mut Vec<FileImport>, item: FileImport| {
        if !imports.iter().any(|existing| {
            existing.module_path == item.module_path
                && existing.start_byte == item.start_byte
                && existing.end_byte == item.end_byte
        }) {
            imports.push(item);
        }
    };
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
            push_unique(
                imports,
                FileImport {
                    module_path,
                    imported_names,
                    is_wildcard,
                    start_byte: span.0,
                    end_byte: span.1,
                },
            );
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
            let mut imported_names = vec![(leaf.clone(), alias.clone())];
            if alias.is_none() && module_path != leaf {
                imported_names.push((module_path.clone(), None));
            }
            push_unique(
                imports,
                FileImport {
                    module_path,
                    imported_names,
                    is_wildcard: false,
                    start_byte: span.0,
                    end_byte: span.1,
                },
            );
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

/// Classifies a C/C++ `preproc_conditional` node (`#ifdef`, `#elif`, `#else`, `#endif`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum CPreprocDir {
    Open,
    OpenZero,
    Elif,
    Else,
    Endif,
}

#[derive(Clone, Copy)]
enum CPreprocItem<'t, 'g> {
    Dir(CPreprocDir),
    Stmt(NodeRef<'t, 'g>),
}
