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

use crate::{catalog, charset, mnet};

/// Sentinel injected into reconstructed sink templates wherever a dynamic/tainted value appears.
pub const TAINT_SENTINEL: &str = "__MAPLE_TAINT__";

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
    /// Basic block index in which `OP_CALL_SUMMARY` was emitted.
    pub block_idx: u16,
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
    file_global_vars: HashSet<String>,
    go_imports_math_rand: bool,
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
    let mut file_global_vars = HashSet::new();
    let mut go_imports_math_rand = false;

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
                    "translation_unit" | "external_declarations" | "declaration_list"
                )
            })
        {
            for ch in cur.children() {
                if matches!(ch.kind(), "init_declarator" | "init_declarator_list") {
                    for id in collect_identifiers_vec(ch) {
                        file_global_vars.insert(id);
                    }
                }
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

    FileLowerCtx {
        resource_properties,
        defined_fns,
        c_char_validators,
        c_freeing_fns,
        c_obj_macros,
        c_fn_macros,
        file_global_vars,
        go_imports_math_rand,
    }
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

/// Evaluates simple constant integer expressions in C/C++ (supporting `#define` macro expansion,
/// parenthesized subexpressions, and `+`, `-`, `*`, `/`, `<<`, `>>`, unary `-`/`+`) for array
/// bounds and allocation sizes.
fn eval_c_const_int_expr(fb: &FnBuilder<'_>, raw: &str) -> Option<i64> {
    let mut budget = 64u32;
    eval_c_const_int_expr_rec(fb, raw, 0, &mut budget)
}

fn eval_c_const_int_expr_rec(
    fb: &FnBuilder<'_>,
    raw: &str,
    depth: u32,
    budget: &mut u32,
) -> Option<i64> {
    if depth > 12 || *budget == 0 {
        return None;
    }
    *budget -= 1;
    let mut s = raw.trim();
    if s.is_empty() || s.len() > 256 || s.contains([';', '{', '}', '\n']) {
        return None;
    }
    // Strip outer balanced parentheses
    while s.starts_with('(') && s.ends_with(')') {
        let mut bal = 0i32;
        let mut wraps_all = true;
        for (i, ch) in s.char_indices() {
            match ch {
                '(' => bal += 1,
                ')' => {
                    bal -= 1;
                    if bal == 0 && i + 1 < s.len() {
                        wraps_all = false;
                        break;
                    }
                }
                _ => {}
            }
        }
        if wraps_all && bal == 0 {
            s = s[1..s.len() - 1].trim();
        } else {
            break;
        }
    }
    if let Some(n) = parse_int_or_bool_literal("integer", s) {
        return Some(n);
    }
    if is_simple_ident(s) {
        let norm = normalize_var_name(fb.language, s);
        if let Some(&v) = fb.var_ids.get(&norm)
            && let Some(&ci) = fb.var_const_int.get(&v)
        {
            return Some(ci);
        }
        if let Some(mac_val) = fb.file_ctx.c_obj_macros.get(s) {
            return eval_c_const_int_expr_rec(fb, mac_val, depth + 1, budget);
        }
        return None;
    }
    // Function-like 1-param macro call: `MACRO(arg)`
    if let Some(lp) = s.find('(')
        && s.ends_with(')')
        && is_simple_ident(s[..lp].trim())
    {
        let mname = s[..lp].trim();
        let arg_txt = s[lp + 1..s.len() - 1].trim();
        if let Some((param, body)) = fb.file_ctx.c_fn_macros.get(mname)
            && !arg_txt.contains(',')
        {
            let substituted = substitute_c_macro_ident(body, param, arg_txt);
            return eval_c_const_int_expr_rec(fb, &substituted, depth + 1, budget);
        }
    }

    // Split on lowest-precedence binary operators outside parentheses (right-to-left for left-assoc).
    // Never backtrack across failed operator splits: if the unique rightmost split is non-constant,
    // the entire expression is non-constant.
    for ops in [&["+", "-"][..], &["<<", ">>"][..], &["*", "/"][..]] {
        let mut bal = 0i32;
        let bytes = s.as_bytes();
        let mut i = bytes.len();
        while i > 0 {
            i -= 1;
            match bytes[i] {
                b')' => bal += 1,
                b'(' => bal -= 1,
                _ => {}
            }
            if bal != 0 || i == 0 || !s.is_char_boundary(i) {
                continue;
            }
            for &op in ops {
                let olen = op.len();
                if i + olen <= bytes.len()
                    && s.is_char_boundary(i + olen)
                    && &bytes[i..i + olen] == op.as_bytes()
                {
                    // Skip `->`, `++`, `--`, `+=`, `-=`, `*=`, `/=`
                    if olen == 1 && i + 1 < bytes.len() {
                        let next_b = bytes[i + 1];
                        if (op == "-" && (next_b == b'>' || next_b == b'-'))
                            || (op == "+" && next_b == b'+')
                            || next_b == b'='
                        {
                            continue;
                        }
                    }
                    // Skip unary sign immediately following another operator or `(`
                    let left = s[..i].trim();
                    let right = s[i + olen..].trim();
                    if left.is_empty()
                        || right.is_empty()
                        || left.ends_with([
                            '+', '-', '*', '/', '(', '<', '>', '&', '|', '^', '=', '!', '?', ':',
                            ',',
                        ])
                    {
                        continue;
                    }
                    // Avoid matching single `<`/`>` inside `<<`/`>>`
                    if olen == 1 && (op == "<" || op == ">") {
                        continue;
                    }
                    let lv = eval_c_const_int_expr_rec(fb, left, depth + 1, budget)?;
                    let rv = eval_c_const_int_expr_rec(fb, right, depth + 1, budget)?;
                    return match op {
                        "+" => lv.checked_add(rv),
                        "-" => lv.checked_sub(rv),
                        "*" => lv.checked_mul(rv),
                        "/" => (rv != 0).then(|| lv / rv),
                        "<<" => u32::try_from(rv).ok().and_then(|sh| lv.checked_shl(sh)),
                        ">>" => u32::try_from(rv).ok().and_then(|sh| lv.checked_shr(sh)),
                        _ => None,
                    };
                }
            }
        }
    }

    // Unary `+` / `-`
    if let Some(rest) = s.strip_prefix('-') {
        return eval_c_const_int_expr_rec(fb, rest, depth + 1, budget).and_then(i64::checked_neg);
    }
    if let Some(rest) = s.strip_prefix('+') {
        return eval_c_const_int_expr_rec(fb, rest, depth + 1, budget);
    }
    None
}

/// Replaces whole-identifier occurrences of `param` in `body` with `(arg)` for 1-param C macros.
fn substitute_c_macro_ident(body: &str, param: &str, arg: &str) -> String {
    let mut out = String::with_capacity(body.len() + arg.len() * 2);
    let bytes = body.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let tok = &body[start..i];
            if tok == param {
                out.push('(');
                out.push_str(arg);
                out.push(')');
            } else {
                out.push_str(tok);
            }
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    out
}

/// Extracts the allowed [`MapleCharSet128`] proven by a C `<ctype.h>` char-class validation loop
/// (e.g. `for (int i = 0; s[i]; i++) { if (!isalpha(s[i]) && !isdigit(s[i])) return 0; }`).
/// Returns `(target_string_ident, allowed_charset)` when the loop rejects any char outside the set.
fn extract_c_char_validation_loop_ident(
    body_node: NodeRef<'_, '_>,
) -> Option<(String, MapleCharSet128)> {
    // Walk top-level statements inside loop body looking for an early-exit `if (cond) { return/exit; }`
    let mut stack = vec![body_node];
    while let Some(cur) = stack.pop() {
        if is_if_node(cur) {
            let kids: Vec<_> = cur
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            let mut cond_opt = None;
            let mut then_opt = None;
            for ch in &kids {
                let t = node_text(*ch).trim();
                if matches!(t, "if" | "(" | ")") {
                    continue;
                }
                if cond_opt.is_none() {
                    cond_opt = Some(*ch);
                } else if then_opt.is_none() {
                    then_opt = Some(*ch);
                    break;
                }
            }
            if let (Some(cond_n), Some(then_n)) = (cond_opt, then_opt) {
                let then_txt = node_text(then_n);
                let is_early_exit = then_txt.contains("return")
                    || then_txt.contains("exit(")
                    || then_txt.contains("abort(");
                if is_early_exit && let Some(res) = parse_c_ctype_reject_cond(node_text(cond_n)) {
                    return Some(res);
                }
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    None
}

/// Parses a C rejection condition like `!isalpha(s[i]) && !isdigit(s[i]) && s[i] != '_'`
/// into `(base_str_var_name, allowed_charset)`.
fn parse_c_ctype_reject_cond(cond_text: &str) -> Option<(String, MapleCharSet128)> {
    let mut s = cond_text.trim();
    while s.starts_with('(') && s.ends_with(')') {
        s = s[1..s.len() - 1].trim();
    }
    if s.contains("||") {
        // Disjunction in a reject condition does NOT prove all clauses simultaneously hold.
        return None;
    }
    let mut target_ident: Option<String> = None;
    let mut allowed = MapleCharSet128::EMPTY;
    let mut clauses = 0usize;

    for raw_clause in s.split("&&") {
        let mut cl = raw_clause.trim();
        while cl.starts_with('(') && cl.ends_with(')') {
            cl = cl[1..cl.len() - 1].trim();
        }
        if cl.is_empty() {
            return None;
        }
        // Form 1: `!isalpha((unsigned char)s[i])` / `!isalnum(s[i])` / `!isdigit(*p)`
        if let Some(after_bang) = cl.strip_prefix('!') {
            let call = after_bang.trim();
            let lp = call.find('(')?;
            let rp = call.rfind(')')?;
            if rp <= lp {
                return None;
            }
            let fname = call[..lp].trim();
            let cs = match fname {
                "isalpha" => MapleCharSet128::alpha(),
                "isdigit" => MapleCharSet128::digits(),
                "isalnum" => MapleCharSet128::alnum(),
                "isxdigit" => MapleCharSet128::hex(),
                "islower" => MapleCharSet128::from_range(b'a', b'z'),
                "isupper" => MapleCharSet128::from_range(b'A', b'Z'),
                "isspace" => MapleCharSet128::whitespace(),
                _ => return None,
            };
            let arg = call[lp + 1..rp].trim();
            let base = extract_c_indexed_str_ident(arg)?;
            if let Some(ref prev) = target_ident {
                if prev != &base {
                    return None;
                }
            } else {
                target_ident = Some(base);
            }
            allowed = allowed.union(cs);
            clauses += 1;
            continue;
        }
        // Form 2: `s[i] != '_'` / `s[i] != '-'`
        if let Some((lhs, rhs)) = cl.split_once("!=") {
            let lhs = lhs.trim();
            let rhs = rhs.trim();
            let (var_part, lit_part) = if rhs.starts_with('\'') && rhs.ends_with('\'') {
                (lhs, rhs)
            } else if lhs.starts_with('\'') && lhs.ends_with('\'') {
                (rhs, lhs)
            } else {
                return None;
            };
            let base = extract_c_indexed_str_ident(var_part)?;
            let ch_bytes = charset::unescape_literal_bytes(&unquote_string(lit_part));
            if ch_bytes.len() != 1 || ch_bytes[0] >= 128 {
                return None;
            }
            if let Some(ref prev) = target_ident {
                if prev != &base {
                    return None;
                }
            } else {
                target_ident = Some(base);
            }
            allowed = allowed.with_byte(ch_bytes[0]);
            clauses += 1;
            continue;
        }
        return None;
    }

    if clauses > 0 && !allowed.is_empty() {
        Some((target_ident?, allowed))
    } else {
        None
    }
}

/// Extracts the base string identifier from a C char expression like `s[i]`, `(unsigned char)s[i]`,
/// `*p`, or `c`.
fn extract_c_indexed_str_ident(raw: &str) -> Option<String> {
    let mut s = raw.trim();
    // Strip leading C cast `(unsigned char)` / `(int)`
    while s.starts_with('(') {
        if let Some(rp) = s.find(')') {
            let inner = s[1..rp].trim();
            if inner.contains("char") || inner.contains("int") || inner.contains("unsigned") {
                s = s[rp + 1..].trim();
                continue;
            }
        }
        break;
    }
    s = s.trim_start_matches('*').trim();
    if let Some(lb) = s.find('[') {
        let base = s[..lb].trim();
        if is_simple_ident(base) {
            return Some(base.to_string());
        }
    }
    if is_simple_ident(s) {
        return Some(s.to_string());
    }
    None
}

/// Checks if a C validator function `int is_valid(const char *s)` validates `param_name` via a
/// `<ctype.h>` loop returning `0`/`false` on failure and `1`/`true` on success.
fn extract_c_validator_fn_charset(
    body: NodeRef<'_, '_>,
    param_name: &str,
) -> Option<MapleCharSet128> {
    let mut stack = vec![body];
    while let Some(cur) = stack.pop() {
        if is_loop_node(cur) {
            if let Some((target, cs)) = extract_c_char_validation_loop_ident(cur)
                && target == param_name
            {
                let body_txt = node_text(body);
                if (body_txt.contains("return 1") || body_txt.contains("return true"))
                    && (body_txt.contains("return 0") || body_txt.contains("return false"))
                {
                    return Some(cs);
                }
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    None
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

#[derive(Clone)]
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
    var_template_str: HashMap<u16, String>,
}

struct FnBuilder<'s> {
    source: &'s str,
    file_ctx: &'s FileLowerCtx<'s>,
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
    in_sizeof_or_addr: bool,
    decorators: Vec<String>,
    param_names: Vec<String>,
    param_vars: Vec<u16>,
    factory_returns: Vec<String>,
    local_imports: Vec<FileImport>,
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
    var_dict_entries: HashMap<u16, Vec<(String, u16)>>,
    var_regex_charset: HashMap<u16, MapleCharSet128>,
    var_allowlist_charset: HashMap<u16, MapleCharSet128>,
    var_map_membership: HashMap<u16, (u16, u16)>,
    var_err_validator: HashMap<u16, (u16, Option<u16>, u64)>,
    module_allowlists: HashMap<String, MapleCharSet128>,
    module_regexes: HashMap<String, MapleCharSet128>,
    pending_bash_redir_var: Option<u16>,
    derived_from: HashMap<u16, u16>,
    url_derived_vars: HashSet<u16>,
    path_vars: HashSet<u16>,
    xml_parser_vars: HashSet<u16>,
    /// Python `xml.sax.make_parser()` safe parser instances (cleared if external entities are enabled).
    safe_xml_parsers: HashSet<u16>,
    safe_deser_vars: HashSet<u16>,
    /// Constant-value allowlist maps/dicts/arrays whose every entry is a clean constant literal.
    const_value_maps: HashSet<u16>,
    /// Concrete class/type name produced by invoking a dynamically resolved class reference.
    var_resolved_type: HashMap<u16, String>,
    /// Proven non-negative upper bound `0 <= v <= ub` (e.g. C/C++ bitmask `idx & 7` -> `7`).
    var_nonneg_upper_bound: HashMap<u16, i64>,
    /// Cumulative ASCII bytes removed/escaped via chained `.replace(...)` calls.
    var_stripped_chars: HashMap<u16, MapleCharSet128>,
    /// Non-local `http://` URL / HTTP request variables (for CWE-319 cleartext credential transport).
    cleartext_http_vars: HashSet<u16>,
    /// Compiled regex variables with nested-quantifier / catastrophic backtracking patterns (CWE-1333).
    redos_regex_vars: HashSet<u16>,
    /// Dict/schema variables containing constraining validation keywords (`pattern`, `enum`, `type`, `format`).
    var_json_schema_constrained: HashSet<u16>,
    cookie_vars: HashSet<u16>,
    maybe_null_vars: HashSet<u16>,
    buffer_vars: HashSet<u16>,
    /// Fixed-size stack arrays in C/C++ (`char buf[N]`, `int arr[N]`) — non-null by construction.
    stack_array_vars: HashSet<u16>,
    /// Tracked constant buffer capacities `(cap_var, cap_val)` for C/C++ stack arrays and heap allocs.
    var_buf_cap: HashMap<u16, (u16, i64)>,
    /// Upper bound reached by C/C++ `for` loop induction vars (`i < M` -> `M - 1`, `i <= M` -> `M`).
    loop_var_max_const: HashMap<u16, i64>,
    /// Lower bound reached by C/C++ descending `for` loop induction vars (`i >= 0` -> `0`).
    loop_var_min_const: HashMap<u16, i64>,
    /// Local variables allocated via C/C++ `malloc`/`calloc`/`realloc`/`strdup`/`new` (CWE-401).
    heap_alloc_vars: HashSet<u16>,
    /// Pointer-typed local variables in C/C++ (for CWE-761 pointer arithmetic tracking).
    c_ptr_vars: HashSet<u16>,
    /// Unsigned integer / `size_t` variables in C/C++ (for CWE-835 and CWE-253).
    c_unsigned_vars: HashSet<u16>,
    /// Variables assigned from pointer-returning C functions (`malloc`, `fopen`, `getenv`, etc., for CWE-253).
    c_ptr_return_vars: HashSet<u16>,
    /// Uninitialized local C/C++ scalar/pointer variables (for CWE-457).
    c_uninit_vars: HashSet<u16>,
    /// Locally written property keys `(obj_var, key)` so local `setProperty` shadows `.properties` files.
    written_prop_keys: HashSet<(u16, String)>,
    /// Property objects that received at least one local `setProperty`/`set` call.
    written_prop_objs: HashSet<u16>,
    /// Dynamic Python callee names resolved from `globals()[name]` / `getattr(mod, name)`.
    var_dynamic_callee: HashMap<u16, String>,
    /// Constant executable path assigned to a Swift `Process` object (`proc.executableURL = ...`).
    var_exec_bin: HashMap<u16, String>,
    /// Implicit `this` receiver variable inside Kotlin `.apply { ... }` / `.run { ... }` / `with(x) { ... }`.
    apply_recv_var: Option<u16>,
    /// Maps an encoded/charset-narrowed variable back to its pre-encode variable so
    /// reversible decoders (`Base64.decodeBase64`, `URLDecoder.decode`, `html.unescape`)
    /// restore the exact original taint, `param_tag_bit`, and `MapleCharSet128`.
    encoded_vars: HashMap<u16, u16>,
    /// Suppresses eager path-constructor `OP_SINK` on `File(base, user)` / `Paths.get(base, user)`
    /// when immediately chained with `.canonicalFile` / `.canonicalPath` / `.normalize()` / `.toRealPath()`.
    suppress_eager_path_ctor_sink: bool,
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
    const_str_locs: Vec<(u32, usize, String)>,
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
        file_ctx: &'s FileLowerCtx<'s>,
    ) -> Self {
        Self {
            source,
            file_ctx,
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
            in_sizeof_or_addr: false,
            decorators,
            param_names: Vec::new(),
            param_vars: Vec::new(),
            factory_returns: Vec::new(),
            local_imports: Vec::new(),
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
            var_dict_entries: HashMap::new(),
            var_regex_charset: HashMap::new(),
            var_allowlist_charset: HashMap::new(),
            var_map_membership: HashMap::new(),
            var_err_validator: HashMap::new(),
            module_allowlists: HashMap::new(),
            module_regexes: HashMap::new(),
            pending_bash_redir_var: None,
            derived_from: HashMap::new(),
            url_derived_vars: HashSet::new(),
            path_vars: HashSet::new(),
            xml_parser_vars: HashSet::new(),
            safe_xml_parsers: HashSet::new(),
            safe_deser_vars: HashSet::new(),
            const_value_maps: HashSet::new(),
            var_resolved_type: HashMap::new(),
            var_nonneg_upper_bound: HashMap::new(),
            var_stripped_chars: HashMap::new(),
            cleartext_http_vars: HashSet::new(),
            redos_regex_vars: HashSet::new(),
            var_json_schema_constrained: HashSet::new(),
            cookie_vars: HashSet::new(),
            maybe_null_vars: HashSet::new(),
            buffer_vars: HashSet::new(),
            stack_array_vars: HashSet::new(),
            var_buf_cap: HashMap::new(),
            loop_var_max_const: HashMap::new(),
            loop_var_min_const: HashMap::new(),
            heap_alloc_vars: HashSet::new(),
            c_ptr_vars: HashSet::new(),
            c_unsigned_vars: HashSet::new(),
            c_ptr_return_vars: HashSet::new(),
            c_uninit_vars: HashSet::new(),
            written_prop_keys: HashSet::new(),
            written_prop_objs: HashSet::new(),
            var_dynamic_callee: HashMap::new(),
            var_exec_bin: HashMap::new(),
            apply_recv_var: None,
            encoded_vars: HashMap::new(),
            suppress_eager_path_ctor_sink: false,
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
            const_str_locs: Vec::new(),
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
        // Prevent cycles when walking the derivation chain (`child -> parent -> grandparent`)
        let mut cur = parent;
        for _ in 0..8 {
            if cur == child {
                return;
            }
            match self.derived_from.get(&cur) {
                Some(&next) => cur = next,
                None => break,
            }
        }
        self.derived_from.insert(child, parent);
    }

    fn root_parent_var(&self, var_id: u16) -> Option<u16> {
        let mut cur = *self.derived_from.get(&var_id)?;
        for _ in 0..8 {
            match self.derived_from.get(&cur) {
                Some(&next) if next != cur => cur = next,
                _ => break,
            }
        }
        Some(cur)
    }

    fn collect_ancestor_vars(&self, var_id: u16, extra_parent: Option<u16>) -> Vec<u16> {
        let mut out = Vec::new();
        let mut cur = var_id;
        for _ in 0..8 {
            if let Some(&p) = self.derived_from.get(&cur) {
                if p == var_id || out.contains(&p) {
                    break;
                }
                out.push(p);
                cur = p;
            } else {
                break;
            }
        }
        if let Some(ep) = extra_parent
            && ep != var_id
            && !out.contains(&ep)
        {
            out.push(ep);
        }
        out
    }

    fn snapshot_flow_state(&self) -> FlowSnapshot {
        FlowSnapshot {
            var_const_str: self.var_const_str.clone(),
            var_const_int: self.var_const_int.clone(),
            var_list_items: self.var_list_items.clone(),
            var_template_str: self.var_template_str.clone(),
        }
    }

    fn restore_flow_state(&mut self, snap: &FlowSnapshot) {
        self.var_const_str = snap.var_const_str.clone();
        self.var_const_int = snap.var_const_int.clone();
        self.var_list_items = snap.var_list_items.clone();
        self.var_template_str = snap.var_template_str.clone();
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
        let mut tpls = HashMap::new();
        for (k, va) in &a.var_template_str {
            if b.var_template_str.get(k) == Some(va) {
                tpls.insert(*k, va.clone());
            }
        }
        self.var_const_str = strs;
        self.var_const_int = ints;
        self.var_list_items = lists;
        self.var_template_str = tpls;
    }

    fn lookup_allowlist_charset(&self, raw_name: &str) -> Option<MapleCharSet128> {
        let norm = normalize_var_name(self.language, raw_name);
        self.var_ids
            .get(&norm)
            .and_then(|v| self.var_allowlist_charset.get(v).copied())
            .or_else(|| self.module_allowlists.get(&norm).copied())
    }

    fn lookup_regex_charset(&self, raw_name: &str) -> Option<MapleCharSet128> {
        let norm = normalize_var_name(self.language, raw_name);
        self.var_ids
            .get(&norm)
            .and_then(|v| self.var_regex_charset.get(v).copied())
            .or_else(|| self.module_regexes.get(&norm).copied())
    }

    fn collect_named_allowlists(&self) -> HashMap<String, MapleCharSet128> {
        let mut out = self.module_allowlists.clone();
        for (name, &vid) in &self.var_ids {
            if let Some(&cs) = self.var_allowlist_charset.get(&vid) {
                out.insert(name.clone(), cs);
            }
        }
        out
    }

    fn collect_named_regexes(&self) -> HashMap<String, MapleCharSet128> {
        let mut out = self.module_regexes.clone();
        for (name, &vid) in &self.var_ids {
            if let Some(&cs) = self.var_regex_charset.get(&vid) {
                out.insert(name.clone(), cs);
            }
        }
        out
    }

    fn collect_bash_tainted_vars(&self) -> HashMap<String, u64> {
        let mut out = HashMap::new();
        for (name, &vid) in &self.var_ids {
            if let Some(&sm) = self.var_source_mask.get(&vid)
                && sm != 0
            {
                out.insert(name.clone(), sm);
            }
        }
        out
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
        let (blk, local_idx) = self.emit(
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
        self.const_str_locs
            .push((blk, local_idx, truncate_utf8_bytes(val, 1024).to_string()));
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
        if let Some(entries) = self.var_dict_entries.get(&src).cloned() {
            self.var_dict_entries.insert(dst, entries);
        } else {
            self.var_dict_entries.remove(&dst);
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
        if let Some(&mm) = self.var_map_membership.get(&src) {
            self.var_map_membership.insert(dst, mm);
        } else {
            self.var_map_membership.remove(&dst);
        }
        if let Some(&ev) = self.var_err_validator.get(&src) {
            self.var_err_validator.insert(dst, ev);
        } else {
            self.var_err_validator.remove(&dst);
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
        if self.safe_xml_parsers.contains(&src) {
            self.safe_xml_parsers.insert(dst);
        } else {
            self.safe_xml_parsers.remove(&dst);
        }
        if self.safe_deser_vars.contains(&src) {
            self.safe_deser_vars.insert(dst);
        } else {
            self.safe_deser_vars.remove(&dst);
        }
        if self.const_value_maps.contains(&src) {
            self.const_value_maps.insert(dst);
        } else {
            self.const_value_maps.remove(&dst);
        }
        if let Some(rty) = self.var_resolved_type.get(&src).cloned() {
            self.var_resolved_type.insert(dst, rty);
        } else {
            self.var_resolved_type.remove(&dst);
        }
        if let Some(&ub) = self.var_nonneg_upper_bound.get(&src) {
            self.var_nonneg_upper_bound.insert(dst, ub);
        } else {
            self.var_nonneg_upper_bound.remove(&dst);
        }
        if let Some(&sc) = self.var_stripped_chars.get(&src) {
            self.var_stripped_chars.insert(dst, sc);
        } else {
            self.var_stripped_chars.remove(&dst);
        }
        if self.cleartext_http_vars.contains(&src) {
            self.cleartext_http_vars.insert(dst);
        } else {
            self.cleartext_http_vars.remove(&dst);
        }
        if self.redos_regex_vars.contains(&src) {
            self.redos_regex_vars.insert(dst);
        } else {
            self.redos_regex_vars.remove(&dst);
        }
        if self.var_json_schema_constrained.contains(&src) {
            self.var_json_schema_constrained.insert(dst);
        } else {
            self.var_json_schema_constrained.remove(&dst);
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
        if self.stack_array_vars.contains(&src) {
            self.stack_array_vars.insert(dst);
        } else {
            self.stack_array_vars.remove(&dst);
        }
        if let Some(&cap) = self.var_buf_cap.get(&src) {
            self.var_buf_cap.insert(dst, cap);
        } else {
            self.var_buf_cap.remove(&dst);
        }
        if let Some(bin) = self.var_exec_bin.get(&src).cloned() {
            self.var_exec_bin.insert(dst, bin);
        } else {
            self.var_exec_bin.remove(&dst);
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
        if let Some(&orig) = self.encoded_vars.get(&src) {
            self.encoded_vars.insert(dst, orig);
        } else {
            self.encoded_vars.remove(&dst);
        }
        if let Some(dc) = self.var_dynamic_callee.get(&src).cloned() {
            self.var_dynamic_callee.insert(dst, dc);
        } else {
            self.var_dynamic_callee.remove(&dst);
        }
        if self.c_ptr_return_vars.contains(&src) {
            self.c_ptr_return_vars.insert(dst);
        } else {
            self.c_ptr_return_vars.remove(&dst);
        }
        if self.c_unsigned_vars.contains(&src) {
            self.c_unsigned_vars.insert(dst);
        }
        if self.c_ptr_vars.contains(&src) {
            self.c_ptr_vars.insert(dst);
        }
        if self.heap_alloc_vars.contains(&src) {
            self.heap_alloc_vars.insert(dst);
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
            let norm_ty_opt = extract_param_type_name(&norm, ptype);
            if let Some(ref clean_ty) = norm_ty_opt {
                self.var_types.insert(norm.clone(), clean_ty.clone());
            }
            let is_trusted_infra_param = is_trusted_infra_param_type(&norm, ptype);
            let is_exception_param = norm_ty_opt.as_deref().is_some_and(|t| {
                let tl = t.to_ascii_lowercase();
                matches!(
                    tl.as_str(),
                    "exception" | "throwable" | "error" | "nserror" | "localizederror"
                ) || tl.ends_with("exception")
                    || tl.ends_with("throwable")
                    || tl.ends_with("error")
            });
            let v = self.get_or_alloc_var(&norm);
            self.param_vars.push(v);
            let cur_p = p_idx;
            p_idx = p_idx.saturating_add(1);
            if (cur_p as usize) < MAPLE_MAX_PARAMS {
                self.var_param_origin.insert(v, cur_p);
            }
            let tag_bit = param_tag_bit(cur_p);
            let mut mask = if is_trusted_infra_param {
                0
            } else if self.is_entrypoint {
                let entry_taint = catalog::entrypoint_param_taint(
                    self.language,
                    &self.name,
                    &norm,
                    ptype,
                    has_route_decorator,
                );
                if entry_taint != 0 {
                    let oob_bit = if matches!(self.language, "c" | "cpp")
                        && (entry_taint & maple_abi::ALL_SOURCE_BITS) != 0
                    {
                        HAZ_MEM_OOB
                    } else {
                        0
                    };
                    tag_bit | entry_taint | oob_bit
                } else if tag_bit != 0 {
                    // Seed non-source params on entrypoint-signature helpers (e.g.,
                    // `doSomething(HttpServletRequest req, String param)`) with symbolic
                    // hazard bits (without `ALL_SOURCE_BITS`) so Pass 1 computes exact
                    // inter-procedural summaries while Pass 3 never false-positives!
                    ALL_INJECTION_HAZ | tag_bit
                } else {
                    0
                }
            } else if is_c_or_cpp(self.language) && norm == "argv" {
                tag_bit | maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ | HAZ_MEM_OOB
            } else if tag_bit != 0 {
                // Non-entrypoint helper params carry symbolic hazards + param tag bit (without
                // `ALL_SOURCE_BITS`) so Pass 1 extracts non-zero `param_to_ret` / `param_to_sink` /
                // `param_to_receiver` summaries while Pass 3 distinguishes true attacker-sourced hits.
                ALL_INJECTION_HAZ | tag_bit
            } else {
                0
            };
            if is_exception_param {
                // Caught exceptions / error objects are not attacker-controlled log-injection channels.
                mask &= !HAZ_LOGI;
            }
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
            // Kotlin / Swift typed primitive/UUID parameter narrowing: numeric, boolean, and UUID
            // types can only hold `[0-9a-fA-F\-.\+]` and cannot carry injection metacharacters!
            if matches!(self.language, "kotlin" | "swift")
                && let Some(ref clean_ty) = norm_ty_opt
            {
                let base_ty = clean_ty.trim_end_matches(['?', '!']);
                let narrow_cs = match base_ty {
                    "Int" | "Long" | "Short" | "Byte" | "Double" | "Float" | "Boolean" | "Bool"
                    | "UInt" | "Int8" | "Int16" | "Int32" | "Int64" | "UInt8" | "UInt16"
                    | "UInt32" | "UInt64" | "Number" | "BigInteger" | "BigDecimal" => {
                        Some(MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.eE")))
                    }
                    "UUID" => Some(MapleCharSet128::hex().union(MapleCharSet128::from_bytes(b"-"))),
                    _ => None,
                };
                if let Some(cs) = narrow_cs {
                    let mask_idx = self.intern_charset_mask(cs);
                    self.emit(
                        MapleInst {
                            op: OP_CHARSET_GUARD,
                            aux: 0,
                            dst: 0,
                            src1: v,
                            src2: 0,
                            imm: mask_idx,
                        },
                        self.fn_span,
                    );
                    self.emit(
                        MapleInst {
                            op: OP_GUARD_SANITIZE,
                            aux: 0,
                            dst: v,
                            src1: v,
                            src2: 0,
                            imm: ALL_INJECTION_HAZ,
                        },
                        self.fn_span,
                    );
                }
            }
            if !is_trusted_infra_param && catalog::is_request_handle_param(&norm, ptype) {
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
                self.call_sites[cs_idx].block_idx = blk as u16;
            }
        }
        for (cs_idx, blk, local_off) in self.speculative_sink_locs {
            if let Some(&base) = block_offsets.get(blk as usize)
                && let Some(cs) = self.call_sites.get_mut(cs_idx)
            {
                cs.speculative_sink_insts.push((base + local_off) as u32);
            }
        }
        let mut const_strs = Vec::with_capacity(self.const_str_locs.len());
        for (blk, local_off, lit) in self.const_str_locs {
            if let Some(&base) = block_offsets.get(blk as usize) {
                const_strs.push(((base + local_off) as u32, lit));
            }
        }
        const_strs.sort_by_key(|(idx, _)| *idx);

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
            param_vars: self.param_vars,
            num_params,
            num_vars,
            is_entrypoint: self.is_entrypoint,
            has_body: self.has_body,
            factory_returns: self.factory_returns,
            decorators: self.decorators,
            blocks: self.blocks,
            insts,
            inst_spans,
            const_strs,
            sink_templates: self.sink_templates,
            call_sites: self.call_sites,
            charset_masks: self.charset_masks,
        };
        (func, self.nested_functions, self.direct_findings)
    }
}

/// Emits unified Maple-3D guard instructions (`OP_GUARD_SANITIZE`, `OP_CHARSET_GUARD` with
/// optional derived-variable back-propagation across the full ancestor chain, and `OP_TYPESTATE(TS_OP_CLEAR)`).
fn emit_guard_spec(fb: &mut FnBuilder<'_>, g: &GuardSpec, span: (u32, u32)) {
    let ancestors = fb.collect_ancestor_vars(g.var_id, g.parent_var);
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
        for &pvar in &ancestors {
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
        if let Some(&first_anc) = ancestors.first() {
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_GUARD,
                    aux: 1,
                    dst: first_anc,
                    src1: g.var_id,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
            for &extra_anc in &ancestors[1..] {
                fb.emit(
                    MapleInst {
                        op: OP_CHARSET_GUARD,
                        aux: 0,
                        dst: 0,
                        src1: extra_anc,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
            }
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
// C / C++ Systems Memory-Safety Helpers (ABI v3 Typestate + OP_INT_CHECK)
// -----------------------------------------------------------------------------

#[inline]
fn is_c_or_cpp(lang: &str) -> bool {
    matches!(lang, "c" | "cpp")
}

#[inline]
fn c_augment_source_mask(lang: &str, mask: u64) -> u64 {
    if is_c_or_cpp(lang) && (mask & maple_abi::ALL_SOURCE_BITS) != 0 {
        mask | HAZ_MEM_OOB
    } else {
        mask
    }
}

/// Emits C/C++ pointer dereference checks:
/// - `rule_id = 22` (`TS_MAYBE_NULL`) when `check_null` is true and `ptr_var` is not a fixed stack array.
/// - `rule_id = 23` (`TS_FREED`) unconditionally to catch intra- and inter-procedural Use-After-Free.
fn emit_c_deref_checks(fb: &mut FnBuilder<'_>, ptr_var: u16, check_null: bool, span: (u32, u32)) {
    if !is_c_or_cpp(fb.language) {
        return;
    }
    if check_null && !fb.stack_array_vars.contains(&ptr_var) {
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CHECK,
                dst: 22,
                src1: ptr_var,
                src2: 0,
                imm: TS_MAYBE_NULL,
            },
            span,
        );
    }
    fb.emit(
        MapleInst {
            op: OP_TYPESTATE,
            aux: TS_OP_CHECK,
            dst: 23,
            src1: ptr_var,
            src2: 0,
            imm: TS_FREED,
        },
        span,
    );
}

/// Emits C/C++ deallocation checks & transitions (`free`, `std::free`, `delete`, `delete[]`):
/// 1. Check `TS_PTR_OFFSET` (`rule_id = 30`, CWE-761 Free of Offset Pointer)
/// 2. Check `TS_FREED` (`rule_id = 24`, CWE-415 Double-Free)
/// 3. Set `TS_FREED` (propagated inter-procedurally via ABI v3 `param_typestate_out`)
/// 4. Clear `TS_MAYBE_NULL | TS_ALLOCATED | TS_PTR_OFFSET`
fn emit_c_free(fb: &mut FnBuilder<'_>, ptr_var: u16, span: (u32, u32)) {
    if !is_c_or_cpp(fb.language) {
        return;
    }
    fb.emit(
        MapleInst {
            op: OP_TYPESTATE,
            aux: TS_OP_CHECK,
            dst: 30,
            src1: ptr_var,
            src2: 0,
            imm: TS_PTR_OFFSET,
        },
        span,
    );
    fb.emit(
        MapleInst {
            op: OP_TYPESTATE,
            aux: TS_OP_CHECK,
            dst: 24,
            src1: ptr_var,
            src2: 0,
            imm: TS_FREED,
        },
        span,
    );
    fb.emit(
        MapleInst {
            op: OP_TYPESTATE,
            aux: TS_OP_SET,
            dst: ptr_var,
            src1: 0,
            src2: 0,
            imm: TS_FREED,
        },
        span,
    );
    fb.emit(
        MapleInst {
            op: OP_TYPESTATE,
            aux: TS_OP_CLEAR,
            dst: ptr_var,
            src1: 0,
            src2: 0,
            imm: TS_MAYBE_NULL | TS_ALLOCATED | TS_PTR_OFFSET,
        },
        span,
    );
}

/// Emits hardware `OP_INT_CHECK(INT_CHECK_IN_BOUNDS)` for C/C++ array subscript accesses
/// (`rule_id = 26` for writes, `rule_id = 27` for reads), including ascending and descending
/// off-by-one `for` loop bounds.
fn emit_c_subscript_bounds_check(
    fb: &mut FnBuilder<'_>,
    obj_var: u16,
    idx_var: u16,
    is_write: bool,
    span: (u32, u32),
) {
    if !is_c_or_cpp(fb.language) {
        return;
    }
    let Some(&(cap_var, cap)) = fb.var_buf_cap.get(&obj_var) else {
        return;
    };
    if let Some(&ub) = fb.var_nonneg_upper_bound.get(&idx_var)
        && ub >= 0
        && ub < cap
    {
        // Mathematically proven `0 <= idx_var <= ub < cap` (e.g., `atoi(data) & 7` on `arr[8]`):
        // clear `HAZ_MEM_OOB` and skip OOB check!
        fb.emit(
            MapleInst {
                op: OP_GUARD_SANITIZE,
                aux: 0,
                dst: idx_var,
                src1: idx_var,
                src2: 0,
                imm: HAZ_MEM_OOB,
            },
            span,
        );
        return;
    }
    let rule_id: u16 = if is_write { 26 } else { 27 };
    fb.emit(
        MapleInst {
            op: OP_INT_CHECK,
            aux: INT_CHECK_IN_BOUNDS,
            dst: rule_id,
            src1: idx_var,
            src2: cap_var,
            imm: HAZ_MEM_OOB,
        },
        span,
    );
    if let Some(&max_val) = fb.loop_var_max_const.get(&idx_var) {
        let max_var = fb.emit_const_int(max_val, span);
        fb.emit(
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_IN_BOUNDS,
                dst: rule_id,
                src1: max_var,
                src2: cap_var,
                imm: HAZ_MEM_OOB,
            },
            span,
        );
    }
    if let Some(&min_val) = fb.loop_var_min_const.get(&idx_var)
        && min_val < 0
    {
        let min_var = fb.emit_const_int(min_val, span);
        fb.emit(
            MapleInst {
                op: OP_INT_CHECK,
                aux: INT_CHECK_IN_BOUNDS,
                dst: rule_id,
                src1: min_var,
                src2: cap_var,
                imm: HAZ_MEM_OOB,
            },
            span,
        );
    }
}

/// Evaluates `sizeof(buf)` and `sizeof(arr) / sizeof(arr[0])` (or `sizeof(arr) / sizeof(T)`)
/// to `buf`'s tracked constant element/byte capacity when `buf` is a tracked fixed buffer.
fn try_eval_c_sizeof_buf_cap(fb: &FnBuilder<'_>, node: NodeRef<'_, '_>) -> Option<i64> {
    if !is_c_or_cpp(fb.language) {
        return None;
    }
    let raw = node_text(node).trim();
    // Handle `sizeof(arr) / sizeof(arr[0])` or `sizeof(arr) / sizeof(int)`
    let lhs_part = if let Some((l, r)) = raw.split_once('/') {
        if r.trim().starts_with("sizeof") {
            l.trim()
        } else {
            raw
        }
    } else {
        raw
    };
    let rest = lhs_part.strip_prefix("sizeof")?.trim();
    let inner = rest
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
        .unwrap_or(rest)
        .trim();
    if is_simple_ident(inner) {
        let norm = normalize_var_name(fb.language, inner);
        if let Some(&vid) = fb.var_ids.get(&norm)
            && let Some(&(_, cap)) = fb.var_buf_cap.get(&vid)
        {
            return Some(cap);
        }
    }
    None
}

/// Registers a fixed C/C++ stack array declarator (`char buf[N]`, `int arr[2 * 10000 + 3]`,
/// `char buf[] = "lit"`) into `fb.stack_array_vars` and `fb.var_buf_cap`, clearing `TS_MAYBE_NULL | TS_FREED`.
fn try_register_c_stack_array(
    fb: &mut FnBuilder<'_>,
    decl_node: NodeRef<'_, '_>,
    init_node: Option<NodeRef<'_, '_>>,
    span: (u32, u32),
) -> Option<u16> {
    if !is_c_or_cpp(fb.language) {
        return None;
    }
    let decl_txt = node_text(decl_node).trim();
    let lb = decl_txt.find('[')?;
    let rb = decl_txt[lb + 1..].find(']').map(|off| lb + 1 + off)?;
    if decl_txt[..lb].contains('(') {
        return None;
    }
    let id_node = find_first(decl_node, is_ident_node)?;
    let arr_name = node_text(id_node).trim();
    if !is_simple_ident(arr_name) {
        return None;
    }
    let size_txt = decl_txt[lb + 1..rb].trim();
    let cap_opt = if !size_txt.is_empty() {
        eval_c_const_int_expr(fb, size_txt)
    } else if let Some(init) = init_node {
        let init_t = node_text(init).trim();
        if is_quoted_string_literal_text(init_t) {
            Some((unquote_string(init_t).len() + 1) as i64)
        } else if init_t.starts_with('{') && init_t.ends_with('}') {
            let inner = init_t[1..init_t.len() - 1].trim();
            if inner.is_empty() {
                None
            } else {
                Some(split_top_level_commas(inner).len() as i64)
            }
        } else {
            None
        }
    } else {
        None
    };

    let arr_var = fb.get_or_alloc_var(arr_name);
    fb.stack_array_vars.insert(arr_var);
    fb.maybe_null_vars.remove(&arr_var);
    fb.c_uninit_vars.remove(&arr_var);
    fb.emit(
        MapleInst {
            op: OP_TYPESTATE,
            aux: TS_OP_CLEAR,
            dst: arr_var,
            src1: 0,
            src2: 0,
            imm: TS_MAYBE_NULL | TS_FREED,
        },
        span,
    );
    fb.emit(
        MapleInst {
            op: OP_TYPESTATE,
            aux: TS_OP_SET,
            dst: arr_var,
            src1: 0,
            src2: 0,
            imm: TS_FIXED_BUF,
        },
        span,
    );
    if let Some(cap) = cap_opt
        && cap > 0
    {
        let cap_var = fb.emit_const_int(cap, span);
        fb.var_buf_cap.insert(arr_var, (cap_var, cap));
    }
    Some(arr_var)
}

/// Extracts constant element/byte capacity from a C/C++ allocation size argument
/// (`malloc(N)`, `malloc(N * sizeof(T))`, `malloc(sizeof(T) * N)`).
fn extract_c_alloc_cap(fb: &FnBuilder<'_>, arg_node: NodeRef<'_, '_>, arg_var: u16) -> Option<i64> {
    if let Some(&v) = fb.var_const_int.get(&arg_var)
        && v > 0
    {
        return Some(v);
    }
    if let Some(v) = eval_c_const_int_expr(fb, node_text(arg_node))
        && v > 0
    {
        return Some(v);
    }
    let unwrapped = unwrap_transparent_expr(arg_node);
    let kids: Vec<_> = unwrapped
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    if kids.len() == 3 && node_text(kids[1]).trim() == "*" {
        let lt = node_text(kids[0]).trim();
        let rt = node_text(kids[2]).trim();
        if rt.starts_with("sizeof") {
            return resolve_const_int_node(fb, kids[0])
                .or_else(|| eval_c_const_int_expr(fb, lt))
                .filter(|&v| v > 0);
        }
        if lt.starts_with("sizeof") {
            return resolve_const_int_node(fb, kids[2])
                .or_else(|| eval_c_const_int_expr(fb, rt))
                .filter(|&v| v > 0);
        }
    }
    None
}

/// Extracts `(induction_var, max_reached_const)` for C/C++ ascending `for` loops of the form
/// `for (int i = 0; i < M; i++)` (`max = M - 1`) or `for (int i = 0; i <= M; i++)` (`max = M`).
fn extract_c_for_loop_max_bound(
    fb: &FnBuilder<'_>,
    init_node: Option<NodeRef<'_, '_>>,
    cond_node: Option<NodeRef<'_, '_>>,
    update_node: Option<NodeRef<'_, '_>>,
) -> Option<(u16, i64)> {
    if !is_c_or_cpp(fb.language) {
        return None;
    }
    let cond = unwrap_transparent_expr(cond_node?);
    let kids: Vec<_> = cond
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    if kids.len() != 3 {
        return None;
    }
    let op = node_text(kids[1]).trim();
    let (var_node, bound_node, is_strict) = match op {
        "<" => (kids[0], kids[2], true),
        "<=" => (kids[0], kids[2], false),
        ">" => (kids[2], kids[0], true),
        ">=" => (kids[2], kids[0], false),
        _ => return None,
    };
    let var_name = node_text(var_node).trim();
    if !is_simple_ident(var_name) {
        return None;
    }
    let norm = normalize_var_name(fb.language, var_name);
    let &i_var = fb.var_ids.get(&norm)?;

    // Verify induction variable starts at a known non-negative integer
    let init_ok = fb.var_const_int.get(&i_var).is_some_and(|&v| v >= 0)
        || init_node.is_some_and(|n| {
            node_text(n)
                .rsplit_once('=')
                .and_then(|(_, rhs)| eval_c_const_int_expr(fb, rhs.trim().trim_end_matches(';')))
                .is_some_and(|v| v >= 0)
        });
    if !init_ok {
        return None;
    }

    // Verify update increments `i` by +1 (`i++`, `++i`, `i += 1`, `i = i + 1`)
    let upd_compact: String = node_text(update_node?)
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect();
    let is_inc = upd_compact == format!("{var_name}++")
        || upd_compact == format!("++{var_name}")
        || upd_compact == format!("{var_name}+=1")
        || upd_compact == format!("{var_name}={var_name}+1")
        || upd_compact == format!("{var_name}=1+{var_name}");
    if !is_inc {
        return None;
    }

    let bound_val = resolve_const_int_node(fb, bound_node)
        .or_else(|| try_eval_c_sizeof_buf_cap(fb, bound_node))
        .or_else(|| eval_c_const_int_expr(fb, node_text(bound_node)))?;
    let max_val = if is_strict {
        bound_val.checked_sub(1)?
    } else {
        bound_val
    };
    (max_val >= 0).then_some((i_var, max_val))
}

/// Extracts `(induction_var, min_reached_const, opt_max_const)` for C/C++ descending `for` loops
/// such as `for (int i = len - 1; i >= 0; --i)` (`min = 0`) or `for (int i = n; i > 0; i--)` (`min = 1`).
fn extract_c_for_loop_desc_min_bound(
    fb: &FnBuilder<'_>,
    cond_node: Option<NodeRef<'_, '_>>,
    update_node: Option<NodeRef<'_, '_>>,
) -> Option<(u16, i64, Option<i64>)> {
    if !is_c_or_cpp(fb.language) {
        return None;
    }
    let cond = unwrap_transparent_expr(cond_node?);
    let kids: Vec<_> = cond
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    if kids.len() != 3 {
        return None;
    }
    let op = node_text(kids[1]).trim();
    let (var_node, bound_node, is_strict) = match op {
        ">=" => (kids[0], kids[2], false),
        ">" => (kids[0], kids[2], true),
        "<=" => (kids[2], kids[0], false),
        "<" => (kids[2], kids[0], true),
        _ => return None,
    };
    let var_name = node_text(var_node).trim();
    if !is_simple_ident(var_name) {
        return None;
    }
    let norm = normalize_var_name(fb.language, var_name);
    let &i_var = fb.var_ids.get(&norm)?;

    let upd_compact: String = node_text(update_node?)
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect();
    let is_dec = upd_compact == format!("{var_name}--")
        || upd_compact == format!("--{var_name}")
        || upd_compact == format!("{var_name}-=1")
        || upd_compact == format!("{var_name}={var_name}-1");
    if !is_dec {
        return None;
    }

    let bound_val = resolve_const_int_node(fb, bound_node)
        .or_else(|| eval_c_const_int_expr(fb, node_text(bound_node)))?;
    let min_val = if is_strict {
        bound_val.checked_add(1)?
    } else {
        bound_val
    };
    let opt_max = fb
        .var_const_int
        .get(&i_var)
        .copied()
        .filter(|&v| v >= min_val);
    Some((i_var, min_val, opt_max))
}

/// Returns 0-based destination-argument offsets (relative to the first arg after the format string)
/// for every unbounded `%s` or `%[...]` conversion specifier in a C `scanf`/`fscanf`/`sscanf` format.
fn find_unbounded_scanf_s_arg_offsets(fmt: &str) -> Vec<usize> {
    let bytes = fmt.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut arg_off = 0usize;
    while i < bytes.len() {
        if bytes[i] != b'%' {
            i += 1;
            continue;
        }
        i += 1;
        if i >= bytes.len() {
            break;
        }
        if bytes[i] == b'%' {
            i += 1;
            continue;
        }
        let mut suppressed = false;
        if bytes[i] == b'*' {
            suppressed = true;
            i += 1;
        }
        let mut has_width = false;
        while i < bytes.len() && bytes[i].is_ascii_digit() {
            has_width = true;
            i += 1;
        }
        // Optional POSIX length modifiers (`hh`, `h`, `l`, `ll`, `j`, `z`, `t`, `L`, `m`)
        while i < bytes.len() && matches!(bytes[i], b'h' | b'l' | b'j' | b'z' | b't' | b'L') {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }
        let spec = bytes[i];
        i += 1;
        if spec == b'[' {
            // Skip scanset up to closing `]`
            if i < bytes.len() && bytes[i] == b'^' {
                i += 1;
            }
            if i < bytes.len() && bytes[i] == b']' {
                i += 1;
            }
            while i < bytes.len() && bytes[i] != b']' {
                i += 1;
            }
            if i < bytes.len() {
                i += 1;
            }
        }
        if !suppressed {
            if matches!(spec, b's' | b'[') && !has_width {
                out.push(arg_off);
            }
            arg_off += 1;
        }
    }
    out
}

/// Clears `TS_FREED | TS_MAYBE_NULL | TS_ALLOCATED` and `c_uninit_vars` on any variable whose
/// address `&x` is passed as an argument to a C/C++ call (`swap(&a, &b)`, `strtol(s, &end, 10)`,
/// `asprintf(&buf, ...)`, `scanf("%d", &n)`), since the callee can reassign/initialize `x`.
fn apply_c_addr_of_arg_clears(fb: &mut FnBuilder<'_>, arg_texts: &[String], span: (u32, u32)) {
    if !is_c_or_cpp(fb.language) {
        return;
    }
    for atxt in arg_texts {
        let t = atxt.trim();
        if t.starts_with('&')
            && let Some(xname) = extract_out_param_var(t)
        {
            let norm = normalize_var_name(fb.language, &xname);
            if let Some(&x_var) = fb.var_ids.get(&norm) {
                fb.c_uninit_vars.remove(&x_var);
                fb.maybe_null_vars.remove(&x_var);
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst: x_var,
                        src1: 0,
                        src2: 0,
                        imm: TS_FREED | TS_MAYBE_NULL | TS_ALLOCATED,
                    },
                    span,
                );
            }
        }
    }
}

/// Parses C `printf`/`sprintf`/`snprintf` conversion specifiers in order, returning `true` for
/// numeric/hex/float/pointer specifiers (`%d`, `%ld`, `%u`, `%x`, `%X`, `%o`, `%f`, `%g`, `%p`)
/// and `false` for string/char specifiers (`%s`, `%c`).
fn parse_c_printf_specifiers(fmt: &str) -> Vec<bool> {
    let bytes = fmt.as_bytes();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] != b'%' {
            i += 1;
            continue;
        }
        i += 1;
        if i >= bytes.len() {
            break;
        }
        if bytes[i] == b'%' {
            i += 1;
            continue;
        }
        // Flags: `-`, `+`, ` `, `#`, `0`
        while i < bytes.len() && matches!(bytes[i], b'-' | b'+' | b' ' | b'#' | b'0') {
            i += 1;
        }
        // Optional width (including `*` dynamic width)
        if i < bytes.len() && bytes[i] == b'*' {
            out.push(true);
            i += 1;
        } else {
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
        }
        // Optional precision (including `.*`)
        if i < bytes.len() && bytes[i] == b'.' {
            i += 1;
            if i < bytes.len() && bytes[i] == b'*' {
                out.push(true);
                i += 1;
            } else {
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
            }
        }
        // Length modifiers: `h`, `l`, `j`, `z`, `t`, `L`
        while i < bytes.len() && matches!(bytes[i], b'h' | b'l' | b'j' | b'z' | b't' | b'L') {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }
        let spec = bytes[i];
        i += 1;
        let is_numeric = matches!(
            spec,
            b'd' | b'i'
                | b'u'
                | b'o'
                | b'x'
                | b'X'
                | b'f'
                | b'F'
                | b'e'
                | b'E'
                | b'g'
                | b'G'
                | b'a'
                | b'A'
                | b'p'
        );
        out.push(is_numeric);
    }
    out
}

/// High-precision C/C++ CWE-674 Uncontrolled Recursion check (`rule_id = 33`):
/// fires ONLY when a direct self-recursive function either:
/// 1. Has NO base-case branch (`if`/`switch`/ternary/short-circuit) guarding the self-call
///    (unconditional infinite self-recursion), OR
/// 2. Recurses with an argument that does not progress toward a base case (e.g. `f(n)` unchanged,
///    or `if (n > 0) f(n + 1)` moving away from zero).
///
/// Strictly zero-FP on standard factorial/fib/DFS/tree traversal with base cases like
/// `if (n <= 1) return 1;` / `if (n == 0) return 1;` / `if (!node) return;`.
fn check_c_uncontrolled_recursion(
    fb: &mut FnBuilder<'_>,
    fn_name: &str,
    params: &[(String, String)],
    body: NodeRef<'_, '_>,
) {
    if !is_c_or_cpp(fb.language) || fn_name == "main" || fn_name.starts_with('<') {
        return;
    }
    // Find all direct self-calls `fn_name(...)` in `body`
    let mut self_calls: Vec<(NodeRef<'_, '_>, Vec<String>)> = Vec::new();
    let mut has_base_case_guard = false;
    let mut stack = vec![body];
    while let Some(cur) = stack.pop() {
        if is_if_node(cur) || is_switch_node(cur) {
            let ct = node_text(cur);
            if ct.contains("return") || ct.contains("exit(") || ct.contains(fn_name) {
                has_base_case_guard = true;
            }
        }
        if cur.kind().contains("conditional") && node_text(cur).contains('?') {
            has_base_case_guard = true;
        }
        if let Some(parts) = decompose_call(cur)
            && parts.callee_raw.trim() == fn_name
        {
            let args: Vec<String> = parts
                .args
                .iter()
                .map(|a| node_text(*a).trim().to_string())
                .collect();
            self_calls.push((cur, args));
        }
        push_children_rev(&mut stack, cur);
    }
    if self_calls.is_empty() {
        return;
    }
    // Case 1: Unconditional self-recursion (no base-case `if`/`switch`/ternary anywhere in body)
    if !has_base_case_guard {
        let (call_node, _) = self_calls[0];
        fb.push_direct(
            33,
            node_span(call_node),
            format!("Uncontrolled recursion: `{fn_name}` calls itself unconditionally with no base-case exit."),
            node_text(call_node),
        );
        return;
    }
    // Case 2: Self-call with identical unmodified parameter `f(n)` when there is only 1 param
    // and no mutation of `n` before the call (e.g. `void f(int n) { if (n > 0) f(n); }`)
    if params.len() == 1 {
        let pname = &params[0].0;
        let body_txt = node_text(body);
        let param_mutated = body_txt.contains(&format!("{pname}--"))
            || body_txt.contains(&format!("--{pname}"))
            || body_txt.contains(&format!("{pname}++"))
            || body_txt.contains(&format!("++{pname}"))
            || body_txt.contains(&format!("{pname} -="))
            || body_txt.contains(&format!("{pname} +="))
            || body_txt.contains(&format!("{pname} ="));
        if !param_mutated {
            for (call_node, args) in &self_calls {
                if args.len() == 1 {
                    let a0 = args[0].trim();
                    if a0 == pname {
                        fb.push_direct(
                            33,
                            node_span(*call_node),
                            format!("Uncontrolled recursion: `{fn_name}` recurses with unmodified argument `{pname}`."),
                            node_text(*call_node),
                        );
                        return;
                    }
                    // Divergent recursion: `if (n > 0) f(n + 1)` (guard requires `> 0` / `>= 0` but arg increments!)
                    let a0_compact: String = a0.chars().filter(|c| !c.is_whitespace()).collect();
                    if (a0_compact == format!("{pname}+1") || a0_compact == format!("1+{pname}"))
                        && (body_txt.contains(&format!("{pname} > 0"))
                            || body_txt.contains(&format!("{pname} >= 0"))
                            || body_txt.contains(&format!("{pname}>0"))
                            || body_txt.contains(&format!("{pname}>=0")))
                        && !body_txt.contains('<')
                    {
                        fb.push_direct(
                            33,
                            node_span(*call_node),
                            format!("Uncontrolled recursion: `{fn_name}` increments `{pname}` away from its zero base case."),
                            node_text(*call_node),
                        );
                        return;
                    }
                }
            }
        }
    }
}

/// Emits CWE-401 Memory Leak checks (`rule_id = 29`, `TS_ALLOCATED`) for every local heap-allocated
/// variable in `fb.heap_alloc_vars` except `exempt_var` (and its root parent / return expr vars).
fn emit_c_memory_leak_checks(
    fb: &mut FnBuilder<'_>,
    exempt_var: Option<u16>,
    exempt_expr_text: Option<&str>,
    span: (u32, u32),
) {
    if !is_c_or_cpp(fb.language) || fb.heap_alloc_vars.is_empty() {
        return;
    }
    let exempt_root = exempt_var.and_then(|v| fb.root_parent_var(v));
    // Collect deterministic sorted list of local named heap-allocated variables
    // (only check named local variables in `fb.var_ids`, NOT ephemeral call temporaries that were
    // already transferred into a named variable via `OP_COPY`!).
    let mut local_named: Vec<(u16, String)> = fb
        .var_ids
        .iter()
        .filter_map(|(name, &vid)| {
            if fb.heap_alloc_vars.contains(&vid)
                && !fb.param_names.iter().any(|p| p == name)
                && !fb.file_ctx.file_global_vars.contains(name)
            {
                Some((vid, name.clone()))
            } else {
                None
            }
        })
        .collect();
    local_named.sort_by_key(|(vid, _)| *vid);

    for (vid, vname) in local_named {
        if Some(vid) == exempt_var || Some(vid) == exempt_root {
            continue;
        }
        if let Some(et) = exempt_expr_text
            && et.contains(vname.as_str())
        {
            continue;
        }
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_CHECK,
                dst: 29,
                src1: vid,
                src2: 0,
                imm: TS_ALLOCATED,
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
                    &top.pydantic_field_charsets,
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
            &top.pydantic_field_charsets,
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
    pydantic_patterns: &HashMap<String, MapleCharSet128>,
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
        file_ctx,
    );
    fb.source = "";
    fb.is_constructor = is_ctor;
    fb.has_body = has_body;
    fb.class_field_flows = file.class_fields.clone();
    fb.pydantic_field_charsets = pydantic_patterns.clone();
    fb.module_allowlists = module_allowlists.clone();
    fb.module_regexes = module_regexes.clone();
    fb.seed_class_fields(class_fields);
    fb.seed_params(&params, has_route_dec);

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
        let ref_names = if parent_fb.language == "bash" {
            extract_bash_referenced_vars(node_text(body))
        } else {
            collect_identifiers_vec(body)
        };
        let captured_vars: Vec<u16> = ref_names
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
        parent_fb.file_ctx,
    );
    child_fb.var_types = parent_fb.var_types.clone();
    child_fb.pydantic_field_charsets = parent_fb.pydantic_field_charsets.clone();
    child_fb.module_allowlists = parent_fb.collect_named_allowlists();
    child_fb.module_regexes = parent_fb.collect_named_regexes();
    child_fb.seed_params(&params, has_route_dec);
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
            let prefix = &rest[..rest.len() - after_prefix.len()];
            let is_raw = prefix.contains('r') || prefix.contains('R');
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
                        return Some(charset::unescape_string_literal(&inner[..idx], is_raw));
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
            || is_block_container(inner_tail.kind())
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

// -----------------------------------------------------------------------------
// Statement Lowering (CFG Construction)
// -----------------------------------------------------------------------------

fn lower_stmt(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    if depth > 128 || fb.is_cur_terminated() {
        return;
    }
    let kind = node.kind();

    // Function-local Python imports (`import pkg.mod`, `from pkg import fn`): record into
    // `fb.local_imports` (flushed into `file.imports`) so lazy imports inside route handlers
    // are visible to both the cross-file linker and sibling context discovery!
    if fb.language == "python"
        && (matches!(kind, "import_statement" | "import_from_statement")
            || (kind == "simple_statement" && {
                let trimmed = node_text(node).trim();
                trimmed.starts_with("import ") || trimmed.starts_with("from ")
            }))
    {
        extract_python_import_into(&mut fb.local_imports, node);
        return;
    }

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

    // C++ most-vexing-parse disambiguation: a standalone single-argument qualified call
    // such as `std::system(buf);` or `std::free(ptr);` parses syntactically as
    // `declaration(type_specifier(qualified_type), init_declarator(parenthesized_declarator(arg)))`.
    // When `arg` is already a known variable (or the qualified name is a known call/sink),
    // lower it directly as a function call!
    if fb.language == "cpp"
        && kind == "declaration"
        && let Some(ts) = child_of_kind(node, "type_specifier")
        && let Some(qtype) = find_first(ts, |n| n.kind() == "qualified_type")
        && let Some(init_list) = child_of_kind(node, "init_declarator_list")
        && let Some(pdecl) = find_first(init_list, |n| n.kind() == "parenthesized_declarator")
        && !node_text(init_list).contains('=')
        && let Some(arg_node) = pdecl
            .children()
            .find(|c| !matches!(node_text(*c).trim(), "(" | ")" | ""))
    {
        let callee_raw = node_text(qtype).trim().to_string();
        let arg_txt = node_text(arg_node).trim();
        let arg_known = fb.var_ids.contains_key(&normalize_var_name("cpp", arg_txt));
        let lower_callee = callee_raw.to_ascii_lowercase();
        let (_, mname) = split_callee(&callee_raw);
        let is_known_call = matches!(
            lower_callee.as_str(),
            "std::system" | "std::free" | "std::remove" | "std::puts" | "std::printf"
        ) || catalog::classify_sink_with_type(
            "cpp",
            &callee_raw,
            Some("std"),
            None,
            &mname,
            &[arg_txt.to_string()],
            &[None],
        )
        .is_some();
        if arg_known || is_known_call {
            let _ = lower_call_expr(
                fb,
                node,
                CallParts {
                    callee_raw,
                    args: vec![arg_node],
                    receiver_node: None,
                    callee_expr_node: None,
                    macro_arg_slices: Vec::new(),
                },
                node_span(node),
                depth + 1,
            );
            return;
        }
    }

    // Record local variable declared types (`InitialDirContext idc = ...`, `XPath xp = ...`,
    // C# `using (StreamReader sr = ...)`, C/C++ unsigned/pointer/uninitialized locals)
    if matches!(
        kind,
        "local_declaration" | "local_variable_declaration" | "declaration" | "using_resource"
    ) {
        record_typed_decl_into(node, &mut fb.var_types);
        if is_c_or_cpp(fb.language) && kind == "declaration" {
            record_c_local_decl_metadata(fb, node);
        }
    }

    // Unwrap block/statement wrapper spines iteratively
    if is_stmt_wrapper_kind(kind)
        && !is_return_node(node)
        && !is_terminating_jump_node(node)
        && !is_if_node(node)
        && !is_switch_node(node)
        && !is_loop_node(node)
        && !is_try_node(node)
        && !is_php_echo_node(node)
        && !is_py_assignment_wrapper(node)
        && !is_py_import_wrapper(node)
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
    if is_try_node(node) {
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

    // PHP standalone `include`/`require` or backtick shell command statement
    if matches!(fb.language, "php" | "php_only")
        && matches!(kind, "include_expression" | "shell_command_expression")
    {
        let _ = lower_expr(fb, node, depth + 1);
        return;
    }

    // Bash `command` pairing a `compound_command` (`while_statement`) with sibling `redirects`
    // (e.g. `while IFS= read -r line; do ... done <<< "$user_input"`):
    if fb.language == "bash"
        && kind == "command"
        && let Some(while_node) = find_first(node, |n| n.kind() == "while_statement")
    {
        let mut redir_var: Option<u16> = None;
        for ch in node.children() {
            if matches!(ch.kind(), "redirects" | "redirect") {
                if let Some(rv) = extract_bash_input_redirect_var(fb, ch) {
                    redir_var = Some(rv);
                }
                check_bash_net_redirects(fb, ch, node_span(ch));
            }
        }
        let prev_redir = fb.pending_bash_redir_var;
        if redir_var.is_some() {
            fb.pending_bash_redir_var = redir_var;
        }
        lower_loop(fb, while_node, depth + 1);
        fb.pending_bash_redir_var = prev_redir;
        return;
    }

    // Bash simple_command
    if fb.language == "bash" && kind == "simple_command" {
        if node.parent().is_none_or(|p| p.kind() != "simple_command") {
            lower_bash_command(fb, node);
        }
        return;
    }

    // C++ `delete p;` / `delete[] p;` statement
    if fb.language == "cpp" && kind == "delete_expression" {
        if let Some(target) = node
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .last()
        {
            let ptr_var = lower_expr(fb, target, depth + 1);
            emit_c_free(fb, ptr_var, node_span(node));
        }
        return;
    }

    // C/C++ standalone pointer/scalar increment/decrement statement (`p++;`, `++p;`, `p--;`, `--p;`)
    if is_c_or_cpp(fb.language) {
        let stxt = node_text(node).trim().trim_end_matches(';').trim();
        if (stxt.starts_with("++")
            || stxt.starts_with("--")
            || stxt.ends_with("++")
            || stxt.ends_with("--"))
            && !stxt.contains('=')
            && !stxt.contains('(')
        {
            let kids: Vec<_> = node
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            let target_node = if kids.len() == 2 && node_text(kids[1]).trim() == ";" {
                kids[0]
            } else {
                node
            };
            let _ = lower_expr(fb, target_node, depth + 1);
            return;
        }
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
        "simple_statement"
            | "matched_statement"
            | "closed_statement"
            | "statement"
            | "statement_node"
            | "non_if_statement"
            | "open_statement"
            | "non_if_stmt"
            | "open_stmt"
            | "unlabeled_statement"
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
    let ret_expr_txt = expr_node.map(|e| node_text(e).trim());
    let ret_var = match expr_node {
        Some(e) => {
            record_factory_return_from_expr(fb, e);
            lower_expr(fb, e, depth + 1)
        }
        None => fb.emit_unknown_clean(span),
    };
    if is_c_or_cpp(fb.language) {
        emit_c_memory_leak_checks(fb, expr_node.map(|_| ret_var), ret_expr_txt, span);
    }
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
            "condition_simple_statement"
                | "condition_short_var_declaration"
                | "for_initializer"
                | "for_init"
                | "init_statement"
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

    // Handle Rust `if let Pat = expr` (`let_tail` inside `condition_top`) and
    // C++ `if (Type var = init_expr)` (`condition_declaration`)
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
            } else if is_c_or_cpp(fb.language)
                && let Some(cdecl) = find_first(c, |n| n.kind() == "condition_declaration")
            {
                lower_cpp_condition_decl(fb, cdecl, depth + 1)
                    .unwrap_or_else(|| fb.emit_unknown_clean(span))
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
            if matches!(t, "else" | ":" | "fi") {
                continue;
            }
            lower_stmt(fb, ch, depth + 1);
        }
        if cur.children().next().is_none() && node_text(cur).trim() != "fi" {
            lower_stmt(fb, cur, depth + 1);
        }
        idx += 1;
    }
}

/// Collects all case pattern nodes inside a Java/C#/C/JS `switch_label` (supporting both
/// multiple `switch_label` siblings and comma-separated `switch_case_items`).
fn collect_switch_label_patterns<'t, 'g>(
    label: NodeRef<'t, 'g>,
    out_pats: &mut Vec<NodeRef<'t, 'g>>,
    is_default: &mut bool,
) {
    let lt = node_text(label).trim();
    if lt == "default" || lt.starts_with("default:") || lt.starts_with("default ") {
        *is_default = true;
    }
    let mut found_item = false;
    let mut stack = vec![label];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if ck == "switch_case_item" {
            let ct = node_text(cur).trim();
            if ct == "default" {
                *is_default = true;
            } else if !ct.is_empty() {
                out_pats.push(cur);
            }
            found_item = true;
            continue;
        }
        if matches!(ck, "case_const_expr" | "case_const_atom") {
            out_pats.push(cur);
            found_item = true;
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    if !found_item && !*is_default {
        // Fallback: non-keyword child of `switch_label`
        for ch in label.children() {
            let t = node_text(ch).trim();
            if !matches!(t, "case" | "when" | ":" | "->" | "=>" | "" | ",") {
                out_pats.push(ch);
            }
        }
    }
}

fn lower_switch(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, depth: u32) {
    let span = node_span(node);
    // Find scrutinee expression and case clauses/groups/arms in source order.
    let mut scrut_node = None;
    let mut cases = Vec::new();

    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if matches!(
            ck,
            "switch_clause"
                | "switch_group"
                | "switch_section"
                | "switch_case"
                | "case_clause"
                | "default_clause"
                | "match_arm"
                | "block_match_arm"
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

    struct ParsedSwitchCase<'t, 'g> {
        cspan: (u32, u32),
        is_default: bool,
        is_arrow: bool,
        pat_nodes: Vec<NodeRef<'t, 'g>>,
        body_nodes: Vec<NodeRef<'t, 'g>>,
        body_blk: u32,
        const_charset: Option<MapleCharSet128>,
    }

    fn push_flattened_pat<'t, 'g>(
        node: NodeRef<'t, 'g>,
        out: &mut Vec<NodeRef<'t, 'g>>,
        is_def: &mut bool,
    ) {
        let mut pstack = vec![node];
        while let Some(cur) = pstack.pop() {
            let ck = cur.kind();
            let t = node_text(cur).trim();
            if t.is_empty() || matches!(t, "," | "|") {
                continue;
            }
            if t == "_" {
                *is_def = true;
                continue;
            }
            if matches!(ck, "expression_list" | "patterns" | "match_arm_head")
                || (cur
                    .children()
                    .any(|c| matches!(node_text(c).trim(), "," | "|"))
                    && !is_quoted_string_literal_text(t))
            {
                push_children_rev(&mut pstack, cur);
                continue;
            }
            out.push(cur);
        }
    }

    let mut parsed_cases: Vec<ParsedSwitchCase<'_, '_>> = Vec::with_capacity(cases.len());
    let mut default_idx: Option<usize> = None;

    for (idx, case_node) in cases.into_iter().enumerate() {
        let cspan = node_span(case_node);
        let ct = node_text(case_node).trim();
        let mut is_default = ct.starts_with("default")
            || ct.starts_with("_ =>")
            || ct.starts_with("_=>")
            || ct.starts_with("case _:")
            || ct.starts_with("case _ ");
        let mut is_arrow = false;
        let mut pat_nodes = Vec::new();
        let mut body_nodes = Vec::new();
        let mut saw_sep = false;

        for ch in case_node.children() {
            let ck = ch.kind();
            let t = node_text(ch).trim();
            if t.is_empty() {
                continue;
            }
            if ck == "switch_label" {
                collect_switch_label_patterns(ch, &mut pat_nodes, &mut is_default);
                saw_sep = t.ends_with(':');
                continue;
            }
            if matches!(t, "case" | "when" | "default") {
                if t == "default" {
                    is_default = true;
                }
                saw_sep = false;
                continue;
            }
            if matches!(t, ":" | "=>" | "->") {
                if matches!(t, "=>" | "->") {
                    is_arrow = true;
                }
                saw_sep = true;
                continue;
            }
            if !saw_sep {
                push_flattened_pat(ch, &mut pat_nodes, &mut is_default);
            } else {
                body_nodes.push(ch);
            }
        }

        if is_default && default_idx.is_none() {
            default_idx = Some(idx);
        }
        let body_blk = fb.new_block();
        parsed_cases.push(ParsedSwitchCase {
            cspan,
            is_default,
            is_arrow,
            pat_nodes,
            body_nodes,
            body_blk,
            const_charset: None,
        });
    }

    // 1. Emit dispatch chain for all case labels (OR'ing multiple labels to the same `body_blk`)
    //    and compute the exact `MapleCharSet128` union whenever all labels of a case are constant
    //    string or char literals (e.g. Go `case "fast", "full":`, Java `case "A": case "B":`).
    let mut matched_case_idx: Option<usize> = None;
    for (idx, pc) in parsed_cases.iter_mut().enumerate() {
        let mut all_const_str = !pc.is_default && !pc.pat_nodes.is_empty();
        let mut union_cs = MapleCharSet128::EMPTY;
        for &pat_node in &pc.pat_nodes {
            let pat_var = lower_expr(fb, pat_node, depth + 1);
            if all_const_str {
                if let Some(ps) = fb.var_const_str.get(&pat_var) {
                    union_cs = union_cs.union(MapleCharSet128::from_bytes(ps.as_bytes()));
                } else {
                    let pt = node_text(pat_node).trim();
                    if is_quoted_string_literal_text(pt) {
                        let unq = unquote_string(pt);
                        union_cs = union_cs.union(MapleCharSet128::from_bytes(unq.as_bytes()));
                    } else {
                        all_const_str = false;
                    }
                }
            }
            let case_matches = match (&scrut_const_str, scrut_const_int) {
                (Some(ss), _) => fb.var_const_str.get(&pat_var).is_some_and(|ps| ps == ss),
                (_, Some(si)) => fb.var_const_int.get(&pat_var).is_some_and(|&pi| pi == si),
                _ => false,
            };
            if case_matches && matched_case_idx.is_none() {
                matched_case_idx = Some(idx);
            }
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
                pc.cspan,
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
                pc.cspan,
            );
            let next_test_blk = fb.new_block();
            fb.set_branch_edges(test_blk, pc.body_blk, next_test_blk);
            fb.switch_to(next_test_blk);
        }
        if all_const_str {
            pc.const_charset = Some(union_cs);
        }
    }
    let dispatch_tail = fb.cur_block;
    if let Some(def_i) = default_idx {
        fb.connect_fallthrough(dispatch_tail, parsed_cases[def_i].body_blk);
        if matched_case_idx.is_none() && (scrut_const_str.is_some() || scrut_const_int.is_some()) {
            matched_case_idx = Some(def_i);
        }
    } else {
        fb.connect_fallthrough(dispatch_tail, merge_blk);
    }

    // 2. Lower every case body in source order, wiring non-terminated colon cases to fall through
    //    into the next case's `body_blk` (e.g. Java/C/JS `case 'C': case 'D': bar = param; break;`)!
    let lang_allows_fallthrough = !matches!(fb.language, "go" | "rust" | "python");
    let mut matched_snap: Option<FlowSnapshot> = None;
    let mut in_matched_fallthrough = false;
    let mut prev_fallthrough_snap: Option<FlowSnapshot> = None;
    // Tracks the accumulated `MapleCharSet128` from falling-through predecessor cases:
    // `None` = no fallthrough predecessor; `Some(Some(cs))` = all falling-through preds were constant;
    // `Some(None)` = at least one falling-through pred was non-constant or default.
    let mut prev_fallthrough_cs: Option<Option<MapleCharSet128>> = None;

    for idx in 0..parsed_cases.len() {
        let is_matched_entry = matched_case_idx == Some(idx);
        if is_matched_entry {
            fb.restore_flow_state(&pre_snap);
            in_matched_fallthrough = true;
        } else if in_matched_fallthrough {
            // Keep exact flow state flowing from the matched fallthrough predecessor
        } else if let Some(ref prev_s) = prev_fallthrough_snap {
            fb.join_flow_states(&pre_snap, prev_s);
        } else {
            fb.restore_flow_state(&pre_snap);
        }

        fb.switch_to(parsed_cases[idx].body_blk);
        let eff_cs: Option<MapleCharSet128> =
            match (prev_fallthrough_cs, parsed_cases[idx].const_charset) {
                (None, cur) => cur,
                (Some(Some(pcs)), Some(ccs)) => Some(pcs.union(ccs)),
                (Some(_), _) => None,
            };
        if let Some(cs) = eff_cs {
            let clear_mask = charset::hazards_cleared_by_charset(cs);
            emit_guard_spec(
                fb,
                &GuardSpec {
                    var_id: scrut_var,
                    parent_var: fb.root_parent_var(scrut_var),
                    clear_mask,
                    charset_mask: Some(cs),
                    clear_typestate: 0,
                    on_true: true,
                },
                parsed_cases[idx].cspan,
            );
        }
        let body_nodes = parsed_cases[idx].body_nodes.clone();
        for b in body_nodes {
            if fb.is_cur_terminated() {
                break;
            }
            lower_stmt(fb, b, depth + 1);
        }

        let btail = fb.cur_block;
        let terminated = fb.is_cur_terminated();
        let allows_ft = lang_allows_fallthrough && !parsed_cases[idx].is_arrow;

        if !terminated && allows_ft && idx + 1 < parsed_cases.len() {
            // Fallthrough to the next case's body_blk!
            fb.connect_fallthrough(btail, parsed_cases[idx + 1].body_blk);
            prev_fallthrough_snap = Some(fb.snapshot_flow_state());
            prev_fallthrough_cs = Some(eff_cs);
        } else {
            if in_matched_fallthrough {
                matched_snap = Some(fb.snapshot_flow_state());
                in_matched_fallthrough = false;
            }
            fb.connect_fallthrough(btail, merge_blk);
            prev_fallthrough_snap = None;
            prev_fallthrough_cs = None;
        }
        let _ = parsed_cases[idx].is_default;
    }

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

    let mut saw_finally = false;
    for ch in node.children() {
        let ck = ch.kind();
        let ct = node_text(ch).trim();
        if matches!(ct, "" | "try" | ":") {
            continue;
        }
        if ct == "finally" {
            saw_finally = true;
            continue;
        }
        if saw_finally || ck.contains("finally") || ct.starts_with("finally") {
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
            // 2. `jsonschema.validate(data, schema)` / named validator functions (`validate_*(x)`)
            else if callee_lower == "jsonschema.validate"
                || (method_lower == "validate"
                    && parts
                        .args
                        .iter()
                        .any(|a| node_text(*a).trim().starts_with("schema=")))
            {
                // Extract target data arg (`args[0]` or `instance=...`) and schema arg (`args[1]` or `schema=...`)
                let mut data_arg: Option<NodeRef<'_, '_>> = parts.args.first().copied();
                let mut schema_arg: Option<NodeRef<'_, '_>> = parts.args.get(1).copied();
                for &arg in &parts.args {
                    let at = node_text(arg).trim();
                    if let Some((_, rhs)) = at.split_once("instance=") {
                        let r = rhs.trim();
                        if is_simple_ident(r) {
                            data_arg = Some(arg);
                        }
                    } else if at.starts_with("schema=") {
                        schema_arg = Some(arg);
                    }
                }
                let schema_constrained = schema_arg.is_some_and(|sa| {
                    let st = node_text(sa).trim();
                    let sbody = st.strip_prefix("schema=").unwrap_or(st).trim();
                    if is_simple_ident(sbody) {
                        let norm = normalize_var_name(fb.language, sbody);
                        fb.var_ids
                            .get(&norm)
                            .is_some_and(|v| fb.var_json_schema_constrained.contains(v))
                    } else {
                        let sl = sbody.to_ascii_lowercase();
                        sl.contains("\"pattern\"")
                            || sl.contains("'pattern'")
                            || sl.contains("\"enum\"")
                            || sl.contains("'enum'")
                            || sl.contains("\"format\"")
                            || sl.contains("'format'")
                            || sl.contains("\"integer\"")
                            || sl.contains("'integer'")
                            || sl.contains("\"number\"")
                            || sl.contains("'number'")
                            || sl.contains("\"boolean\"")
                            || sl.contains("'boolean'")
                    }
                });
                if schema_constrained && let Some(da) = data_arg {
                    let raw = node_text(da).trim();
                    let ident = raw.strip_prefix("instance=").unwrap_or(raw).trim();
                    if is_simple_ident(ident.trim_start_matches('$')) {
                        let v = fb.get_or_alloc_var(ident);
                        let pvar = fb.root_parent_var(v);
                        out.push(GuardSpec {
                            var_id: v,
                            parent_var: pvar,
                            clear_mask: ALL_INJECTION_HAZ,
                            charset_mask: None,
                            clear_typestate: 0,
                            on_true: true,
                        });
                    }
                }
            } else if method_lower.starts_with("validate") {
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
    let mut init_nodes: Vec<NodeRef<'_, '_>> = Vec::new();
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
        if matches!(
            hk,
            "foreach_head" | "for_header" | "for_init" | "for_initializer"
        ) || (ht.starts_with('(') && ht.ends_with(')') && h.children().count() > 2)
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
        init_nodes = parts.first().cloned().unwrap_or_default();
        cond_node = parts.get(1).and_then(|p| p.first().copied());
        update_node = parts.get(2).and_then(|p| p.first().copied());
    } else {
        // `while (cond)` or single-condition `for cond`
        cond_node = flat_hdr.first().copied();
    }

    // Lower `init` statement or `iterable` expression BEFORE entering loop header.
    if init_nodes.len() == 1 {
        lower_stmt(fb, init_nodes[0], depth + 1);
    } else if init_nodes.len() >= 2 {
        // Flattened C `for (int i = 0; ...)` -> `[type_spec, declarator_name, optional_initializer]`
        // or `[type_spec, declarator, "=", expr]`.
        if let Some(opt_init) = init_nodes
            .iter()
            .copied()
            .find(|n| n.kind() == "optional_initializer" || node_text(*n).trim().starts_with('='))
        {
            let rhs = child_of_kind(opt_init, "initializer_value")
                .or_else(|| {
                    opt_init.children().find(|c| {
                        let t = node_text(*c).trim();
                        !t.is_empty() && t != "="
                    })
                })
                .unwrap_or(opt_init);
            if let Some(decl_id) = init_nodes
                .iter()
                .rev()
                .skip(1)
                .find_map(|n| find_first(*n, is_ident_node))
            {
                lower_assign_pair(fb, decl_id, "=", rhs, span, depth + 1);
            }
        } else if let Some(eq_pos) = init_nodes.iter().position(|n| node_text(*n).trim() == "=")
            && eq_pos > 0
            && let Some(&rhs) = init_nodes.get(eq_pos + 1)
            && let Some(decl_id) = find_first(init_nodes[eq_pos - 1], is_ident_node)
        {
            lower_assign_pair(fb, decl_id, "=", rhs, span, depth + 1);
        } else {
            for &init_n in &init_nodes {
                lower_stmt(fb, init_n, depth + 1);
            }
        }
    }
    let iter_var = foreach_iter.map(|it| lower_expr(fb, it, depth + 1));
    let c_for_max =
        extract_c_for_loop_max_bound(fb, init_nodes.last().copied(), cond_node, update_node);
    let c_for_desc = extract_c_for_loop_desc_min_bound(fb, cond_node, update_node);

    // C/C++ CWE-835 Infinite Loop check (`rule_id = 32`):
    // - `while (1)` / `while (true)` / `for (;;)` with NO `break`/`return`/`goto`/`exit`/`abort`/`throw`
    // - `while (x >= 0)` / `for (...; x >= 0; ...)` where `x` is an `unsigned` variable and no break/exit
    if is_c_or_cpp(fb.language)
        && foreach_iter.is_none()
        && let Some(b_node) = body_node
    {
        let body_txt = node_text(b_node);
        let has_exit = body_txt.contains("break")
            || body_txt.contains("return")
            || body_txt.contains("goto")
            || body_txt.contains("exit(")
            || body_txt.contains("_exit(")
            || body_txt.contains("abort(")
            || body_txt.contains("longjmp(")
            || body_txt.contains("throw");
        if !has_exit {
            let loop_txt = node_text(node).trim_start();
            let is_do_while = loop_txt.starts_with("do")
                && !loop_txt[2..].starts_with(|c: char| c.is_ascii_alphanumeric() || c == '_');
            let is_uncond_true = if let Some(cn) = cond_node {
                let ct = node_text(cn).trim().trim_matches(['(', ')']).trim();
                ct == "true" || eval_c_const_int_expr(fb, ct).is_some_and(|v| v != 0)
            } else {
                !is_do_while && loop_txt.starts_with("for")
            };
            let is_unsigned_ge_zero = cond_node.is_some_and(|cn| {
                let unwrapped = unwrap_transparent_expr(cn);
                let ck: Vec<_> = unwrapped
                    .children()
                    .filter(|c| !node_text(*c).trim().is_empty())
                    .collect();
                if ck.len() == 3 {
                    let op = node_text(ck[1]).trim();
                    let lt = node_text(ck[0]).trim();
                    let rt = node_text(ck[2]).trim();
                    if op == ">=" && rt == "0" && is_simple_ident(lt) {
                        let norm = normalize_var_name(fb.language, lt);
                        return fb
                            .var_ids
                            .get(&norm)
                            .is_some_and(|v| fb.c_unsigned_vars.contains(v));
                    }
                    if op == "<=" && lt == "0" && is_simple_ident(rt) {
                        let norm = normalize_var_name(fb.language, rt);
                        return fb
                            .var_ids
                            .get(&norm)
                            .is_some_and(|v| fb.c_unsigned_vars.contains(v));
                    }
                }
                false
            });
            if is_uncond_true {
                fb.push_direct(
                    32,
                    span,
                    "Infinite loop with constant true condition and no reachable exit (`break`/`return`/`goto`).".to_string(),
                    node_text(node),
                );
            } else if is_unsigned_ge_zero {
                fb.push_direct(
                    32,
                    span,
                    "Infinite loop: unsigned variable compared with `>= 0` is always true."
                        .to_string(),
                    node_text(node),
                );
            }
        }
    }

    let pre_snap = fb.snapshot_flow_state();
    let entry_tail = fb.cur_block;
    let hdr_blk = fb.new_block();
    let body_blk = fb.new_block();
    let exit_blk = fb.new_block();

    fb.connect_fallthrough(entry_tail, hdr_blk);

    fb.switch_to(hdr_blk);
    let mut while_let_bindings: Vec<(String, u16)> = Vec::new();
    if let Some(c) = cond_node {
        let cond_var =
            if fb.language == "bash" && find_first(c, |n| n.kind() == "simple_command").is_some() {
                // Lower Bash `while IFS= read -r line; do ... done` condition command(s) directly!
                let mut sc_stack = vec![c];
                while let Some(cur) = sc_stack.pop() {
                    if cur.kind() == "simple_command" {
                        lower_bash_command(fb, cur);
                        continue;
                    }
                    push_children_rev(&mut sc_stack, cur);
                }
                fb.emit_unknown_clean(span)
            } else if let Some(lt) = find_first(c, |n| n.kind() == "let_tail") {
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
    let prev_loop_max = c_for_max
        .or_else(|| c_for_desc.and_then(|(iv, _, omax)| omax.map(|m| (iv, m))))
        .map(|(ivar, max_v)| {
            let old = fb.loop_var_max_const.insert(ivar, max_v);
            (ivar, old)
        });
    let prev_loop_min = c_for_desc.map(|(ivar, min_v, _)| {
        let old = fb.loop_var_min_const.insert(ivar, min_v);
        (ivar, old)
    });
    if let Some(b) = body_node {
        lower_stmt(fb, b, depth + 1);
    }
    if let Some((ivar, old)) = prev_loop_max {
        if let Some(prev_v) = old {
            fb.loop_var_max_const.insert(ivar, prev_v);
        } else {
            fb.loop_var_max_const.remove(&ivar);
        }
    }
    if let Some((ivar, old)) = prev_loop_min {
        if let Some(prev_v) = old {
            fb.loop_var_min_const.insert(ivar, prev_v);
        } else {
            fb.loop_var_min_const.remove(&ivar);
        }
    }
    if let Some(upd) = update_node
        && !fb.is_cur_terminated()
    {
        // In C/C++ `for (int i = 0; ...; i++)`, mutate `i` via `OP_CONST_BINOP(BIN_ADD, i, i, 1)`
        // so the CFG fixed point widens `i.val` to `CONST_TOP_VAL` instead of freezing it at `0`.
        // If incrementing/decrementing a pointer `p++`/`p--`, also set `TS_PTR_OFFSET` (CWE-761)!
        let upd_t = node_text(upd).trim();
        let mut handled_inc = false;
        if is_c_or_cpp(fb.language) {
            let compact: String = upd_t.chars().filter(|c| !c.is_whitespace()).collect();
            let inc_var = compact
                .strip_suffix("++")
                .or_else(|| compact.strip_prefix("++"));
            let dec_var = compact
                .strip_suffix("--")
                .or_else(|| compact.strip_prefix("--"));
            if let Some(vn) = inc_var.filter(|s| is_simple_ident(s)) {
                let v = fb.get_or_alloc_var(vn);
                if fb.heap_alloc_vars.contains(&v) || fb.c_ptr_vars.contains(&v) {
                    fb.emit(
                        MapleInst {
                            op: OP_TYPESTATE,
                            aux: TS_OP_SET,
                            dst: v,
                            src1: 0,
                            src2: 0,
                            imm: TS_PTR_OFFSET,
                        },
                        node_span(upd),
                    );
                } else {
                    let one = fb.emit_const_int(1, node_span(upd));
                    fb.emit(
                        MapleInst {
                            op: OP_CONST_BINOP,
                            aux: BIN_ADD,
                            dst: v,
                            src1: v,
                            src2: one,
                            imm: 0,
                        },
                        node_span(upd),
                    );
                    fb.var_const_int.remove(&v);
                }
                handled_inc = true;
            } else if let Some(vn) = dec_var.filter(|s| is_simple_ident(s)) {
                let v = fb.get_or_alloc_var(vn);
                if fb.heap_alloc_vars.contains(&v) || fb.c_ptr_vars.contains(&v) {
                    fb.emit(
                        MapleInst {
                            op: OP_TYPESTATE,
                            aux: TS_OP_SET,
                            dst: v,
                            src1: 0,
                            src2: 0,
                            imm: TS_PTR_OFFSET,
                        },
                        node_span(upd),
                    );
                } else {
                    let one = fb.emit_const_int(1, node_span(upd));
                    fb.emit(
                        MapleInst {
                            op: OP_CONST_BINOP,
                            aux: BIN_SUB,
                            dst: v,
                            src1: v,
                            src2: one,
                            imm: 0,
                        },
                        node_span(upd),
                    );
                    fb.var_const_int.remove(&v);
                }
                handled_inc = true;
            }
        }
        if !handled_inc {
            lower_stmt(fb, upd, depth + 1);
        }
    }
    let body_tail = fb.cur_block;
    // Back-edge to loop header!
    fb.connect_fallthrough(body_tail, hdr_blk);
    fb.break_targets.pop();
    fb.continue_targets.pop();

    let post_snap = fb.snapshot_flow_state();
    fb.join_flow_states(&pre_snap, &post_snap);
    fb.switch_to(exit_blk);

    // C/C++ char-class validation loop guard (`for (...) { if (!isalpha(s[i]) ...) return; }`):
    // emit exact `OP_CHARSET_GUARD` on `s` in the post-loop exit block!
    if is_c_or_cpp(fb.language)
        && let Some(b_node) = body_node
        && let Some((target_ident, allowed_cs)) = extract_c_char_validation_loop_ident(b_node)
    {
        let norm = normalize_var_name(fb.language, &target_ident);
        if let Some(&s_var) = fb.var_ids.get(&norm) {
            let clear_mask = charset::hazards_cleared_by_charset(allowed_cs);
            emit_guard_spec(
                fb,
                &GuardSpec {
                    var_id: s_var,
                    parent_var: fb.root_parent_var(s_var),
                    clear_mask,
                    charset_mask: Some(allowed_cs),
                    clear_typestate: 0,
                    on_true: true,
                },
                span,
            );
        }
    }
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

fn lower_bash_assign_str(fb: &mut FnBuilder<'_>, raw: &str, span: (u32, u32)) -> bool {
    let Some((lhs_raw, rhs_raw)) = raw.split_once('=') else {
        return false;
    };
    let lhs_trimmed = lhs_raw.trim();
    let (lhs_clean, is_append) = match lhs_trimmed.strip_suffix('+') {
        Some(stripped) => (stripped.trim(), true),
        None => (lhs_trimmed, false),
    };
    if lhs_clean.is_empty() || !is_simple_ident(lhs_clean) {
        return false;
    }
    let lhs_var = fb.get_or_alloc_var(lhs_clean);
    let rhs_trim = rhs_raw.trim();
    // Bash weak PRNG check (`rule_id = 18`, `CWE-338`): `$RANDOM` / `${RANDOM}` assigned to a
    // security/token/password/key/nonce/salt/session/secret variable.
    if rhs_trim.contains("$RANDOM") || rhs_trim.contains("${RANDOM}") {
        let ll = lhs_clean.to_ascii_lowercase();
        if ll.contains("token")
            || ll.contains("secret")
            || ll.contains("key")
            || ll.contains("pass")
            || ll.contains("pwd")
            || ll.contains("nonce")
            || ll.contains("salt")
            || ll.contains("session")
            || ll.contains("csrf")
            || ll.contains("otp")
            || ll.contains("auth")
            || ll.contains("pin")
            || ll.contains("iv")
            || ll.contains("seed")
            || ll.contains("rand")
            || ll.ends_with("_id")
            || ll == "id"
        {
            fb.push_direct(
                18,
                span,
                format!("Bash `$RANDOM` assigned to security-sensitive variable `{lhs_clean}`"),
                lhs_clean,
            );
        }
    }
    let val_var = lower_bash_value(fb, rhs_trim, span);
    if is_append {
        fb.emit(
            MapleInst {
                op: OP_MERGE,
                aux: MERGE_STR_CONCAT,
                dst: lhs_var,
                src1: lhs_var,
                src2: val_var,
                imm: 0,
            },
            span,
        );
        fb.emit_merge_metadata(lhs_var, lhs_var, val_var);
    } else {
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
    }
    true
}

fn extract_bash_input_redirect_var(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>) -> Option<u16> {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "redirect" {
            let mut is_input = false;
            let mut target_word = None;
            for ch in cur.children() {
                let ck = ch.kind();
                let ct = node_text(ch).trim();
                if ck == "redirect_<<<" || ck == "redirect_<" || matches!(ct, "<<<" | "<") {
                    is_input = true;
                } else if ck == "word" {
                    target_word = Some(ch);
                }
            }
            if is_input {
                if let Some(w) = target_word {
                    return Some(lower_bash_word(fb, w));
                }
                let raw = node_text(cur).trim();
                let stripped = raw
                    .strip_prefix("<<<")
                    .or_else(|| raw.strip_prefix('<'))
                    .unwrap_or("")
                    .trim();
                if !stripped.is_empty() {
                    return Some(lower_bash_value(fb, stripped, node_span(cur)));
                }
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
    None
}

fn check_bash_net_redirects(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>, span: (u32, u32)) {
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "redirect" {
            let raw = node_text(cur);
            if raw.contains("/dev/tcp/") || raw.contains("/dev/udp/") {
                let target_txt = cur
                    .children()
                    .find(|c| c.kind() == "word")
                    .map(|w| node_text(w).trim())
                    .unwrap_or_else(|| raw.trim());
                let v = lower_bash_value(fb, target_txt, node_span(cur));
                emit_sink_inst(fb, 5, HAZ_SSRF, None, v, span);
            }
            continue;
        }
        push_children_rev(&mut stack, cur);
    }
}

fn lower_bash_command(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>) {
    let span = node_span(node);
    let mut words = Vec::new();
    let mut assignments = Vec::new();
    let mut redirects = Vec::new();
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        if cur.kind() == "redirect" {
            redirects.push(cur);
            continue;
        }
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

    // Check network redirects (`/dev/tcp/$host/80`, `/dev/udp/$host/53`) on `exec` or any command
    for &rnode in &redirects {
        check_bash_net_redirects(fb, rnode, span);
    }

    // Handle `local user_hook="$1"`, `export x="$1"`, `data+=...`, or bare `x="$1"`
    for assign_node in &assignments {
        let raw = node_text(*assign_node).trim();
        let _ = lower_bash_assign_str(fb, raw, node_span(*assign_node));
    }

    if words.is_empty() {
        return;
    }
    let cmd = node_text(words[0]).trim();
    let cmd_words_str: Vec<String> = words
        .iter()
        .map(|w| unquote_string(node_text(*w).trim()))
        .collect();
    check_bash_direct_command(fb, &cmd_words_str, span);
    if matches!(cmd, "exit" | "return") {
        fb.mark_terminated();
        return;
    }
    if matches!(cmd, "local" | "export" | "declare" | "readonly" | "typeset") {
        for &w in &words[1..] {
            let wt = node_text(w).trim();
            let _ = lower_bash_assign_str(fb, wt, node_span(w));
        }
        return;
    }
    if cmd == "printf" && words.len() >= 2 {
        // `printf -v <var> <fmt> <args...>` vs stdout `printf <fmt> <args...>`
        let mut idx = 1usize;
        let mut target_name: Option<&str> = None;
        while idx < words.len() {
            let wt = node_text(words[idx]).trim();
            if wt == "--" {
                idx += 1;
                break;
            }
            if wt == "-v" && idx + 1 < words.len() {
                target_name = Some(node_text(words[idx + 1]).trim());
                idx += 2;
                break;
            }
            if let Some(rest) = wt.strip_prefix("-v")
                && !rest.is_empty()
            {
                target_name = Some(rest);
                idx += 1;
                break;
            }
            if wt.starts_with('-') {
                idx += 1;
                continue;
            }
            break;
        }
        if let Some(tname) = target_name {
            if is_simple_ident(tname) && idx < words.len() {
                let fmt_word = words[idx];
                let val_words = &words[idx + 1..];
                let dst = fb.get_or_alloc_var(tname);
                if val_words.is_empty() {
                    let v = lower_bash_word(fb, fmt_word);
                    fb.emit(
                        MapleInst {
                            op: OP_COPY,
                            aux: 0,
                            dst,
                            src1: v,
                            src2: 0,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(dst, v);
                } else {
                    let mut acc: Option<u16> = None;
                    let mut val_vars = Vec::with_capacity(val_words.len());
                    for &vw in val_words {
                        let v = lower_bash_word(fb, vw);
                        val_vars.push(v);
                        acc = Some(merge_bash_acc(fb, acc, v, span));
                    }
                    if let Some(res_v) = acc {
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: res_v,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, res_v);
                        let fmt_raw = unquote_string(node_text(fmt_word).trim());
                        let tpl = format_template_with_args(&fmt_raw, &val_vars, fb);
                        if tpl.contains(TAINT_SENTINEL) {
                            fb.var_const_str.remove(&dst);
                            fb.var_template_str.insert(dst, tpl);
                        }
                    }
                }
            }
            return;
        }
        // Inside non-`<top_level>` Bash functions, stdout `printf` acts as a command-substitution
        // return value (`OP_RETURN` without terminating subsequent commands in the function).
        if fb.name != "<top_level>" && idx < words.len() {
            let val_words = if idx + 1 < words.len() {
                &words[idx + 1..]
            } else {
                &words[idx..idx + 1]
            };
            let mut acc: Option<u16> = None;
            for &vw in val_words {
                let v = lower_bash_word(fb, vw);
                acc = Some(merge_bash_acc(fb, acc, v, span));
            }
            if let Some(res_v) = acc {
                emit_bash_stdout_return(fb, res_v, span);
            }
        }
        return;
    }
    if cmd == "echo" && fb.name != "<top_level>" && words.len() >= 2 {
        let mut acc: Option<u16> = None;
        for &w in &words[1..] {
            let wt = node_text(w).trim();
            if matches!(wt, "-n" | "-e" | "-E" | "-ne" | "-en") {
                continue;
            }
            let v = lower_bash_word(fb, w);
            acc = Some(merge_bash_acc(fb, acc, v, span));
        }
        if let Some(res_v) = acc {
            emit_bash_stdout_return(fb, res_v, span);
        }
        return;
    }
    if cmd == "read" && words.len() >= 2 {
        let mut inline_redir: Option<u16> = None;
        for &rnode in &redirects {
            if let Some(rv) = extract_bash_input_redirect_var(fb, rnode) {
                inline_redir = Some(rv);
            }
        }
        let source_redir = inline_redir.or(fb.pending_bash_redir_var);
        let mut targets = Vec::new();
        let mut i = 1usize;
        while i < words.len() {
            let wt = node_text(words[i]).trim();
            if matches!(wt, "-d" | "-n" | "-N" | "-p" | "-t" | "-u" | "-i" | "-a") {
                i += 2;
                continue;
            }
            if wt.starts_with('-') {
                i += 1;
                continue;
            }
            if is_simple_ident(wt) {
                targets.push(wt);
            }
            i += 1;
        }
        for target in targets {
            let v = fb.get_or_alloc_var(target);
            if let Some(rv) = source_redir {
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst: v,
                        src1: rv,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(v, rv);
            } else {
                let mask = maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ;
                fb.emit(
                    MapleInst {
                        op: OP_SOURCE,
                        aux: 0,
                        dst: v,
                        src1: 0,
                        src2: 0,
                        imm: mask,
                    },
                    span,
                );
                fb.var_source_mask.insert(v, mask);
            }
        }
        return;
    }
    if cmd == "cat"
        && words
            .iter()
            .skip(1)
            .any(|w| unquote_string(node_text(*w).trim()) == "/dev/stdin")
    {
        let dst = fb.alloc_tmp();
        let mask = maple_abi::BIT_HTTP_BODY | maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ;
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
        return;
    }
    if matches!(cmd, "sqlite3" | "mysql" | "psql") && words.len() >= 2 {
        let mut i = 1usize;
        while i < words.len() {
            let wt = node_text(words[i]).trim();
            if matches!(wt, "-c" | "-e" | "--execute" | "--command") && i + 1 < words.len() {
                let v = lower_bash_word(fb, words[i + 1]);
                emit_sink_inst(fb, 1, HAZ_SQLI, Some("sql"), v, span);
                i += 2;
                continue;
            }
            if matches!(wt, "-u" | "-p" | "-h" | "-P" | "-d" | "-U" | "-D" | "-f") {
                i += 2;
                continue;
            }
            if wt.starts_with('-') {
                i += 1;
                continue;
            }
            let v = lower_bash_word(fb, words[i]);
            if !fb.var_const_str.contains_key(&v) {
                emit_sink_inst(fb, 1, HAZ_SQLI, Some("sql"), v, span);
            }
            i += 1;
        }
        return;
    }
    if matches!(cmd, "curl" | "wget") && words.len() >= 2 {
        let mut i = 1usize;
        while i < words.len() {
            let wt = node_text(words[i]).trim();
            if matches!(
                wt,
                "-X" | "-H"
                    | "-d"
                    | "-o"
                    | "-O"
                    | "-A"
                    | "-u"
                    | "-m"
                    | "-T"
                    | "--request"
                    | "--header"
                    | "--data"
                    | "--data-raw"
                    | "--data-binary"
                    | "--output"
                    | "--output-document"
                    | "--max-time"
                    | "--connect-timeout"
                    | "--user-agent"
            ) {
                i += 2;
                continue;
            }
            if wt == "-k"
                || wt == "--insecure"
                || wt == "--no-check-certificate"
                || (cmd == "curl"
                    && wt.starts_with('-')
                    && !wt.starts_with("--")
                    && wt.contains('k'))
            {
                fb.push_direct(
                    19,
                    span,
                    format!("TLS certificate verification disabled via `{cmd} {wt}`"),
                    wt,
                );
                i += 1;
                continue;
            }
            if wt.starts_with('-') {
                i += 1;
                continue;
            }
            let v = lower_bash_word(fb, words[i]);
            emit_sink_inst(fb, 5, HAZ_SSRF, None, v, span);
            i += 1;
        }
        return;
    }
    if cmd == "xmllint" && words.len() >= 2 {
        let mut has_xxe_flag = false;
        let mut xxe_targets: Vec<u16> = Vec::new();
        let mut i = 1usize;
        while i < words.len() {
            let wt = node_text(words[i]).trim();
            if wt == "--xpath" && i + 1 < words.len() {
                let v = lower_bash_word(fb, words[i + 1]);
                emit_sink_inst(fb, 9, HAZ_XPATHI, None, v, span);
                i += 2;
                continue;
            }
            if matches!(wt, "--noent" | "--loaddtd" | "--dtdattr") {
                has_xxe_flag = true;
                i += 1;
                continue;
            }
            if wt.starts_with('-') {
                i += 1;
                continue;
            }
            let v = lower_bash_word(fb, words[i]);
            xxe_targets.push(v);
            i += 1;
        }
        if has_xxe_flag {
            if !xxe_targets.is_empty() {
                for tv in xxe_targets {
                    emit_sink_inst(fb, 7, HAZ_XXE, None, tv, span);
                }
            } else {
                for &rnode in &redirects {
                    if let Some(rv) = extract_bash_input_redirect_var(fb, rnode) {
                        emit_sink_inst(fb, 7, HAZ_XXE, None, rv, span);
                    }
                }
            }
        }
        return;
    }
    if cmd == "ldapsearch" && words.len() >= 2 {
        let mut i = 1usize;
        while i < words.len() {
            let wt = node_text(words[i]).trim();
            if matches!(
                wt,
                "-H" | "-h" | "-p" | "-D" | "-w" | "-b" | "-s" | "-a" | "-l" | "-z" | "-f" | "-o"
            ) {
                i += 2;
                continue;
            }
            if wt.starts_with('-') {
                i += 1;
                continue;
            }
            let v = lower_bash_word(fb, words[i]);
            if !fb.var_const_str.contains_key(&v) {
                emit_sink_inst(fb, 8, HAZ_LDAPI, None, v, span);
            }
            i += 1;
        }
        return;
    }
    if matches!(
        cmd,
        "cat" | "head" | "tail" | "rm" | "cp" | "mv" | "source" | "."
    ) && words.len() >= 2
    {
        let mut i = 1usize;
        while i < words.len() {
            let wt = node_text(words[i]).trim();
            if matches!(cmd, "head" | "tail") && matches!(wt, "-n" | "-c") {
                i += 2;
                continue;
            }
            if wt.starts_with('-') {
                i += 1;
                continue;
            }
            let unq = unquote_string(wt);
            if matches!(
                unq.as_str(),
                "/dev/stdin" | "/dev/null" | "/dev/stdout" | "/dev/stderr"
            ) {
                i += 1;
                continue;
            }
            let v = lower_bash_word(fb, words[i]);
            if !fb.var_const_str.contains_key(&v) {
                emit_sink_inst(fb, 4, HAZ_PATH, None, v, span);
            }
            i += 1;
        }
    }
}

fn check_bash_direct_command(fb: &mut FnBuilder<'_>, words: &[String], span: (u32, u32)) {
    let Some(cmd_raw) = words.first() else {
        return;
    };
    let cmd = cmd_raw.rsplit('/').next().unwrap_or(cmd_raw);
    let args = &words[1..];
    // Weak hash (`rule_id = 17`, CWE-328): `md5sum`, `sha1sum`, `openssl dgst -md5/-sha1`
    if matches!(cmd, "md5sum" | "sha1sum" | "md5" | "shasum") {
        let is_safe_shasum = cmd == "shasum"
            && args
                .windows(2)
                .any(|w| w[0] == "-a" && matches!(w[1].as_str(), "256" | "384" | "512"));
        if !is_safe_shasum {
            fb.push_direct(
                17,
                span,
                format!("Weak cryptographic hash command `{cmd}`"),
                cmd,
            );
        }
        return;
    }
    if cmd == "openssl" && !args.is_empty() {
        let sub = args[0].to_ascii_lowercase();
        let rest: Vec<String> = args[1..].iter().map(|s| s.to_ascii_lowercase()).collect();
        if (sub == "dgst" || sub == "md5" || sub == "sha1")
            && (matches!(sub.as_str(), "md5" | "sha1")
                || rest.iter().any(|a| matches!(a.as_str(), "-md5" | "-sha1")))
        {
            fb.push_direct(
                17,
                span,
                "Weak cryptographic hash algorithm in `openssl dgst`".to_string(),
                "openssl",
            );
        }
        if sub == "enc"
            && rest.iter().any(|a| {
                matches!(
                    a.as_str(),
                    "-des" | "-des3" | "-des-ede" | "-des-ede3" | "-rc4" | "-rc2" | "-bf"
                ) || a.ends_with("-ecb")
            })
        {
            fb.push_direct(
                16,
                span,
                "Weak cipher or ECB mode in `openssl enc`".to_string(),
                "openssl",
            );
        }
        return;
    }
    // Overly permissive world-writable file permissions (`rule_id = 35`): `chmod 777`, `chmod 0777`,
    // `chmod 666`, `chmod 0666`, `chmod a+rwx`, `chmod -R 777` (NOT `755`/`644`/`600`!).
    if cmd == "chmod" {
        for a in args {
            let trimmed = a.trim();
            if trimmed.starts_with('-') {
                continue;
            }
            let al = trimmed.to_ascii_lowercase();
            let is_world_writable = matches!(
                al.as_str(),
                "777" | "0777" | "666" | "0666" | "a+rwx" | "ugo+rwx" | "o+w" | "a+w" | "a=rwx"
            );
            if is_world_writable {
                fb.push_direct(
                    35,
                    span,
                    format!("Overly permissive world-writable permissions via `chmod {trimmed}`"),
                    trimmed,
                );
            }
            break;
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

    // Command substitution `$(...)` / `` `...` ``:
    // 1. Direct security checks on every pipeline stage (`$(echo "$x" | md5sum)`, `$(curl -k ...)`).
    // 2. `basename -- "$data"` / `basename "$data"` -> Path traversal sanitizer (`HAZ_PATH`)!
    // 3. Stdin-reading command/pipeline -> tainted stdin/HTTP body source.
    // 4. Bash helper function invocation (`$(make_reader)`, `$(helper "$x")`) -> `OP_CALL_SUMMARY`.
    if let Some(sub_cmd) = inner
        .strip_prefix("$(")
        .and_then(|s| s.strip_suffix(')'))
        .or_else(|| inner.strip_prefix('`').and_then(|s| s.strip_suffix('`')))
    {
        for stage in sub_cmd.split('|') {
            let stoks = tokenize_bash_stage(stage.trim());
            let swords: Vec<String> = stoks.iter().map(|(s, _)| s.clone()).collect();
            check_bash_direct_command(fb, &swords, span);
            if let Some(first) = swords.first()
                && matches!(first.as_str(), "curl" | "wget")
            {
                for w in &swords[1..] {
                    if w == "-k"
                        || w == "--insecure"
                        || w == "--no-check-certificate"
                        || (first == "curl"
                            && w.starts_with('-')
                            && !w.starts_with("--")
                            && w.contains('k'))
                    {
                        fb.push_direct(
                            19,
                            span,
                            format!("TLS certificate verification disabled via `{first} {w}`"),
                            w,
                        );
                    }
                }
            }
        }
        let first_stage = split_bash_first_pipeline_stage(sub_cmd);
        let stage_tokens = tokenize_bash_stage(first_stage);
        // `basename -- "$data"` / `basename "$data"`: strips directory traversal components (`HAZ_PATH`)!
        if stage_tokens.first().is_some_and(|(tok, is_sq)| {
            !*is_sq && (tok == "basename" || tok.ends_with("/basename"))
        }) {
            let mut idx = 1usize;
            while idx < stage_tokens.len() {
                let (ref tok, is_sq) = stage_tokens[idx];
                if !is_sq && tok == "--" {
                    idx += 1;
                    break;
                }
                if !is_sq && tok == "-s" {
                    idx += 2;
                    continue;
                }
                if !is_sq && tok.starts_with('-') {
                    idx += 1;
                    continue;
                }
                break;
            }
            if let Some((arg_raw, is_sq)) = stage_tokens.get(idx) {
                let src_v = if *is_sq {
                    fb.emit_const_str(arg_raw, span)
                } else {
                    lower_bash_value(fb, arg_raw, span)
                };
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst,
                        src1: src_v,
                        src2: 0,
                        imm: HAZ_PATH,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, src_v);
                let cs = MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(b"/\\"));
                let mask_idx = fb.intern_charset_mask(cs);
                let narrowed = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_CHARSET_INTERSECT,
                        aux: 0,
                        dst: narrowed,
                        src1: dst,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
                fb.emit_copy_metadata(narrowed, dst);
                return narrowed;
            }
        }
        let parts: Vec<&str> = sub_cmd.split_whitespace().collect();
        if (parts.len() >= 2 && parts[0] == "cat" && parts[1] == "/dev/stdin")
            || is_bash_stdin_filter_stage(first_stage, &stage_tokens)
        {
            let dst = fb.alloc_tmp();
            let mask = maple_abi::BIT_HTTP_BODY | maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ;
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
        if let Some((cmd_tok, false)) = stage_tokens.first()
            && is_simple_ident(cmd_tok)
            && !is_bash_builtin_or_external_cmd(cmd_tok)
        {
            let mut arg_vars = Vec::new();
            for (arg_raw, is_sq) in &stage_tokens[1..] {
                let av = if *is_sq {
                    fb.emit_const_str(arg_raw, span)
                } else {
                    lower_bash_value(fb, arg_raw, span)
                };
                arg_vars.push(av);
            }
            let capped = arg_vars.len().min(MAPLE_MAX_PARAMS);
            let mut arg_param_map = [MAPLE_ARG_NONE; MAPLE_MAX_PARAMS];
            let mut arg_sanitize_mask = 0u64;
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
                    src1: u16::MAX,
                    src2: 0,
                    imm: u32::MAX as u64,
                },
                span,
            );
            let cs_idx = fb.call_sites.len();
            fb.call_sites.push(PendingCallSite {
                inst_idx: 0,
                block_idx: blk as u16,
                callee_raw: cmd_tok.clone(),
                receiver_name: None,
                receiver_type: None,
                method_name: cmd_tok.clone(),
                receiver_var: None,
                arg_vars,
                ret_var,
                arg_param_map,
                arg_sanitize_mask,
                ret_reaches_caller_ret: false,
                start_byte: span.0,
                end_byte: span.1,
                resolved_targets: Vec::new(),
                receiver_source_call: None,
                speculative_sink_insts: Vec::new(),
            });
            fb.call_locs.push((cs_idx, blk, local_off));
            fb.var_from_call.insert(ret_var, cs_idx);
            return ret_var;
        }
    }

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
        fb.var_source_mask.insert(dst, mask);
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
                    let mask = maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ;
                    fb.emit(
                        MapleInst {
                            op: OP_SOURCE,
                            aux: 0,
                            dst: src_v,
                            src1: 0,
                            src2: 0,
                            imm: mask,
                        },
                        span,
                    );
                    fb.var_source_mask.insert(src_v, mask);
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
                        let mask = maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ;
                        fb.emit(
                            MapleInst {
                                op: OP_SOURCE,
                                aux: 0,
                                dst: src_v,
                                src1: 0,
                                src2: 0,
                                imm: mask,
                            },
                            span,
                        );
                        fb.var_source_mask.insert(src_v, mask);
                        src_v
                    } else {
                        let vn = tok
                            .split([':', '-', '+', '=', '?', '/', '#', '%'])
                            .next()
                            .unwrap_or(tok)
                            .trim();
                        if catalog::is_cgi_http_env_var(vn) {
                            let src_v = fb.alloc_tmp();
                            let mask = maple_abi::BIT_HTTP_HEADER
                                | maple_abi::BIT_HTTP_PARAM
                                | ALL_INJECTION_HAZ;
                            fb.emit(
                                MapleInst {
                                    op: OP_SOURCE,
                                    aux: 0,
                                    dst: src_v,
                                    src1: 0,
                                    src2: 0,
                                    imm: mask,
                                },
                                span,
                            );
                            fb.var_source_mask.insert(src_v, mask);
                            src_v
                        } else {
                            fb.get_or_alloc_var(vn)
                        }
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
                    let vn = &inner[start..j];
                    let v = if catalog::is_cgi_http_env_var(vn) {
                        let src_v = fb.alloc_tmp();
                        let mask = maple_abi::BIT_HTTP_HEADER
                            | maple_abi::BIT_HTTP_PARAM
                            | ALL_INJECTION_HAZ;
                        fb.emit(
                            MapleInst {
                                op: OP_SOURCE,
                                aux: 0,
                                dst: src_v,
                                src1: 0,
                                src2: 0,
                                imm: mask,
                            },
                            span,
                        );
                        fb.var_source_mask.insert(src_v, mask);
                        src_v
                    } else {
                        fb.get_or_alloc_var(vn)
                    };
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
                    aux: MERGE_STR_CONCAT,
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

/// Emits `OP_RETURN` for Bash function stdout output (`printf` without `-v` / `echo`) WITHOUT
/// marking the current block terminated, so subsequent commands in the same Bash function still execute.
fn emit_bash_stdout_return(fb: &mut FnBuilder<'_>, ret_var: u16, span: (u32, u32)) {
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
}

/// Extracts Bash variable names referenced via `$var` / `${var...}` in `text`.
fn extract_bash_referenced_vars(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0usize;
    let mut in_single_quote = false;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\'' {
            in_single_quote = !in_single_quote;
            i += 1;
            continue;
        }
        if !in_single_quote && b == b'$' && i + 1 < bytes.len() {
            let next = bytes[i + 1];
            if next == b'{'
                && let Some(rel_end) = text[i + 2..].find('}')
            {
                let tok = &text[i + 2..i + 2 + rel_end];
                let name = tok
                    .split([':', '-', '+', '=', '?', '/', '#', '%'])
                    .next()
                    .unwrap_or(tok)
                    .trim();
                if is_simple_ident(name) && !out.iter().any(|s| s == name) {
                    out.push(name.to_string());
                }
                i += 3 + rel_end;
                continue;
            }
            if next.is_ascii_alphabetic() || next == b'_' {
                let start = i + 1;
                let mut j = start;
                while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                    j += 1;
                }
                let name = &text[start..j];
                if !out.iter().any(|s| s == name) {
                    out.push(name.to_string());
                }
                i = j;
                continue;
            }
        }
        i += 1;
    }
    out
}

/// Seeds Bash dynamic-scope variables from an enclosing scope's tainted variables into `fb`
/// whenever they are referenced inside `body`.
fn seed_bash_dynamic_scope_vars(
    fb: &mut FnBuilder<'_>,
    enclosing_taint: &HashMap<String, u64>,
    body: NodeRef<'_, '_>,
    span: (u32, u32),
) {
    for vn in extract_bash_referenced_vars(node_text(body)) {
        if let Some(&mask) = enclosing_taint.get(&vn)
            && mask != 0
        {
            let v = fb.get_or_alloc_var(&vn);
            fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst: v,
                    src1: 0,
                    src2: 0,
                    imm: mask,
                },
                span,
            );
            fb.var_source_mask.insert(v, mask);
        }
    }
}

/// Extracts the first pipeline stage of a Bash command substitution respecting single/double quotes.
fn split_bash_first_pipeline_stage(cmd: &str) -> &str {
    let bytes = cmd.as_bytes();
    let mut in_sq = false;
    let mut in_dq = false;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\\' && !in_sq {
            i += 2;
            continue;
        }
        if b == b'\'' && !in_dq {
            in_sq = !in_sq;
        } else if b == b'"' && !in_sq {
            in_dq = !in_dq;
        } else if !in_sq && !in_dq && b == b'|' {
            return cmd[..i].trim();
        }
        i += 1;
    }
    cmd.trim()
}

/// Tokenizes a single Bash pipeline stage into `(token, was_single_quoted)` pairs.
fn tokenize_bash_stage(stage: &str) -> Vec<(String, bool)> {
    let mut out = Vec::new();
    let bytes = stage.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= bytes.len() {
            break;
        }
        if bytes[i] == b'\'' {
            let start = i + 1;
            i += 1;
            while i < bytes.len() && bytes[i] != b'\'' {
                i += 1;
            }
            out.push((stage[start..i].to_string(), true));
            if i < bytes.len() {
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'"' {
            let start = i;
            i += 1;
            while i < bytes.len() && bytes[i] != b'"' {
                if bytes[i] == b'\\' && i + 1 < bytes.len() {
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if i < bytes.len() {
                i += 1;
            }
            out.push((stage[start..i].to_string(), false));
            continue;
        }
        let start = i;
        while i < bytes.len() && !bytes[i].is_ascii_whitespace() {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                i += 2;
            } else {
                i += 1;
            }
        }
        out.push((stage[start..i].to_string(), false));
    }
    out
}

/// Returns true if the first stage of a Bash command substitution is a stdin-reading filter
/// (`tr`, `grep`, `sed`, `awk`, `cut`, `jq`, `cat`, `head`, `tail`) with NO unquoted `$var`
/// reference and NO regular file path operand.
fn is_bash_stdin_filter_stage(stage: &str, tokens: &[(String, bool)]) -> bool {
    let Some((cmd, false)) = tokens.first() else {
        return false;
    };
    let cmd = cmd.as_str();
    if !matches!(
        cmd,
        "tr" | "grep"
            | "egrep"
            | "fgrep"
            | "sed"
            | "awk"
            | "gawk"
            | "mawk"
            | "cut"
            | "jq"
            | "cat"
            | "head"
            | "tail"
    ) {
        return false;
    }
    // If an unquoted `$var` / `$1` is already referenced in the first stage, let variable
    // propagation handle it rather than synthesizing a fresh stdin source.
    for (tok, is_sq) in &tokens[1..] {
        if !*is_sq && tok.contains('$') {
            return false;
        }
    }
    // Check for explicit file redirection `< file` (allow `/dev/stdin`, reject regular files).
    if stage.contains('<') && !stage.contains("/dev/stdin") {
        return false;
    }
    let is_stdin_operand = |t: &str| matches!(t, "-" | "/dev/stdin");
    match cmd {
        // `tr` never takes file operands — it always reads stdin.
        "tr" => true,
        "cat" => {
            let mut has_file = false;
            for (tok, is_sq) in &tokens[1..] {
                if !*is_sq && tok.starts_with('-') && tok != "-" {
                    continue;
                }
                if !is_stdin_operand(tok) {
                    has_file = true;
                    break;
                }
            }
            !has_file
        }
        "head" | "tail" => {
            let mut i = 1usize;
            while i < tokens.len() {
                let (tok, is_sq) = &tokens[i];
                if !*is_sq && matches!(tok.as_str(), "-n" | "-c") {
                    i += 2;
                    continue;
                }
                if !*is_sq && tok.starts_with('-') && tok != "-" {
                    i += 1;
                    continue;
                }
                if !is_stdin_operand(tok) {
                    return false;
                }
                i += 1;
            }
            true
        }
        "cut" => {
            let mut i = 1usize;
            while i < tokens.len() {
                let (tok, is_sq) = &tokens[i];
                if !*is_sq && matches!(tok.as_str(), "-d" | "-f" | "-c" | "-b") {
                    i += 2;
                    continue;
                }
                if !*is_sq && tok.starts_with('-') && tok != "-" {
                    i += 1;
                    continue;
                }
                if !is_stdin_operand(tok) {
                    return false;
                }
                i += 1;
            }
            true
        }
        "grep" | "egrep" | "fgrep" => {
            let mut has_pattern = false;
            let mut i = 1usize;
            while i < tokens.len() {
                let (tok, is_sq) = &tokens[i];
                if !*is_sq && tok == "-e" {
                    has_pattern = true;
                    i += 2;
                    continue;
                }
                if !*is_sq && matches!(tok.as_str(), "-f" | "-m" | "-A" | "-B" | "-C") {
                    if tok == "-f" {
                        has_pattern = true;
                    }
                    i += 2;
                    continue;
                }
                if !*is_sq && tok.starts_with('-') && tok != "-" {
                    i += 1;
                    continue;
                }
                if !has_pattern {
                    has_pattern = true;
                    i += 1;
                    continue;
                }
                if !is_stdin_operand(tok) {
                    return false;
                }
                i += 1;
            }
            true
        }
        "sed" => {
            let mut has_script = false;
            let mut i = 1usize;
            while i < tokens.len() {
                let (tok, is_sq) = &tokens[i];
                if !*is_sq && matches!(tok.as_str(), "-e" | "-f") {
                    has_script = true;
                    i += 2;
                    continue;
                }
                if !*is_sq && tok.starts_with('-') && tok != "-" {
                    i += 1;
                    continue;
                }
                if !has_script {
                    has_script = true;
                    i += 1;
                    continue;
                }
                if !is_stdin_operand(tok) {
                    return false;
                }
                i += 1;
            }
            true
        }
        "awk" | "gawk" | "mawk" => {
            let mut has_prog = false;
            let mut i = 1usize;
            while i < tokens.len() {
                let (tok, is_sq) = &tokens[i];
                if !*is_sq && matches!(tok.as_str(), "-F" | "-v" | "-f") {
                    if tok == "-f" {
                        has_prog = true;
                    }
                    i += 2;
                    continue;
                }
                if !*is_sq && tok.starts_with('-') && tok != "-" {
                    i += 1;
                    continue;
                }
                if !has_prog {
                    has_prog = true;
                    i += 1;
                    continue;
                }
                if !is_stdin_operand(tok) {
                    return false;
                }
                i += 1;
            }
            true
        }
        "jq" => {
            let mut has_filter = false;
            let mut i = 1usize;
            while i < tokens.len() {
                let (tok, is_sq) = &tokens[i];
                if !*is_sq && matches!(tok.as_str(), "--arg" | "--argjson") {
                    i += 3;
                    continue;
                }
                if !*is_sq && matches!(tok.as_str(), "-f" | "--from-file") {
                    has_filter = true;
                    i += 2;
                    continue;
                }
                if !*is_sq && tok.starts_with('-') && tok != "-" {
                    i += 1;
                    continue;
                }
                if !has_filter {
                    has_filter = true;
                    i += 1;
                    continue;
                }
                if !is_stdin_operand(tok) {
                    return false;
                }
                i += 1;
            }
            true
        }
        _ => false,
    }
}

/// Returns true if `cmd` is a standard shell builtin or external utility rather than a
/// user-defined Bash helper function.
fn is_bash_builtin_or_external_cmd(cmd: &str) -> bool {
    matches!(
        cmd,
        "echo"
            | "printf"
            | "tr"
            | "grep"
            | "egrep"
            | "fgrep"
            | "sed"
            | "awk"
            | "gawk"
            | "mawk"
            | "cut"
            | "jq"
            | "cat"
            | "head"
            | "tail"
            | "sort"
            | "uniq"
            | "wc"
            | "ls"
            | "date"
            | "uname"
            | "pwd"
            | "basename"
            | "dirname"
            | "mktemp"
            | "id"
            | "whoami"
            | "hostname"
            | "true"
            | "false"
            | "test"
            | "expr"
            | "seq"
            | "env"
            | "printenv"
            | "readlink"
            | "realpath"
            | "base64"
            | "rev"
            | "xargs"
            | "find"
            | "curl"
            | "wget"
            | "python"
            | "python3"
            | "perl"
            | "ruby"
            | "node"
            | "sh"
            | "bash"
            | "eval"
            | "sqlite3"
            | "mysql"
            | "psql"
    )
}

/// Lowers a C++ `condition_declaration` (`if (FILE *_fp = std::fopen(...))`) by binding the
/// declared variable to its initializer expression and returning the variable's slot ID.
fn lower_cpp_condition_decl(
    fb: &mut FnBuilder<'_>,
    decl: NodeRef<'_, '_>,
    depth: u32,
) -> Option<u16> {
    let span = node_span(decl);
    let kids: Vec<_> = decl
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    if let Some(eq_pos) = kids.iter().position(|k| node_text(*k).trim() == "=")
        && eq_pos > 0
        && let Some(&rhs) = kids.get(eq_pos + 1)
    {
        let lhs_decl = kids[eq_pos - 1];
        if let Some(id) = find_first(lhs_decl, is_ident_node) {
            lower_assign_pair(fb, id, "=", rhs, span, depth);
            return Some(fb.get_or_alloc_var(node_text(id).trim()));
        }
    }
    if let Some(init_node) = find_first(decl, |n| n.kind() == "init_declarator")
        && lower_assignment_or_decl(fb, init_node, depth)
        && let Some(id) = find_first(init_node, is_ident_node)
    {
        return Some(fb.get_or_alloc_var(node_text(id).trim()));
    }
    None
}

/// Extracts ordered tuple binding slots from a Rust tuple pattern `(a, _, mut b)` ->
/// `Some(vec![Some("a"), None, Some("b")])`. Returns `None` for non-tuple patterns.
fn extract_rust_tuple_pattern_slots(pat: NodeRef<'_, '_>) -> Option<Vec<Option<String>>> {
    let inner = find_first(pat, |n| n.kind() == "tuple_pattern")?;
    let mut elem_nodes: Vec<NodeRef<'_, '_>> = Vec::new();
    let mut stack = vec![inner];
    while let Some(cur) = stack.pop() {
        let k = cur.kind();
        let t = node_text(cur).trim();
        if matches!(t, "(" | ")" | "," | "") {
            continue;
        }
        if matches!(
            k,
            "tuple_pattern" | "tuple_pattern_tail" | "pattern_list" | "patterns"
        ) || is_list_spine(k)
        {
            push_children_rev(&mut stack, cur);
            continue;
        }
        elem_nodes.push(cur);
    }
    if elem_nodes.len() < 2 {
        return None;
    }
    let mut slots = Vec::with_capacity(elem_nodes.len());
    for elem in elem_nodes {
        let txt = node_text(elem).trim();
        if txt == "_" {
            slots.push(None);
        } else {
            let idents = extract_rust_pattern_idents(elem);
            slots.push(idents.into_iter().next());
        }
    }
    Some(slots)
}

/// Extracts ordered tuple expression element nodes from a Rust tuple literal `(expr1, expr2, ...)`.
fn extract_rust_tuple_expr_elements<'t, 'g>(rhs: NodeRef<'t, 'g>) -> Option<Vec<NodeRef<'t, 'g>>> {
    let unwrapped = unwrap_transparent_expr(rhs);
    if unwrapped.kind() != "tuple_expression" {
        return None;
    }
    let mut out: Vec<NodeRef<'t, 'g>> = Vec::new();
    let mut stack = vec![unwrapped];
    while let Some(cur) = stack.pop() {
        let k = cur.kind();
        let t = node_text(cur).trim();
        if matches!(t, "(" | ")" | "," | "") {
            continue;
        }
        if matches!(
            k,
            "tuple_expression"
                | "tuple_expression_tail"
                | "tuple_expression_elements"
                | "tuple_items"
                | "tuple_suffix"
        ) || is_list_spine(k)
        {
            push_children_rev(&mut stack, cur);
            continue;
        }
        out.push(cur);
    }
    (out.len() >= 2).then_some(out)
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
        | "statement_expression"
        | "short_var_declaration"
        | "condition_short_var_declaration"
        | "assignment_statement" => {
            let kids: Vec<_> = node
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if kids.len() < 3 {
                return false;
            }
            let Some(op_pos) = kids.iter().position(|k| {
                let op = node_text(*k).trim();
                op.ends_with('=') && !matches!(op, "==" | "===" | "!=" | "!==" | "<=" | ">=")
            }) else {
                return false;
            };
            if op_pos == 0 || op_pos + 1 >= kids.len() {
                return false;
            }
            let op = node_text(kids[op_pos]).trim();
            if op_pos == 1 && kids.len() == 3 {
                lower_assign_pair(fb, kids[0], op, kids[2], span, depth);
                return true;
            }
            // Go multi-LHS short-var decl / assignment flattened into siblings:
            // `[lhs0, ",", lhs1..., ":=" | "=", rhs0, ("," rhs1...)]`
            let mut lhs_nodes: Vec<NodeRef<'_, '_>> = Vec::new();
            for &ch in &kids[..op_pos] {
                if node_text(ch).trim() == "," {
                    continue;
                }
                if ch.kind().ends_with("_list") {
                    for sub in ch.children() {
                        let st = node_text(sub).trim();
                        if !st.is_empty() && st != "," {
                            lhs_nodes.push(sub);
                        }
                    }
                } else {
                    lhs_nodes.push(ch);
                }
            }
            let mut rhs_nodes: Vec<NodeRef<'_, '_>> = Vec::new();
            for &ch in &kids[op_pos + 1..] {
                if node_text(ch).trim() == "," {
                    continue;
                }
                if ch.kind().ends_with("_list") {
                    for sub in ch.children() {
                        let st = node_text(sub).trim();
                        if !st.is_empty() && st != "," {
                            rhs_nodes.push(sub);
                        }
                    }
                } else {
                    rhs_nodes.push(ch);
                }
            }
            if rhs_nodes.is_empty() || lhs_nodes.is_empty() {
                return false;
            }
            if lhs_nodes.len() == rhs_nodes.len() {
                for (ln, rn) in lhs_nodes.into_iter().zip(rhs_nodes) {
                    if node_text(ln).trim() == "_" {
                        let _ = lower_expr(fb, rn, depth + 1);
                    } else {
                        lower_assign_pair(fb, ln, op, rn, span, depth);
                    }
                }
                return true;
            }
            // Multi-value return (`rawBytes, _ := io.ReadAll(r.Body)`, `v, ok := m[k]`, `val, err := fn(x)`)
            let rhs_expr = rhs_nodes[0];
            let rhs_var = lower_expr(fb, rhs_expr, depth + 1);
            let lhs0_txt = node_text(lhs_nodes[0]).trim();
            if lhs0_txt != "_" && is_simple_ident(lhs0_txt) {
                let dst0 = fb.get_or_alloc_var(lhs0_txt);
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst: dst0,
                        src1: rhs_var,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst0, rhs_var);
            }
            if let Some(&lhs1) = lhs_nodes.get(1) {
                let lhs1_txt = node_text(lhs1).trim();
                if lhs1_txt != "_" && is_simple_ident(lhs1_txt) {
                    let dst1 = fb.get_or_alloc_var(lhs1_txt);
                    let unwrapped_rhs = unwrap_transparent_expr(rhs_expr);
                    if let Some((map_node, key_node)) = decompose_subscript(unwrapped_rhs) {
                        let map_txt = node_text(map_node).trim();
                        let map_var = if is_simple_ident(map_txt) {
                            fb.get_or_alloc_var(map_txt)
                        } else {
                            lower_container_target(fb, map_node, depth + 1)
                        };
                        if let Some((key_v, _, _)) = resolve_guarded_target(fb, key_node) {
                            fb.var_map_membership.insert(dst1, (map_var, key_v));
                        }
                    }
                    if let Some(&ev) = fb.var_err_validator.get(&rhs_var) {
                        fb.var_err_validator.insert(dst1, ev);
                    }
                }
            }
            true
        }
        "variable_declarator" | "var_decl" | "var_spec" | "const_spec" => {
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
                // Exact element-wise Rust tuple pattern destructuring:
                // `let (a, b) = (expr1, expr2);` -> bind `a = expr1`, `b = expr2` individually!
                if let (Some(slots), Some(elems)) = (
                    extract_rust_tuple_pattern_slots(pat),
                    extract_rust_tuple_expr_elements(r),
                ) && slots.len() == elems.len()
                {
                    for (slot, elem_node) in slots.into_iter().zip(elems) {
                        let ev = lower_expr(fb, elem_node, depth + 1);
                        if let Some(name) = slot {
                            let dst = fb.get_or_alloc_var(&name);
                            fb.emit(
                                MapleInst {
                                    op: OP_COPY,
                                    aux: 0,
                                    dst,
                                    src1: ev,
                                    src2: 0,
                                    imm: 0,
                                },
                                span,
                            );
                            fb.emit_copy_metadata(dst, ev);
                        }
                    }
                    return true;
                }
                let bound = extract_rust_pattern_idents(pat);
                if bound.len() > 1
                    || (bound.len() == 1
                        && find_first(pat, |n| n.kind() == "tuple_pattern").is_some())
                {
                    // Non-literal tuple / struct destructuring: `let (a, b) = expr;` or `let (_, b) = expr;`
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
        "condition_declaration" if is_c_or_cpp(fb.language) => {
            lower_cpp_condition_decl(fb, node, depth).is_some()
        }
        "init_declarator" => {
            let kids: Vec<_> = node.children().collect();
            if kids.len() >= 3 && node_text(kids[1]).trim() == "=" {
                if let Some(id) = find_first(kids[0], is_ident_node) {
                    lower_assign_pair(fb, id, "=", kids[2], span, depth);
                    try_register_c_stack_array(fb, kids[0], Some(kids[2]), span);
                    return true;
                }
            } else if let Some(opt_init) = child_of_kind(node, "optional_initializer") {
                let rhs = child_of_kind(opt_init, "initializer_value")
                    .or_else(|| opt_init.children().nth(1));
                if let (Some(id), Some(r)) = (find_first(kids[0], is_ident_node), rhs) {
                    lower_assign_pair(fb, id, "=", r, span, depth);
                    try_register_c_stack_array(fb, kids[0], Some(r), span);
                    return true;
                }
            }
            if !kids.is_empty() && try_register_c_stack_array(fb, kids[0], None, span).is_some() {
                return true;
            }
            false
        }
        "for_init" | "for_initializer" | "for_declarator_list" => {
            let kids: Vec<_> = node
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            let mut lowered_any = false;
            if let Some(decl_list) = child_of_kind(node, "for_declarator_list") {
                lowered_any |= lower_assignment_or_decl(fb, decl_list, depth + 1);
            }
            if let Some(opt_init) = child_of_kind(node, "optional_initializer") {
                let rhs = child_of_kind(opt_init, "initializer_value")
                    .or_else(|| opt_init.children().nth(1));
                let decl = child_of_kind(node, "for_declarator")
                    .or_else(|| kids.iter().rev().nth(1).copied());
                if let (Some(d), Some(r)) = (decl, rhs)
                    && let Some(id) = find_first(d, is_ident_node)
                {
                    lower_assign_pair(fb, id, "=", r, span, depth);
                    return true;
                }
            } else if !lowered_any
                && let Some(eq_pos) = kids.iter().position(|k| node_text(*k).trim() == "=")
                && eq_pos > 0
                && let Some(&rhs) = kids.get(eq_pos + 1)
                && let Some(id) = find_first(kids[eq_pos - 1], is_ident_node)
            {
                lower_assign_pair(fb, id, "=", rhs, span, depth);
                return true;
            }
            lowered_any
        }
        "unresolved_init_declarator" | "unresolved_array_declarator" | "array_declarator"
            if is_c_or_cpp(fb.language) =>
        {
            let kids: Vec<_> = node
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if let Some(eq_pos) = kids.iter().position(|k| node_text(*k).trim() == "=")
                && eq_pos > 0
                && let Some(&rhs) = kids.get(eq_pos + 1)
                && let Some(id) = find_first(kids[0], is_ident_node)
            {
                lower_assign_pair(fb, id, "=", rhs, span, depth);
                try_register_c_stack_array(fb, kids[0], Some(rhs), span);
                return true;
            }
            if try_register_c_stack_array(fb, node, None, span).is_some() {
                return true;
            }
            false
        }
        "variable_assignment" => {
            let raw = node_text(node).trim();
            lower_bash_assign_str(fb, raw, span)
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
    //    In C/C++, also emits pointer deref checks (`TS_MAYBE_NULL`/`TS_FREED`) and hardware
    //    `OP_INT_CHECK(INT_CHECK_IN_BOUNDS)` write bounds checks (`rule_id = 26`).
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
        if is_c_or_cpp(fb.language) {
            let idx_var = lower_expr(fb, key_node, depth + 1);
            emit_c_deref_checks(fb, obj_var, !fb.stack_array_vars.contains(&obj_var), span);
            emit_c_subscript_bounds_check(fb, obj_var, idx_var, true, span);
            // Storing a heap pointer into an array element escapes ownership (prevents CWE-401 FP).
            if fb.heap_alloc_vars.contains(&rhs_var) {
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst: rhs_var,
                        src1: 0,
                        src2: 0,
                        imm: TS_ALLOCATED,
                    },
                    span,
                );
            }
            if let Some(sk) = extract_static_key_bytes(key_node) {
                // `s[0] = '\0'` or `s[0] = 0` truncates C string `s` to empty -> clear taint!
                if sk == "0" && matches!(rhs_text, "'\\0'" | "0" | "'\\x00'") {
                    fb.emit(
                        MapleInst {
                            op: OP_KILL,
                            aux: 0,
                            dst: obj_var,
                            src1: 0,
                            src2: 0,
                            imm: pack_const_str(fnv1a_56(b"")) as u64,
                        },
                        span,
                    );
                    fb.var_const_str.insert(obj_var, String::new());
                    fb.var_template_str.remove(&obj_var);
                    fb.var_source_mask.remove(&obj_var);
                }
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
                fb.emit(
                    MapleInst {
                        op: OP_STORE_KEY,
                        aux: 0,
                        dst: obj_var,
                        src1: idx_var,
                        src2: rhs_var,
                        imm: 0,
                    },
                    span,
                );
            }
            return;
        }
        emit_store_key_node(fb, obj_var, key_node, rhs_var, span, depth + 1);
        return;
    }

    // 1b. C/C++ pointer dereference assignment LHS: `*p = val` -> null & UAF checks!
    if is_c_or_cpp(fb.language) && lhs_text.starts_with('*') {
        let unwrapped_lhs = unwrap_transparent_expr(lhs);
        let lhs_kids: Vec<_> = unwrapped_lhs
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        let ptr_var = if lhs_kids.len() == 2 && node_text(lhs_kids[0]).trim() == "*" {
            lower_expr(fb, lhs_kids[1], depth + 1)
        } else {
            let inner_name = lhs_text.trim_start_matches('*').trim();
            fb.get_or_alloc_var(inner_name)
        };
        // Writing `*p = NULL` / `*p = 0` / `*p = nullptr` clears a dangling pointer (e.g. after `free(*p)`):
        // skip `TS_FREED` UAF check and clear `TS_FREED` on `ptr_var`.
        if matches!(rhs_text, "NULL" | "0" | "nullptr") {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_CLEAR,
                    dst: ptr_var,
                    src1: 0,
                    src2: 0,
                    imm: TS_FREED,
                },
                span,
            );
        } else {
            emit_c_deref_checks(fb, ptr_var, true, span);
        }
        // Writing a local heap pointer to an out-parameter `*out = p` escapes ownership (CWE-401).
        if fb.heap_alloc_vars.contains(&rhs_var) {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_CLEAR,
                    dst: rhs_var,
                    src1: 0,
                    src2: 0,
                    imm: TS_ALLOCATED,
                },
                span,
            );
        }
        fb.emit(
            MapleInst {
                op: OP_STORE_KEY,
                aux: 1,
                dst: ptr_var,
                src1: 0,
                src2: rhs_var,
                imm: fnv1a_56(b"*"),
            },
            span,
        );
        return;
    }

    // 2. Field assignment: `obj.field = x` / `p->field = x` / `self.field = x` -> `OP_STORE_KEY`
    if let Some((obj_text, field_name)) = decompose_field_lhs(lhs_text) {
        if matches!(
            field_name.as_str(),
            "innerHTML" | "outerHTML" | "dangerouslySetInnerHTML"
        ) {
            emit_sink_inst(fb, 3, HAZ_XSS, Some("html"), rhs_var, span);
        }
        let obj_var = fb.get_or_alloc_var(&obj_text);
        fb.c_uninit_vars.remove(&obj_var);
        if is_c_or_cpp(fb.language) {
            if lhs_text.contains("->") {
                emit_c_deref_checks(fb, obj_var, true, span);
            }
            // Storing a local heap pointer into a struct field escapes ownership (CWE-401).
            if fb.heap_alloc_vars.contains(&rhs_var) {
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst: rhs_var,
                        src1: 0,
                        src2: 0,
                        imm: TS_ALLOCATED,
                    },
                    span,
                );
            }
        }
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
        // OOP command/query/filter/process property assignments (`cmd.CommandText = ...`,
        // `cmd.CommandText += ...`, `search.Filter = ...`, `cmd.Command = ...`,
        // `psi.Arguments = ...`): merge into receiver `obj_var` so 0-arg `ExecuteNonQuery()`,
        // `ExecuteReader()`, `ExecuteScalar()`, `FindOne()`, `FindAll()`, `Start()` fire cleanly!
        let field_lower = field_name.to_ascii_lowercase();
        if matches!(
            field_lower.as_str(),
            "commandtext"
                | "command"
                | "filter"
                | "selectcommand"
                | "arguments"
                | "filename"
                | "url"
                | "uri"
        ) {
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

    // 2b. Go multi-target assignment / short-var decl (`_, ok := allowed[x]`, `v, ok := m[k]`,
    //     `val, err := fn(x)`): bind each non-`_` LHS identifier cleanly and link comma-ok map
    //     membership (`ok -> (map_var, key_var)`) or validator error (`err -> validator`).
    if fb.language == "go" && lhs_text.contains(',') {
        let lhs_names: Vec<&str> = lhs_text.split(',').map(str::trim).collect();
        if lhs_names.len() == 2 && lhs_names.iter().all(|n| *n == "_" || is_simple_ident(n)) {
            if lhs_names[0] != "_" {
                let dst0 = fb.get_or_alloc_var(lhs_names[0]);
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst: dst0,
                        src1: rhs_var,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst0, rhs_var);
            }
            if lhs_names[1] != "_" {
                let dst1 = fb.get_or_alloc_var(lhs_names[1]);
                let unwrapped_rhs = unwrap_transparent_expr(rhs_expr);
                if let Some((map_node, key_node)) = decompose_subscript(unwrapped_rhs) {
                    let map_txt = node_text(map_node).trim();
                    let map_var = if is_simple_ident(map_txt) {
                        fb.get_or_alloc_var(map_txt)
                    } else {
                        lower_container_target(fb, map_node, depth + 1)
                    };
                    if let Some((key_v, _, _)) = resolve_guarded_target(fb, key_node) {
                        fb.var_map_membership.insert(dst1, (map_var, key_v));
                    }
                }
                if let Some(&ev) = fb.var_err_validator.get(&rhs_var) {
                    fb.var_err_validator.insert(dst1, ev);
                }
            }
            return;
        }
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
    // Any assignment initializes the variable (CWE-457)
    fb.c_uninit_vars.remove(&dst);
    if let Some(ty) = opt_ann_type {
        fb.record_var_type(var_name, ty);
    }
    if let Some(inferred_ty) = infer_type_from_rhs_text(rhs_text) {
        if inferred_ty.eq_ignore_ascii_case("ConfigParser") {
            fb.config_parser_vars.insert(dst);
        }
        fb.record_var_type(var_name, &inferred_ty);
    }
    if let Some(resolved_ty) = fb.var_resolved_type.get(&rhs_var).cloned() {
        fb.record_var_type(var_name, &resolved_ty);
    }
    if let Some(lambda_name) = fb.tmp_lambda_fn.get(&rhs_var).cloned() {
        let norm = normalize_var_name(fb.language, var_name);
        fb.var_lambda_fn.insert(norm, lambda_name);
    }
    // PHP numeric compound assignment (`$x += 0`, `$x -= 0`, `$x *= 1`, `$x /= 1`, `$x %= 1`):
    // note `.=` is string concatenation in PHP, whereas `+=`/`-=`/`*=`/`/=`/`%=` ALWAYS coerce to number!
    if matches!(fb.language, "php" | "php_only") && matches!(op, "+=" | "-=" | "*=" | "/=" | "%=") {
        let san_var = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_SANITIZE,
                aux: 0,
                dst: san_var,
                src1: dst,
                src2: 0,
                imm: ALL_INJECTION_HAZ,
            },
            span,
        );
        let num_cs = MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.eE"));
        let mask_idx = fb.intern_charset_mask(num_cs);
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
        let prev = fb.var_sanitize_mask.get(&dst).copied().unwrap_or(0);
        fb.var_sanitize_mask.insert(dst, prev | ALL_INJECTION_HAZ);
        fb.var_const_str.remove(&dst);
        fb.var_template_str.remove(&dst);
        return;
    }
    if matches!(op, "+=" | ".=") {
        if is_c_or_cpp(fb.language)
            && op == "+="
            && (fb.heap_alloc_vars.contains(&dst) || fb.c_ptr_vars.contains(&dst))
            && fb.var_const_int.get(&rhs_var) != Some(&0)
        {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: TS_PTR_OFFSET,
                },
                span,
            );
        } else {
            let is_str_append = op == ".="
                || (!fb.var_const_int.contains_key(&dst)
                    && !fb.var_const_int.contains_key(&rhs_var));
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: if is_str_append { MERGE_STR_CONCAT } else { 0 },
                    dst,
                    src1: dst,
                    src2: rhs_var,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, dst, rhs_var);
        }
    } else if matches!(op, "-=" | "*=" | "/=" | "%=") {
        if is_c_or_cpp(fb.language)
            && op == "-="
            && (fb.heap_alloc_vars.contains(&dst) || fb.c_ptr_vars.contains(&dst))
            && fb.var_const_int.get(&rhs_var) != Some(&0)
        {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: TS_PTR_OFFSET,
                },
                span,
            );
        }
        if is_c_or_cpp(fb.language) && matches!(op, "/=" | "%=") {
            fb.emit(
                MapleInst {
                    op: OP_INT_CHECK,
                    aux: INT_CHECK_NONZERO,
                    dst: 28,
                    src1: rhs_var,
                    src2: 0,
                    imm: HAZ_MEM_OOB,
                },
                span,
            );
        }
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
        // C/C++ CWE-401 overwrite leak & ownership transfer:
        // - If overwriting a local `heap_alloc_vars` pointer `p` with an unrelated RHS (not referencing `p`),
        //   check if the previous allocation is still un-freed (`TS_ALLOCATED`).
        // - If aliasing `q = p` (or storing into a global `g = p`), clear `TS_ALLOCATED` on `rhs_var`
        //   so only the new owner `q` is tracked (or escaped if global).
        if is_c_or_cpp(fb.language) {
            let norm_lhs = normalize_var_name(fb.language, var_name);
            let is_global_lhs = fb.file_ctx.file_global_vars.contains(&norm_lhs)
                && !fb.var_types.contains_key(&norm_lhs)
                && !fb.param_names.iter().any(|p| p == &norm_lhs);
            if fb.heap_alloc_vars.contains(&dst)
                && rhs_var != dst
                && !rhs_text.contains(var_name)
                && !matches!(rhs_text, "NULL" | "nullptr" | "0")
            {
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CHECK,
                        dst: 29,
                        src1: dst,
                        src2: 0,
                        imm: TS_ALLOCATED,
                    },
                    span,
                );
            }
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
            if fb.heap_alloc_vars.contains(&rhs_var) && rhs_var != dst {
                // Ownership transferred to `dst` (or escaped to global) — clear `rhs_var` AFTER copy!
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst: rhs_var,
                        src1: 0,
                        src2: 0,
                        imm: TS_ALLOCATED,
                    },
                    span,
                );
            }
            if is_global_lhs {
                fb.heap_alloc_vars.remove(&dst);
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst,
                        src1: 0,
                        src2: 0,
                        imm: TS_ALLOCATED,
                    },
                    span,
                );
            }
            // Explicitly clear `TS_FREED | TS_PTR_OFFSET` when reassigning a pointer to a fresh value
            // (`p = NULL;`, `p = malloc(...);`, `p = &x;`, `p = buf;`).
            if matches!(rhs_text, "NULL" | "nullptr" | "0")
                || rhs_text.starts_with('&')
                || rhs_text.starts_with("new ")
                || fb.stack_array_vars.contains(&rhs_var)
                || fb.var_buf_cap.contains_key(&rhs_var)
                || fb.maybe_null_vars.contains(&rhs_var)
            {
                let mut clear_ts = TS_FREED | TS_PTR_OFFSET;
                if matches!(rhs_text, "NULL" | "nullptr" | "0")
                    || rhs_text.starts_with('&')
                    || fb.stack_array_vars.contains(&rhs_var)
                {
                    clear_ts |= TS_ALLOCATED;
                }
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst,
                        src1: 0,
                        src2: 0,
                        imm: clear_ts,
                    },
                    span,
                );
            }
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
            // Replay dict-literal key entries onto `dst` so key-sensitive `OP_LOAD_KEY(dst, k)`
            // sees entries stored on the temporary created by `lower_dict_literal`!
            if let Some(entries) = fb.var_dict_entries.get(&rhs_var).cloned() {
                for (k, val_v) in entries {
                    fb.emit(
                        MapleInst {
                            op: OP_STORE_KEY,
                            aux: 1,
                            dst,
                            src1: 0,
                            src2: val_v,
                            imm: fnv1a_56(k.as_bytes()),
                        },
                        span,
                    );
                }
            }
        }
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

fn is_clean_const_var(fb: &FnBuilder<'_>, v: u16, raw_txt: &str) -> bool {
    if fb.var_source_mask.get(&v).copied().unwrap_or(0) != 0
        || fb.var_param_origin.contains_key(&v)
        || fb
            .var_template_str
            .get(&v)
            .is_some_and(|t| t.contains(TAINT_SENTINEL))
    {
        return false;
    }
    if fb.var_const_str.contains_key(&v) || fb.var_const_int.contains_key(&v) {
        return true;
    }
    let t = raw_txt.trim();
    !t.is_empty()
        && (is_const_literal_text(t)
            || matches!(
                t.to_ascii_lowercase().as_str(),
                "true" | "false" | "null" | "none" | "nil" | "undefined"
            ))
}

fn emit_store_key_node(
    fb: &mut FnBuilder<'_>,
    obj_var: u16,
    key_node: NodeRef<'_, '_>,
    val_var: u16,
    span: (u32, u32),
    depth: u32,
) {
    if !is_clean_const_var(fb, val_var, "") {
        fb.const_value_maps.remove(&obj_var);
    }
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
        // Go `type_conversion_expression` (`string(rawBytes)`, `[]byte(s)`, `int(x)`)
        if fb.language == "go"
            && kind == "type_conversion_expression"
            && kids.len() >= 4
            && node_text(kids[1]).trim() == "("
        {
            let conv_ty = node_text(kids[0]).trim();
            if matches!(
                conv_ty,
                "int"
                    | "int8"
                    | "int16"
                    | "int32"
                    | "int64"
                    | "uint"
                    | "uint8"
                    | "uint16"
                    | "uint32"
                    | "uint64"
                    | "uintptr"
                    | "float32"
                    | "float64"
                    | "bool"
            ) {
                let span = node_span(node);
                let inner_var = lower_expr(fb, kids[2], depth + 1);
                let san_var = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: san_var,
                        src1: inner_var,
                        src2: 0,
                        imm: ALL_INJECTION_HAZ,
                    },
                    span,
                );
                let prev = fb.var_sanitize_mask.get(&inner_var).copied().unwrap_or(0);
                fb.var_sanitize_mask
                    .insert(san_var, prev | ALL_INJECTION_HAZ);
                let num_cs = MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.eE"));
                let mask_idx = fb.intern_charset_mask(num_cs);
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
                if let Some(&p) = fb.var_param_origin.get(&inner_var) {
                    fb.var_param_origin.insert(dst, p);
                }
                fb.var_sanitize_mask.insert(dst, prev | ALL_INJECTION_HAZ);
                return dst;
            }
            node = kids[2];
            continue;
        }
        // Python keyword argument `key=val` inside call argument list -> unwrap to `val`
        if fb.language == "python"
            && kind == "argument"
            && kids.len() == 3
            && node_text(kids[1]).trim() == "="
        {
            node = kids[2];
            continue;
        }
        // Java / C / C# / PHP cast `(Type) expr` (e.g. `(String) map.get("keyB")`, `(int)$data`, `(string)$data`)
        if kids.len() == 4
            && node_text(kids[0]).trim() == "("
            && node_text(kids[2]).trim() == ")"
            && matches!(
                kind,
                "unary_not_pm"
                    | "cast_expression"
                    | "unary_expression"
                    | "s_unary_npm"
                    | "unary"
                    | "open_unary"
            )
        {
            if matches!(fb.language, "php" | "php_only") {
                let cast_ty = node_text(kids[1]).trim().to_ascii_lowercase();
                if matches!(
                    cast_ty.as_str(),
                    "int" | "integer" | "float" | "double" | "real" | "bool" | "boolean"
                ) {
                    let span = node_span(node);
                    let inner_var = lower_expr(fb, kids[3], depth + 1);
                    let san_var = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_SANITIZE,
                            aux: 0,
                            dst: san_var,
                            src1: inner_var,
                            src2: 0,
                            imm: ALL_INJECTION_HAZ,
                        },
                        span,
                    );
                    if let Some(&p) = fb.var_param_origin.get(&inner_var) {
                        fb.var_param_origin.insert(san_var, p);
                    }
                    let prev = fb.var_sanitize_mask.get(&inner_var).copied().unwrap_or(0);
                    fb.var_sanitize_mask
                        .insert(san_var, prev | ALL_INJECTION_HAZ);
                    let num_cs =
                        MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-."));
                    let mask_idx = fb.intern_charset_mask(num_cs);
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
                    fb.var_sanitize_mask.insert(dst, prev | ALL_INJECTION_HAZ);
                    return dst;
                }
            }
            node = kids[3];
            continue;
        }
        // PHP / C-style 2-child `cast_expression` (`["(int)", expr]`)
        if matches!(fb.language, "php" | "php_only") && kind == "cast_expression" && kids.len() == 2
        {
            let cast_ty = node_text(kids[0])
                .trim()
                .trim_matches(['(', ')'])
                .trim()
                .to_ascii_lowercase();
            if matches!(
                cast_ty.as_str(),
                "int" | "integer" | "float" | "double" | "real" | "bool" | "boolean"
            ) {
                let span = node_span(node);
                let inner_var = lower_expr(fb, kids[1], depth + 1);
                let san_var = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: san_var,
                        src1: inner_var,
                        src2: 0,
                        imm: ALL_INJECTION_HAZ,
                    },
                    span,
                );
                let prev = fb.var_sanitize_mask.get(&inner_var).copied().unwrap_or(0);
                fb.var_sanitize_mask
                    .insert(san_var, prev | ALL_INJECTION_HAZ);
                let num_cs = MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.eE"));
                let mask_idx = fb.intern_charset_mask(num_cs);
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
                if let Some(&p) = fb.var_param_origin.get(&inner_var) {
                    fb.var_param_origin.insert(dst, p);
                }
                fb.var_sanitize_mask.insert(dst, prev | ALL_INJECTION_HAZ);
                return dst;
            }
            node = kids[1];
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
        // Rust postfix `.await` (`[inner, ".", "await"]`) and try operator `?` (`[inner, "?"]`)
        if kids.len() == 3
            && node_text(kids[1]).trim() == "."
            && (kids[2].kind() == "keyword_await" || node_text(kids[2]).trim() == "await")
        {
            node = kids[0];
            continue;
        }
        if kids.len() == 2 && node_text(kids[1]).trim() == "?" {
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

    // 0a. Rust value-returning `if_expression` and `match_expression` / `bare_match_expression`
    if kind == "if_expression" || (fb.language == "rust" && kind == "if_statement") {
        return lower_if_expr(fb, node, span, depth);
    }
    if matches!(kind, "match_expression" | "bare_match_expression") {
        return lower_match_expr(fb, node, span, depth);
    }

    // 0b. Java `new Type[] { elem1, elem2 }` array creation with initializer -> tracked ordered list
    if matches!(
        kind,
        "array_creation_expression" | "new_expression" | "object_creation_expression"
    ) && let Some(arr_init) = find_first(node, |n| n.kind() == "array_initializer")
    {
        return lower_list_literal(fb, arr_init, span, depth);
    }

    // 0c. C/C++ `sizeof(...)`, C++ `delete` / `delete[]`, C++ `new T[N]`, and `NULL` / `nullptr`
    if is_c_or_cpp(fb.language) {
        if kind == "sizeof_expression" {
            if let Some(cap) = try_eval_c_sizeof_buf_cap(fb, node) {
                return fb.emit_const_int(cap, span);
            }
            return fb.emit_unknown_clean(span);
        }
        if fb.language == "cpp" && kind == "delete_expression" {
            if let Some(target) = node
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .last()
            {
                let ptr_var = lower_expr(fb, target, depth + 1);
                emit_c_free(fb, ptr_var, span);
            }
            return fb.emit_unknown_clean(span);
        }
        if fb.language == "cpp" && kind == "new_expression" {
            let dst = fb.emit_unknown_clean(span);
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: TS_ALLOCATED,
                },
                span,
            );
            fb.heap_alloc_vars.insert(dst);
            if let Some(lb) = txt.find('[')
                && let Some(rb) = txt[lb + 1..].find(']').map(|o| lb + 1 + o)
                && let Some(cap) = eval_c_const_int_expr(fb, &txt[lb + 1..rb])
                && cap > 0
            {
                let cap_var = fb.emit_const_int(cap, span);
                fb.var_buf_cap.insert(dst, (cap_var, cap));
            }
            return dst;
        }
        if matches!(txt, "NULL" | "nullptr")
            && !(txt == "nullptr" && fb.var_ids.contains_key("nullptr"))
        {
            let dst = fb.emit_const_int(0, span);
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: TS_MAYBE_NULL,
                },
                span,
            );
            fb.maybe_null_vars.insert(dst);
            return dst;
        }
        if txt.starts_with("sizeof") && txt[6..].trim_start().starts_with('(') && txt.ends_with(')')
        {
            if let Some(cap) = try_eval_c_sizeof_buf_cap(fb, node) {
                return fb.emit_const_int(cap, span);
            }
            // Do not flag uninitialized variables inside `sizeof(x)` (compile-time operator).
            let dst = fb.emit_unknown_clean(span);
            fb.c_unsigned_vars.insert(dst);
            return dst;
        }
    }

    // 0b. PHP / tagless PHP (`php_only`) backtick shell command & `include`/`require` expressions
    if matches!(fb.language, "php" | "php_only") {
        if kind == "shell_command_expression"
            || (txt.len() >= 2 && txt.starts_with('`') && txt.ends_with('`'))
        {
            let inner = &txt[1..txt.len() - 1];
            let raw_parts = extract_php_interpolations_parts(inner);
            if raw_parts
                .iter()
                .any(|p| matches!(p, RawInterpPart::Expr(_)))
            {
                let parts: Vec<StrPart> = raw_parts
                    .into_iter()
                    .map(|p| match p {
                        RawInterpPart::Const(s) => StrPart::Const(s),
                        RawInterpPart::Expr(ename) => {
                            StrPart::Var(lower_php_interp_var(fb, &ename, span))
                        }
                    })
                    .collect();
                let (acc, tpl) = emit_interleaved_str_parts(fb, &parts, span);
                fb.var_const_str.remove(&acc);
                fb.var_template_str.insert(acc, tpl);
                emit_sink_inst(fb, 2, HAZ_CMDI, Some("bash"), acc, span);
                return acc;
            }
            // Static backtick command (e.g. `` $data = `cat /tmp/foo`; ``) reads external output -> OP_SOURCE!
            let dst = fb.alloc_tmp();
            let mask = maple_abi::BIT_FILE_INPUT | ALL_INJECTION_HAZ;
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
        if kind == "include_expression" {
            let arg_node = node.children().find(|c| {
                let t = node_text(*c).trim();
                !t.is_empty()
                    && !matches!(
                        t.to_ascii_lowercase().as_str(),
                        "include" | "include_once" | "require" | "require_once"
                    )
            });
            if let Some(arg) = arg_node {
                let av = lower_expr(fb, arg, depth + 1);
                emit_sink_inst(fb, 4, HAZ_PATH, None, av, span);
                emit_sink_inst(fb, 10, HAZ_CODEI, None, av, span);
                return av;
            }
            return fb.emit_unknown_clean(span);
        }
    }

    // 1. Source expression check FIRST (e.g., `request.args["id"]`, `$_GET['q']`, `req.query.name`, `process.env.X`)
    if let Some(mask) = catalog::classify_source_expr(fb.language, txt)
        && decompose_call(node).is_none()
    {
        let mask = c_augment_source_mask(fb.language, mask);
        // For C/C++ `argv[i]` when `argv` is already seeded as a CLI source parameter, fall through
        // to step 6 (`OP_LOAD_KEY`) so dominating bounds/format guards on `argv[i]` persist!
        let use_seeded_argv = is_c_or_cpp(fb.language)
            && decompose_subscript(node)
                .is_some_and(|(obj_node, _)| node_text(obj_node).trim() == "argv")
            && fb
                .var_ids
                .get("argv")
                .is_some_and(|v| fb.var_source_mask.contains_key(v));
        if !use_seeded_argv {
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

    // 4. Inline Arrow Function / Java / Python / Rust / Go / PHP Closure Expression
    if fb.language == "rust" && matches!(kind, "unsafe_block_expression" | "block_expression") {
        let target = node
            .children()
            .find(|c| is_block_container(c.kind()))
            .unwrap_or(node);
        return lower_rust_block_value(fb, target, depth + 1)
            .unwrap_or_else(|| fb.emit_unknown_clean(span));
    }
    if matches!(
        kind,
        "arrow_function"
            | "lambda_expression"
            | "lambda"
            | "closure_expression"
            | "condition_closure_expression"
            | "function_literal"
            | "func_literal"
            | "anonymous_function"
    ) {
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
        // Python `config[section][option]` static `.properties`/`.ini` resolution
        if fb.language == "python"
            && let Some(props) = fb.file_ctx.resource_properties
            && let Some((cfg_node, sec_node)) =
                decompose_subscript(unwrap_transparent_expr(obj_node))
        {
            let cfg_txt = node_text(cfg_node).trim();
            let cfg_norm = normalize_var_name(fb.language, cfg_txt);
            let cfg_is_parser = fb
                .var_ids
                .get(&cfg_norm)
                .is_some_and(|v| fb.config_parser_vars.contains(v))
                || fb
                    .lookup_var_type(Some(cfg_txt))
                    .is_some_and(|t| t.to_ascii_lowercase().contains("configparser"))
                || cfg_txt.to_ascii_lowercase().contains("config");
            if cfg_is_parser
                && let (Some(sec), Some(opt)) = (
                    extract_static_key_bytes(sec_node),
                    extract_static_key_bytes(key_node),
                )
                && let Some(val) = props
                    .get(&format!("{sec}.{opt}"))
                    .or_else(|| props.get(&opt))
            {
                return fb.emit_const_str(val, span);
            }
        }
        // Python `globals()[name]` / `locals()[name]` dynamic class/function resolution
        if fb.language == "python" && matches!(node_text(obj_node).trim(), "globals()" | "locals()")
        {
            let key_var = lower_expr(fb, key_node, depth + 1);
            if let Some(cname) = fb
                .var_const_str
                .get(&key_var)
                .cloned()
                .or_else(|| extract_static_key_bytes(key_node))
            {
                let dst = fb.emit_unknown_clean(span);
                fb.var_dynamic_callee.insert(dst, cname);
                return dst;
            }
        }
        let obj_var = lower_container_target(fb, obj_node, depth + 1);
        if is_c_or_cpp(fb.language) {
            let idx_var = lower_expr(fb, key_node, depth + 1);
            emit_c_deref_checks(fb, obj_var, !fb.stack_array_vars.contains(&obj_var), span);
            emit_c_subscript_bounds_check(fb, obj_var, idx_var, false, span);
            let dst = fb.alloc_tmp();
            if let Some(sk) = extract_static_key_bytes(key_node) {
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
                fb.emit(
                    MapleInst {
                        op: OP_LOAD_KEY,
                        aux: 0,
                        dst,
                        src1: obj_var,
                        src2: idx_var,
                        imm: 0,
                    },
                    span,
                );
            }
            if let Some(&p) = fb.var_param_origin.get(&obj_var) {
                fb.var_param_origin.insert(dst, p);
            }
            if let Some(&sm) = fb.var_source_mask.get(&obj_var) {
                fb.var_source_mask.insert(dst, sm);
            }
            return dst;
        }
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
        // High-precision nullability check (`CWE-476`): subscripting a maybe-null value without null check
        // (e.g. JS `str.match(re)[1]`, Python `cursor.fetchone()[0]`) when not optional chaining `?.[`.
        if fb.maybe_null_vars.contains(&obj_var) && !txt.contains("?.[") {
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
        // Constant-value allowlist map/array lookup (`$allowed[$req['id']]`, `MAP[userKey]`):
        // every value in `obj_var` is a clean constant, so key taint MUST NOT propagate into result!
        if fb.const_value_maps.contains(&obj_var) {
            if let Some(sk) = extract_static_key_bytes(key_node)
                && let Some(entries) = fb.var_dict_entries.get(&obj_var)
                && let Some((_, val_v)) = entries.iter().find(|(k, _)| k == &sk)
                && let Some(cs) = fb.var_const_str.get(val_v).cloned()
            {
                return fb.emit_const_str(&cs, span);
            }
            return fb.emit_unknown_clean(span);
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

    // 9. Dictionary / Object / Go Map / PHP Associative Array literal (`{"a": x}`, `['a' => 'safe']`, `map[string]bool{...}`)
    if matches!(
        kind,
        "dict" | "dictionary" | "object" | "object_literal" | "map_literal"
    ) || (matches!(kind, "composite_literal" | "named_composite_literal")
        && txt.contains('{')
        && txt.contains(':'))
        || (txt.starts_with('{') && txt.ends_with('}') && txt.contains(':'))
        || (matches!(fb.language, "php" | "php_only")
            && txt.contains("=>")
            && ((txt.starts_with('[') && txt.ends_with(']'))
                || matches!(kind, "array_creation_expression" | "array_literal")))
    {
        return lower_dict_literal(fb, node, span, depth);
    }

    // 10. List / Array / Tuple literal (`[a, b]`, `(a, b)`, `{a, b}`, `[]`)
    if matches!(
        kind,
        "list"
            | "array"
            | "array_literal"
            | "array_initializer"
            | "tuple"
            | "tuple_expression"
            | "tuple_items"
            | "list_literal"
            | "set"
    ) || (txt.starts_with('[') && txt.ends_with(']') && (txt == "[]" || !txt.starts_with("[]")))
    {
        return lower_list_literal(fb, node, span, depth);
    }

    // 11. Simple identifier
    if is_ident_kind(kind) || is_simple_ident(txt.trim_start_matches('$')) {
        // C/C++ `#define` object-like macro expansion when not shadowed by a local variable
        if is_c_or_cpp(fb.language)
            && !fb.var_ids.contains_key(txt)
            && let Some(mac_val) = fb.file_ctx.c_obj_macros.get(txt)
        {
            if let Some(n) = eval_c_const_int_expr(fb, mac_val) {
                return fb.emit_const_int(n, span);
            }
            if is_quoted_string_literal_text(mac_val) {
                return fb.emit_const_str(&unquote_string(mac_val), span);
            }
        }
        let v = fb.get_or_alloc_var(txt);
        if is_c_or_cpp(fb.language) && !fb.in_sizeof_or_addr && fb.c_uninit_vars.contains(&v) {
            fb.c_uninit_vars.remove(&v);
            fb.push_direct(
                38,
                span,
                format!("Local variable `{txt}` is read before being initialized."),
                txt,
            );
        }
        return v;
    }

    // 12. Field / Member read (`obj.field`, `p->field`, `self.field`, `this.field`, `u.netloc`, `u.hostname`)
    if let Some((obj_text, field_name)) = decompose_field_lhs(txt) {
        let obj_var = fb.get_or_alloc_var(&obj_text);
        if is_c_or_cpp(fb.language) && txt.contains("->") {
            emit_c_deref_checks(fb, obj_var, true, span);
        } else if fb.maybe_null_vars.contains(&obj_var)
            && !txt.contains("?.")
            && !txt.contains("?->")
        {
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

/// Lowers a Rust block or expression in value position (e.g. an arm of `if_expression` or
/// `match_expression`), lowering all leading statements and returning the trailing `block_tail`
/// expression's variable if the block did not terminate.
fn lower_rust_block_value(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    depth: u32,
) -> Option<u16> {
    if depth > 128 || fb.is_cur_terminated() {
        return None;
    }
    let kind = node.kind();
    if kind == "match_arm_return_expression" || is_return_node(node) {
        lower_return(fb, node, depth + 1);
        return None;
    }
    if is_terminating_jump_node(node) {
        lower_terminating_jump(fb, node, depth + 1);
        return None;
    }
    if kind == "match_arm_value" {
        if let Some(inner) = node.children().find(|c| !node_text(*c).trim().is_empty()) {
            return lower_rust_block_value(fb, inner, depth + 1);
        }
        return None;
    }
    if kind == "if_expression" || (fb.language == "rust" && kind == "if_statement") {
        return Some(lower_if_expr(fb, node, node_span(node), depth + 1));
    }
    if matches!(kind, "match_expression" | "bare_match_expression") {
        return Some(lower_match_expr(fb, node, node_span(node), depth + 1));
    }
    if !is_block_container(kind) {
        return Some(lower_expr(fb, node, depth + 1));
    }

    let mut tail_node = None;
    for child in node.children() {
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
    if fb.is_cur_terminated() {
        return None;
    }
    tail_node.map(|t| lower_expr(fb, t, depth + 1))
}

/// Lowers a Rust value-returning `if cond { a } else { b }` expression branch-sensitively,
/// copying each branch's trailing expression into a fresh merged result variable.
fn lower_if_expr(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let kids: Vec<_> = node
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    let mut cond_node = None;
    let mut then_body = None;
    let mut else_node = None;
    let mut saw_else = false;
    for &ch in &kids {
        let ct = node_text(ch).trim();
        if matches!(ct, "if" | "(" | ")" | "") {
            continue;
        }
        if ct == "else" {
            saw_else = true;
            continue;
        }
        if saw_else {
            else_node = Some(ch);
            break;
        }
        if cond_node.is_none() {
            cond_node = Some(ch);
        } else if then_body.is_none() {
            then_body = Some(ch);
        }
    }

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
    let res_var = fb.alloc_tmp();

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
    let then_val = then_body.and_then(|tb| lower_rust_block_value(fb, tb, depth + 1));
    if let Some(tv) = then_val {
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
        fb.emit_copy_metadata(res_var, tv);
    }
    let then_tail = fb.cur_block;
    let then_term = fb.is_cur_terminated();
    let then_snap = fb.snapshot_flow_state();
    fb.connect_fallthrough(then_tail, merge_blk);

    // False branch
    fb.restore_flow_state(&pre_snap);
    fb.switch_to(else_blk);
    for g in &guards {
        if !g.on_true {
            emit_guard_spec(fb, g, span);
        }
    }
    let else_val = else_node.and_then(|eb| lower_rust_block_value(fb, eb, depth + 1));
    if let Some(fv) = else_val {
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
        fb.emit_copy_metadata(res_var, fv);
    }
    let else_tail = fb.cur_block;
    let else_term = fb.is_cur_terminated();
    let else_snap = fb.snapshot_flow_state();
    fb.connect_fallthrough(else_tail, merge_blk);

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
    res_var
}

/// Lowers a Rust value-returning `match expr { pat => val, ... }` expression into a merged
/// result variable, binding pattern variables from the scrutinee in each arm.
fn lower_match_expr(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let mut scrut_node = None;
    let mut arms = Vec::new();
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if matches!(ck, "match_arm" | "block_match_arm") {
            arms.push(cur);
            continue;
        }
        if cur.byte_range() == node.byte_range() {
            let mut to_push = Vec::new();
            for ch in cur.children() {
                let t = node_text(ch).trim();
                if matches!(t, "match" | "{" | "}" | "") {
                    continue;
                }
                if scrut_node.is_none() && !ch.kind().contains("arm") {
                    scrut_node = Some(ch);
                } else {
                    to_push.push(ch);
                }
            }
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
    if arms.is_empty() {
        return scrut_var;
    }

    let merge_blk = fb.new_block();
    let res_var = fb.alloc_tmp();
    let pre_snap = fb.snapshot_flow_state();
    let scrut_const_str = fb.var_const_str.get(&scrut_var).cloned();
    let scrut_const_int = fb.var_const_int.get(&scrut_var).copied();
    let mut matched_snap: Option<FlowSnapshot> = None;

    for arm in arms {
        let aspan = node_span(arm);
        let mut head_node = None;
        let mut val_node = None;
        let mut saw_arrow = false;
        for ch in arm.children() {
            let t = node_text(ch).trim();
            if t.is_empty() {
                continue;
            }
            if t == "=>" {
                saw_arrow = true;
                continue;
            }
            if !saw_arrow {
                head_node = Some(ch);
            } else {
                val_node = Some(ch);
            }
        }
        let head_txt = head_node.map(|h| node_text(h).trim()).unwrap_or("_");
        let is_wildcard = head_txt == "_";
        let bound_names = head_node
            .map(extract_rust_pattern_idents)
            .unwrap_or_default();

        let arm_blk = fb.new_block();
        let next_blk = fb.new_block();
        let mut arm_matches = false;

        if !is_wildcard
            && let Some(hn) = head_node
            && (is_quoted_string_literal_text(head_txt) || head_txt.parse::<i64>().is_ok())
        {
            let pat_var = lower_expr(fb, hn, depth + 1);
            arm_matches = match (&scrut_const_str, scrut_const_int) {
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
                aspan,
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
                aspan,
            );
            fb.set_branch_edges(test_blk, arm_blk, next_blk);
        } else {
            let test_blk = fb.cur_block;
            if is_wildcard {
                fb.connect_fallthrough(test_blk, arm_blk);
            } else {
                let cond_v = fb.emit_unknown_clean(aspan);
                fb.emit(
                    MapleInst {
                        op: OP_BRANCH_CONST,
                        aux: 0,
                        dst: 0,
                        src1: cond_v,
                        src2: 0,
                        imm: 0,
                    },
                    aspan,
                );
                fb.set_branch_edges(test_blk, arm_blk, next_blk);
            }
        }

        fb.restore_flow_state(&pre_snap);
        fb.switch_to(arm_blk);
        for bn in &bound_names {
            let dst = fb.get_or_alloc_var(bn);
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: scrut_var,
                    src2: 0,
                    imm: 0,
                },
                aspan,
            );
            fb.emit_copy_metadata(dst, scrut_var);
        }
        if let Some(vn) = val_node
            && let Some(av) = lower_rust_block_value(fb, vn, depth + 1)
        {
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst: res_var,
                    src1: av,
                    src2: 0,
                    imm: 0,
                },
                aspan,
            );
            fb.emit_copy_metadata(res_var, av);
        }
        if (arm_matches
            || (is_wildcard && (scrut_const_str.is_some() || scrut_const_int.is_some())))
            && matched_snap.is_none()
            && !fb.is_cur_terminated()
        {
            matched_snap = Some(fb.snapshot_flow_state());
        }
        let atail = fb.cur_block;
        fb.connect_fallthrough(atail, merge_blk);

        fb.restore_flow_state(&pre_snap);
        fb.switch_to(next_blk);
    }

    let tail = fb.cur_block;
    fb.connect_fallthrough(tail, merge_blk);
    if let Some(ms) = matched_snap {
        fb.restore_flow_state(&ms);
    } else {
        let cur_snap = fb.snapshot_flow_state();
        fb.join_flow_states(&pre_snap, &cur_snap);
    }
    fb.switch_to(merge_blk);
    res_var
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

    // C/C++ `sizeof(arr) / sizeof(arr[0])` or `sizeof(arr) / sizeof(T)` -> known array element count!
    if is_c_or_cpp(fb.language)
        && ops.len() == 1
        && ops[0].1 == "/"
        && node_text(kids[0]).trim().starts_with("sizeof")
        && node_text(kids[ops[0].0 + 1]).trim().starts_with("sizeof")
        && let Some(cap) = try_eval_c_sizeof_buf_cap(fb, kids[0])
    {
        let dst = fb.emit_const_int(cap, span);
        fb.c_unsigned_vars.insert(dst);
        return Some(dst);
    }

    // Lower leftmost operand
    let lhs_first_txt = node_text(kids[0]).trim();
    let mut acc = lower_expr(fb, kids[0], depth + 1);
    for &(op_idx, op_str) in &ops {
        let rhs_node = kids[op_idx + 1];
        let rhs_txt = node_text(rhs_node).trim();
        let rhs = lower_expr(fb, rhs_node, depth + 1);

        // Null-coalescing `a ?? b` (PHP / JS / TS / C#) merges left & right without falling back
        // to raw child-identifier scanning (which would leak subscript key taint!).
        if op_str == "??" {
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
            continue;
        }
        // Python `Path(base) / bar` / `pathlib.Path(base) / bar` path join operator
        let py_lhs_is_path = fb.language == "python"
            && (fb.path_vars.contains(&acc)
                || fb.path_vars.contains(&rhs)
                || fb.lookup_var_type(Some(lhs_first_txt)).is_some_and(|t| {
                    matches!(
                        t.as_str(),
                        "Path" | "PurePath" | "PosixPath" | "WindowsPath"
                    )
                })
                || lhs_first_txt.starts_with("Path(")
                || lhs_first_txt.starts_with("pathlib.Path(")
                || lhs_first_txt.starts_with("PurePath(")
                || lhs_first_txt.starts_with("pathlib.PurePath("));
        if fb.language == "python" && op_str == "/" && py_lhs_is_path {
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

        // Python / Ruby printf-style string formatting: `"SELECT * FROM t WHERE x = '%s'" % arg`
        if op_str == "%"
            && matches!(fb.language, "python" | "ruby")
            && let Some(fmt_str) = fb.var_const_str.get(&acc).cloned()
        {
            let val_args: Vec<u16> = fb
                .var_list_items
                .get(&rhs)
                .filter(|items| !items.is_empty())
                .cloned()
                .unwrap_or_else(|| vec![rhs]);
            let (parts, used_count) = split_format_parts(&fmt_str, &val_args);
            let (mut fmt_acc, _) = emit_interleaved_str_parts(fb, &parts, span);
            for &extra_v in val_args.iter().skip(used_count) {
                let tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: tmp,
                        src1: fmt_acc,
                        src2: extra_v,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(tmp, fmt_acc, extra_v);
                fmt_acc = tmp;
            }
            let tpl = format_template_with_args(&fmt_str, &val_args, fb);
            fb.var_const_str.remove(&fmt_acc);
            fb.var_template_str.insert(fmt_acc, tpl);
            acc = fmt_acc;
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
                    aux: MERGE_STR_CONCAT,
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
            if is_c_or_cpp(fb.language) {
                // CWE-253 Incorrect Check of Function Return Value (`rule_id = 34`):
                // comparing a pointer-returning call/var (`malloc`, `fopen`, `fgets`, `getenv`, ...)
                // or an unsigned/size_t value (`fread`, `strlen`, `unsigned int`) against `< 0`!
                let is_lt_zero =
                    (bin_aux == BIN_LT && rhs_txt == "0") || (bin_aux == BIN_LE && rhs_txt == "-1");
                let is_zero_gt = (bin_aux == BIN_GT && lhs_first_txt == "0")
                    || (bin_aux == BIN_GE && lhs_first_txt == "-1");
                if is_lt_zero
                    && (fb.c_ptr_return_vars.contains(&acc) || fb.c_unsigned_vars.contains(&acc))
                {
                    let detail = if fb.c_ptr_return_vars.contains(&acc) {
                        "Pointer-returning C function result compared with `< 0` instead of `== NULL`."
                    } else {
                        "Unsigned return value or variable compared with `< 0` (always false)."
                    };
                    fb.push_direct(34, span, detail.to_string(), node_text(node));
                } else if is_zero_gt
                    && (fb.c_ptr_return_vars.contains(&rhs) || fb.c_unsigned_vars.contains(&rhs))
                {
                    let detail = if fb.c_ptr_return_vars.contains(&rhs) {
                        "Pointer-returning C function result compared with `< 0` instead of `== NULL`."
                    } else {
                        "Unsigned return value or variable compared with `< 0` (always false)."
                    };
                    fb.push_direct(34, span, detail.to_string(), node_text(node));
                }

                // CWE-761 Pointer arithmetic `p + k` / `p - k` (non-zero offset on pointer)
                if matches!(bin_aux, BIN_ADD | BIN_SUB)
                    && (fb.heap_alloc_vars.contains(&acc) || fb.c_ptr_vars.contains(&acc))
                    && fb.var_const_int.get(&rhs) != Some(&0)
                {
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
                    // An offset pointer (`cur = base + 4`) is NOT an independent heap allocation
                    // (do not false-positive CWE-401 when `base` is freed!), and DOES carry `TS_PTR_OFFSET`.
                    fb.heap_alloc_vars.remove(&dst);
                    fb.emit(
                        MapleInst {
                            op: OP_TYPESTATE,
                            aux: TS_OP_CLEAR,
                            dst,
                            src1: 0,
                            src2: 0,
                            imm: TS_ALLOCATED,
                        },
                        span,
                    );
                    fb.emit(
                        MapleInst {
                            op: OP_TYPESTATE,
                            aux: TS_OP_SET,
                            dst,
                            src1: 0,
                            src2: 0,
                            imm: TS_PTR_OFFSET,
                        },
                        span,
                    );
                    fb.c_ptr_vars.insert(dst);
                    acc = dst;
                    continue;
                }

                if matches!(bin_aux, BIN_DIV | BIN_MOD) {
                    fb.emit(
                        MapleInst {
                            op: OP_INT_CHECK,
                            aux: INT_CHECK_NONZERO,
                            dst: 28,
                            src1: rhs,
                            src2: 0,
                            imm: HAZ_MEM_OOB,
                        },
                        span,
                    );
                    // Descending loop induction var reaching 0 (`for (i = n-1; i >= 0; --i) { 100 / i; }`)
                    if fb.loop_var_min_const.get(&rhs) == Some(&0) {
                        let zero_v = fb.emit_const_int(0, span);
                        fb.emit(
                            MapleInst {
                                op: OP_INT_CHECK,
                                aux: INT_CHECK_NONZERO,
                                dst: 28,
                                src1: zero_v,
                                src2: 0,
                                imm: HAZ_MEM_OOB,
                            },
                            span,
                        );
                    }
                }
            }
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
            // C/C++ bitmask & unsigned-modulo non-negative upper-bound proof (`atoi(data) & 7`,
            // `idx & (N - 1)`, `(unsigned)idx % N`): proves `0 <= dst <= ub` for bounds checks!
            if is_c_or_cpp(fb.language) {
                if bin_aux == BIN_AND {
                    if let Some(&mask) = fb
                        .var_const_int
                        .get(&rhs)
                        .or_else(|| fb.var_const_int.get(&acc))
                        && mask >= 0
                    {
                        fb.var_nonneg_upper_bound.insert(dst, mask);
                    }
                } else if bin_aux == BIN_MOD
                    && let Some(&modulus) = fb.var_const_int.get(&rhs)
                    && modulus > 0
                    && (fb.c_unsigned_vars.contains(&acc)
                        || fb.var_nonneg_upper_bound.contains_key(&acc))
                {
                    fb.var_nonneg_upper_bound.insert(dst, modulus - 1);
                }
            }
            // Propagate descending-loop minimum bound (`i - 1` when `min(i) == 0` -> `min = -1`)
            if is_c_or_cpp(fb.language)
                && let Some(&lmin) = fb.loop_var_min_const.get(&acc)
                && let Some(&ri) = fb.var_const_int.get(&rhs)
            {
                if bin_aux == BIN_SUB {
                    fb.loop_var_min_const.insert(dst, lmin.saturating_sub(ri));
                } else if bin_aux == BIN_ADD {
                    fb.loop_var_min_const.insert(dst, lmin.saturating_add(ri));
                }
            }
            // CWE-190 Signed 32-bit Integer Overflow check (`rule_id = 31`, `INT_CHECK_I32_RANGE`):
            // fires in hardware assembly ONLY when `dst` folds to a `CONST_INT` outside `i32::MIN..=i32::MAX`!
            if is_c_or_cpp(fb.language)
                && matches!(bin_aux, BIN_ADD | BIN_SUB | BIN_MUL)
                && !fb.c_unsigned_vars.contains(&acc)
                && !fb.c_unsigned_vars.contains(&rhs)
                && !fb.heap_alloc_vars.contains(&acc)
                && !fb.c_ptr_vars.contains(&acc)
            {
                fb.emit(
                    MapleInst {
                        op: OP_INT_CHECK,
                        aux: INT_CHECK_I32_RANGE,
                        dst: 31,
                        src1: dst,
                        src2: 0,
                        imm: HAZ_MEM_OOB,
                    },
                    span,
                );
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
        "&" if is_c_or_cpp(fb.language) => {
            // `&(*p)` cancels out dereference — do NOT emit null/UAF deref check on `*p`!
            // Taking address `&x` also does not read `x`'s uninitialized value.
            let prev_addr = fb.in_sizeof_or_addr;
            fb.in_sizeof_or_addr = true;
            let inner_unwrapped = unwrap_transparent_expr(kids[1]);
            let inner_kids: Vec<_> = inner_unwrapped
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            let base = if inner_kids.len() == 2 && node_text(inner_kids[0]).trim() == "*" {
                lower_expr(fb, inner_kids[1], depth + 1)
            } else {
                lower_expr(fb, kids[1], depth + 1)
            };
            fb.in_sizeof_or_addr = prev_addr;
            fb.c_uninit_vars.remove(&base);
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: base,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, base);
            fb.maybe_null_vars.remove(&dst);
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_CLEAR,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: TS_MAYBE_NULL | TS_FREED,
                },
                span,
            );
            Some(dst)
        }
        "++" | "--" if is_c_or_cpp(fb.language) => {
            let target = lower_expr(fb, kids[1], depth + 1);
            if fb.heap_alloc_vars.contains(&target) || fb.c_ptr_vars.contains(&target) {
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_SET,
                        dst: target,
                        src1: 0,
                        src2: 0,
                        imm: TS_PTR_OFFSET,
                    },
                    span,
                );
            }
            Some(target)
        }
        "*" if is_c_or_cpp(fb.language) => {
            let ptr_var = lower_expr(fb, kids[1], depth + 1);
            emit_c_deref_checks(fb, ptr_var, true, span);
            Some(ptr_var)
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
        _ => {
            // Postfix `p++` / `p--` in C/C++ (`[expr, "++"]` or `[expr, "--"]`)
            let post_op = node_text(kids[1]).trim();
            if is_c_or_cpp(fb.language) && matches!(post_op, "++" | "--") {
                let target = lower_expr(fb, kids[0], depth + 1);
                if fb.heap_alloc_vars.contains(&target) || fb.c_ptr_vars.contains(&target) {
                    fb.emit(
                        MapleInst {
                            op: OP_TYPESTATE,
                            aux: TS_OP_SET,
                            dst: target,
                            src1: 0,
                            src2: 0,
                            imm: TS_PTR_OFFSET,
                        },
                        span,
                    );
                }
                return Some(target);
            }
            None
        }
    }
}

/// Ordered piece of an interpolated or formatted string lowered into interleaved
/// `emit_const_str` + `OP_MERGE { aux: MERGE_STR_CONCAT }` instructions.
enum StrPart {
    Const(String),
    Var(u16),
}

enum RawInterpPart {
    Const(String),
    Expr(String),
}

fn truncate_utf8_bytes(s: &str, max_bytes: usize) -> &str {
    if s.len() <= max_bytes {
        return s;
    }
    let mut end = max_bytes;
    while end > 0 && !s.is_char_boundary(end) {
        end -= 1;
    }
    &s[..end]
}

/// Emits the exact left-to-right interleaved sequence of `emit_const_str(chunk)` and
/// `OP_MERGE { aux: MERGE_STR_CONCAT, dst, src1: acc, src2: part }` for `parts`,
/// returning `(result_var, legacy_taint_sentinel_template)`.
fn emit_interleaved_str_parts(
    fb: &mut FnBuilder<'_>,
    parts: &[StrPart],
    span: (u32, u32),
) -> (u16, String) {
    // Coalesce adjacent `Const` parts and build legacy `TAINT_SENTINEL` template string.
    let mut merged: Vec<StrPart> = Vec::with_capacity(parts.len());
    let mut tpl = String::new();
    for p in parts {
        match p {
            StrPart::Const(s) => {
                tpl.push_str(s);
                if s.is_empty() {
                    continue;
                }
                if let Some(StrPart::Const(prev)) = merged.last_mut() {
                    prev.push_str(s);
                } else {
                    merged.push(StrPart::Const(s.clone()));
                }
            }
            StrPart::Var(v) => {
                tpl.push_str(TAINT_SENTINEL);
                merged.push(StrPart::Var(*v));
            }
        }
    }

    if merged.is_empty() {
        return (fb.emit_const_str("", span), tpl);
    }

    let mut acc_opt: Option<u16> = None;
    for p in merged {
        let piece_var = match p {
            StrPart::Const(s) => fb.emit_const_str(&s, span),
            StrPart::Var(v) => v,
        };
        acc_opt = Some(match acc_opt {
            None => piece_var,
            Some(prev) => {
                let tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: tmp,
                        src1: prev,
                        src2: piece_var,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(tmp, prev, piece_var);
                tmp
            }
        });
    }
    (acc_opt.unwrap_or_else(|| fb.emit_const_str("", span)), tpl)
}

fn lower_string_expr(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    // 1. Structured CST interpolated strings: Python `formatted_string` (`formatted_field_expression`),
    //    TS/JS `template_string` (`template_substitution`), Swift/Kotlin (`interpolation`).
    //    Lower the actual CST expression inside each substitution and emit left-to-right
    //    interleaved `Const` + `OP_MERGE { aux: MERGE_STR_CONCAT }`!
    let mut parts: Vec<StrPart> = Vec::new();
    let mut has_structured_interp = false;
    collect_structured_string_parts(fb, node, &mut parts, &mut has_structured_interp, depth + 1);
    if has_structured_interp && parts.iter().any(|p| matches!(p, StrPart::Var(_))) {
        let (acc, tpl_parts) = emit_interleaved_str_parts(fb, &parts, span);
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
        let raw_parts = if is_ts_template {
            extract_braced_interpolations_parts(&inner, "${", "}")
        } else if is_py_fstring {
            extract_braced_interpolations_parts(&inner, "{", "}")
        } else {
            extract_php_interpolations_parts(&inner)
        };
        if raw_parts
            .iter()
            .any(|p| matches!(p, RawInterpPart::Expr(_)))
        {
            let lowered_parts: Vec<StrPart> = raw_parts
                .into_iter()
                .map(|p| match p {
                    RawInterpPart::Const(s) => StrPart::Const(s),
                    RawInterpPart::Expr(ename) => {
                        let ev = if is_php_interp {
                            lower_php_interp_var(fb, &ename, span)
                        } else {
                            fb.get_or_alloc_var(&ename)
                        };
                        StrPart::Var(ev)
                    }
                })
                .collect();
            let (acc, template) = emit_interleaved_str_parts(fb, &lowered_parts, span);
            fb.var_const_str.remove(&acc);
            fb.var_template_str.insert(acc, template);
            return acc;
        }
    }

    let unquoted = unquote_regex_literal(raw);
    fb.emit_const_str(&unquoted, span)
}

/// Lowers one PHP interpolated variable or superglobal expression (e.g. `id`, `_GET['q']`).
fn lower_php_interp_var(fb: &mut FnBuilder<'_>, ename: &str, span: (u32, u32)) -> u16 {
    let with_dollar = if ename.starts_with('$') {
        ename.to_string()
    } else {
        format!("${ename}")
    };
    if let Some(mask) = catalog::classify_source_expr(fb.language, &with_dollar) {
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
    let base = ename
        .trim_start_matches('$')
        .split(['[', '-'])
        .next()
        .unwrap_or(ename);
    if matches!(
        base,
        "_GET" | "_POST" | "_REQUEST" | "_COOKIE" | "_SERVER" | "_SESSION" | "_FILES"
    ) {
        let dst = fb.alloc_tmp();
        let mask = maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ;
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
    fb.get_or_alloc_var(base)
}

fn collect_structured_string_parts(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    parts: &mut Vec<StrPart>,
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
            parts.push(StrPart::Var(v));
            return;
        }
        "template_substitution" | "interpolation" | "heredoc_interpolation" => {
            *has_interp = true;
            // Lower actual expression child inside `${ expr }`, `\( expr )`, or `{$expr}`
            let expr_child = node.children().find(|c| {
                let t = node_text(*c).trim();
                !t.is_empty() && !matches!(t, "${" | "{$" | "}" | "\\(" | "(" | ")" | "{" | "#{")
            });
            let v = match expr_child {
                Some(e) => lower_expr(fb, e, depth + 1),
                None => fb.emit_unknown_clean(node_span(node)),
            };
            parts.push(StrPart::Var(v));
            return;
        }
        "fstring_double_text"
        | "fstring_single_text"
        | "fstring_triple_double_text"
        | "fstring_triple_single_text"
        | "template_text"
        | "str_text" => {
            parts.push(StrPart::Const(node_text(node).to_string()));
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
        collect_structured_string_parts(fb, ch, parts, has_interp, depth + 1);
    }
}

fn lower_dict_literal(
    fb: &mut FnBuilder<'_>,
    node: NodeRef<'_, '_>,
    span: (u32, u32),
    depth: u32,
) -> u16 {
    let obj_var = fb.emit_unknown_clean(span);
    let mut all_const_keys: Option<Vec<String>> = Some(Vec::new());
    let mut all_const_values = true;
    let mut has_entries = false;
    let mut is_constrained_schema = false;
    let mut dict_entries: Vec<(String, u16)> = Vec::new();
    let mut go_cookie_has_name_or_val = false;
    let mut go_cookie_secure_true = false;

    let raw_txt = node_text(node).trim();
    let is_go_http_cookie = fb.language == "go"
        && matches!(node.kind(), "composite_literal" | "named_composite_literal")
        && raw_txt.split('{').next().is_some_and(|prefix| {
            let p = prefix.trim();
            p == "http.Cookie" || p.ends_with(".Cookie") || p == "Cookie"
        });

    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        // JS/TS getter method inside object literal: `{ get value() { return x; } }`
        if matches!(fb.language, "javascript" | "typescript")
            && matches!(
                ck,
                "method_definition" | "getter" | "object_method" | "property_definition" | "method"
            )
            && node_text(cur).trim_start().starts_with("get ")
        {
            let kids: Vec<_> = cur
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if kids.len() >= 3 && node_text(kids[0]).trim() == "get" {
                let prop_name = node_text(kids[1]).trim().to_string();
                if is_simple_ident(&prop_name)
                    && let Some(body) = kids
                        .iter()
                        .rev()
                        .copied()
                        .find(|c| is_block_container(c.kind()))
                {
                    let mut ret_var: Option<u16> = None;
                    let mut bstack = vec![body];
                    while let Some(bn) = bstack.pop() {
                        if is_return_node(bn) {
                            for ch in bn.children() {
                                let ct = node_text(ch).trim();
                                if matches!(ct, "return" | ";" | "" | "\n") {
                                    continue;
                                }
                                let rv = lower_expr(fb, ch, depth + 1);
                                ret_var = Some(match ret_var {
                                    None => rv,
                                    Some(prev) => {
                                        let m = fb.alloc_tmp();
                                        fb.emit(
                                            MapleInst {
                                                op: OP_MERGE,
                                                aux: 0,
                                                dst: m,
                                                src1: prev,
                                                src2: rv,
                                                imm: 0,
                                            },
                                            span,
                                        );
                                        fb.emit_merge_metadata(m, prev, rv);
                                        m
                                    }
                                });
                            }
                            continue;
                        }
                        push_children_rev(&mut bstack, bn);
                    }
                    if let Some(rv) = ret_var {
                        has_entries = true;
                        if !is_clean_const_var(fb, rv, "") {
                            all_const_values = false;
                        }
                        dict_entries.push((prop_name.clone(), rv));
                        fb.emit(
                            MapleInst {
                                op: OP_STORE_KEY,
                                aux: 1,
                                dst: obj_var,
                                src1: 0,
                                src2: rv,
                                imm: fnv1a_56(prop_name.as_bytes()),
                            },
                            span,
                        );
                    }
                    continue;
                }
            }
        }
        if matches!(
            ck,
            "pair"
                | "key_value_pair"
                | "property_assignment"
                | "nonshorthand_property"
                | "object_property"
                | "dict_entry"
                | "keyed_element"
                | "literal_element"
                | "array_element_initializer"
                | "array_element"
                | "array_entry"
        ) {
            let kids: Vec<_> = cur.children().collect();
            if let Some(sep_pos) = kids
                .iter()
                .position(|k| matches!(node_text(*k).trim(), ":" | "=>"))
                && sep_pos > 0
                && sep_pos + 1 < kids.len()
            {
                let key_node = kids[sep_pos - 1];
                let val_node = kids[sep_pos + 1];
                let val_var = lower_expr(fb, val_node, depth + 1);
                let key_raw = node_text(key_node).trim();
                let key_txt = unquote_string(key_raw);
                let val_txt = node_text(val_node).trim();
                has_entries = true;
                if !is_clean_const_var(fb, val_var, val_txt) {
                    all_const_values = false;
                }
                if is_go_http_cookie {
                    if matches!(key_txt.as_str(), "Name" | "Value") {
                        go_cookie_has_name_or_val = true;
                    }
                    if key_txt == "Secure" && val_txt.eq_ignore_ascii_case("true") {
                        go_cookie_secure_true = true;
                    }
                }
                if matches!(key_txt.as_str(), "pattern" | "enum" | "format" | "const")
                    || (key_txt == "type"
                        && matches!(
                            unquote_string(val_txt).to_ascii_lowercase().as_str(),
                            "integer" | "number" | "boolean"
                        ))
                {
                    is_constrained_schema = true;
                }
                if let Some(ref mut keys) = all_const_keys {
                    if is_quoted_string_literal_text(key_raw) {
                        keys.push(key_txt.clone());
                    } else {
                        all_const_keys = None;
                    }
                }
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
                if let Some(static_k) = extract_static_key_bytes(key_node) {
                    dict_entries.push((static_k, val_var));
                }
                emit_store_key_node(fb, obj_var, key_node, val_var, span, depth + 1);
                continue;
            }
        }
        push_children_rev(&mut stack, cur);
    }
    if is_go_http_cookie && go_cookie_has_name_or_val && !go_cookie_secure_true {
        fb.push_direct(
            20,
            span,
            "Go `http.Cookie` created without `Secure: true` flag".to_string(),
            "http.Cookie",
        );
    }
    if is_constrained_schema {
        fb.var_json_schema_constrained.insert(obj_var);
    }
    if has_entries && all_const_values {
        fb.const_value_maps.insert(obj_var);
    }
    if !dict_entries.is_empty() {
        fb.var_dict_entries.insert(obj_var, dict_entries);
    }
    if let Some(keys) = all_const_keys
        && !keys.is_empty()
        && let Some(cs) = charset::charset_for_literal_allowlist(&keys)
    {
        fb.var_allowlist_charset.insert(obj_var, cs);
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
    let raw_trimmed = node_text(node).trim();
    if matches!(raw_trimmed, "[]" | "()" | "{}") {
        fb.var_list_items.insert(obj_var, Vec::new());
        return obj_var;
    }
    // Unwrap single-child wrappers (`expression -> ... -> atom/non_soft_atom`) down to the
    // delimited container node (`[ items ]`, `( items )`, `{ items }`) so `collect_arg_nodes`
    // extracts the inner element expressions instead of returning the outer wrapper node itself.
    let mut inner = node;
    for _ in 0..32 {
        let kids: Vec<_> = inner
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if kids.len() == 1 {
            inner = kids[0];
        } else {
            break;
        }
    }
    let mut elems = Vec::new();
    for ch in inner.children() {
        let ct = node_text(ch).trim();
        if matches!(ct, "[" | "]" | "(" | ")" | "{" | "}" | "," | "") {
            continue;
        }
        elems.extend(collect_arg_nodes(ch));
    }
    let mut tracked_items = Vec::new();
    let mut elem_idx = 0usize;
    let mut all_const_lits: Option<Vec<String>> = Some(Vec::new());
    let mut all_const_values = true;
    for elem in elems {
        if elem.byte_range() == node.byte_range() {
            continue;
        }
        let et = node_text(elem).trim();
        if matches!(et, "[" | "]" | "(" | ")" | "{" | "}" | "," | "") {
            continue;
        }
        let idx = elem_idx;
        elem_idx += 1;
        let ev = lower_expr(fb, elem, depth + 1);
        if tracked_items.len() < MAX_LIST_TRACKED_ITEMS {
            tracked_items.push(ev);
        }
        if !is_clean_const_var(fb, ev, et) {
            all_const_values = false;
        }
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
    if !tracked_items.is_empty() && all_const_values {
        fb.const_value_maps.insert(obj_var);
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

    // Split parameters (before `=>` / `->` / Python `:` / Rust `|...|` or `||`) and body
    let kids: Vec<_> = node
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    let is_rust_closure = matches!(
        node.kind(),
        "closure_expression" | "condition_closure_expression"
    );
    let is_cpp_lambda = parent_fb.language == "cpp" && node.kind() == "lambda_expression";
    let is_go_func_lit = matches!(node.kind(), "function_literal" | "func_literal");
    let is_php_anon = node.kind() == "anonymous_function";
    let arrow_pos = if is_rust_closure || is_cpp_lambda || is_go_func_lit || is_php_anon {
        None
    } else {
        kids.iter()
            .position(|c| matches!(node_text(*c).trim(), "=>" | "->"))
            .or_else(|| {
                if node.kind() == "lambda" {
                    kids.iter().position(|c| node_text(*c).trim() == ":")
                } else {
                    None
                }
            })
    };
    let mut params: Vec<(String, String)> = Vec::new();
    let mut body_node = None;
    if is_php_anon {
        // PHP `function ($a) use ($x, &$y) { return $x; }`
        body_node = kids
            .iter()
            .rev()
            .copied()
            .find(|c| is_block_container(c.kind()))
            .or_else(|| kids.last().copied());
        let use_pos = kids
            .iter()
            .position(|c| node_text(*c).trim().eq_ignore_ascii_case("use"));
        let param_end = use_pos.unwrap_or(kids.len());
        if let Some(pnode) = kids[..param_end].iter().copied().find(|c| {
            matches!(
                c.kind(),
                "parameter_list" | "parameters" | "formal_parameters"
            )
        }) {
            for id in collect_identifiers_vec(pnode) {
                if id.starts_with('$') && !params.iter().any(|(n, _)| n == &id) {
                    params.push((id.clone(), id));
                }
            }
        }
    } else if is_go_func_lit {
        // Go `func(a string, b int) string { ... }`
        body_node = kids
            .iter()
            .rev()
            .copied()
            .find(|c| is_block_container(c.kind()))
            .or_else(|| kids.last().copied());
        if let Some(pnode) = find_first(node, |c| {
            matches!(c.kind(), "parameter_list" | "parameters")
        }) {
            let mut pstack = vec![pnode];
            while let Some(cur) = pstack.pop() {
                if cur.kind() == "parameter_declaration" {
                    let pt = node_text(cur).trim();
                    let ids = collect_identifiers_vec(cur);
                    // In Go `a, b string`, trailing ident is type if >= 2 idents
                    let names = if ids.len() >= 2 {
                        &ids[..ids.len() - 1]
                    } else {
                        &ids[..]
                    };
                    for pname in names {
                        if !params.iter().any(|(n, _)| n == pname) {
                            params.push((pname.clone(), pt.to_string()));
                        }
                    }
                    continue;
                }
                push_children_rev(&mut pstack, cur);
            }
        }
    } else if is_cpp_lambda {
        // C++ `[captures](params) -> Ret { body }`
        body_node = kids
            .iter()
            .rev()
            .copied()
            .find(|c| is_block_container(c.kind()))
            .or_else(|| kids.last().copied());
        if let Some(pnode) = kids.iter().copied().find(|c| {
            matches!(
                c.kind(),
                "parameter_list" | "parameters" | "lambda_parameters"
            )
        }) {
            for ch in pnode.children() {
                if matches!(ch.kind(), "parameter_declaration" | "parameter") {
                    let pt = node_text(ch).trim();
                    let ids = collect_identifiers_vec(ch);
                    if let Some(pname) = ids.last()
                        && !params.iter().any(|(n, _)| n == pname)
                    {
                        params.push((pname.clone(), pt.to_string()));
                    }
                }
            }
        }
    } else if let Some(ap) = arrow_pos {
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
    } else if is_rust_closure {
        // Rust `|a, b| body` or `move || body` or `|a| -> T { ... }`
        let pipe_positions: Vec<usize> = kids
            .iter()
            .enumerate()
            .filter_map(|(i, c)| matches!(node_text(*c).trim(), "|" | "||").then_some(i))
            .collect();
        if let Some(&last_pipe) = pipe_positions.last() {
            if pipe_positions.len() >= 2 {
                let first_pipe = pipe_positions[0];
                for &p in &kids[first_pipe + 1..last_pipe] {
                    for id in extract_rust_pattern_idents(p) {
                        if !params.iter().any(|(n, _)| n == &id) {
                            params.push((id, node_text(p).trim().to_string()));
                        }
                    }
                }
            }
            body_node = kids.last().copied().filter(|_| last_pipe + 1 < kids.len());
        } else {
            // Parameter list wrapped in a single `closure_parameters` node: `[closure_params, body]`
            if let Some(body) = kids.last().copied() {
                for &p in &kids[..kids.len().saturating_sub(1)] {
                    let pt = node_text(p).trim();
                    if matches!(pt, "move" | "async" | "static") {
                        continue;
                    }
                    for id in extract_rust_pattern_idents(p) {
                        if !params.iter().any(|(n, _)| n == &id) {
                            params.push((id, pt.to_string()));
                        }
                    }
                }
                body_node = Some(body);
            }
        }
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
        parent_fb.file_ctx,
    );
    child_fb.var_types = parent_fb.var_types.clone();
    child_fb.seed_params(&params, is_route_handler);
    if (is_cpp_lambda
        || is_go_func_lit
        || is_rust_closure
        || is_php_anon
        || node.kind() == "arrow_function")
        && let Some(body) = body_node
    {
        let param_set: HashSet<String> = params
            .iter()
            .map(|(p, _)| normalize_var_name(parent_fb.language, p))
            .collect();
        for id in collect_identifiers_vec(body) {
            let norm = normalize_var_name(parent_fb.language, &id);
            if !param_set.contains(&norm)
                && let Some(&parent_v) = parent_fb.var_ids.get(&norm)
                && let Some(&sm) = parent_fb.var_source_mask.get(&parent_v)
                && sm != 0
            {
                let child_v = child_fb.get_or_alloc_var(&norm);
                child_fb.emit(
                    MapleInst {
                        op: OP_SOURCE,
                        aux: 0,
                        dst: child_v,
                        src1: 0,
                        src2: 0,
                        imm: sm,
                    },
                    span,
                );
                child_fb.var_source_mask.insert(child_v, sm);
            }
        }
    }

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

    parent_fb
        .local_imports
        .extend(std::mem::take(&mut child_fb.local_imports));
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
            return ret_var;
        }
        if let Some(cname) = fb.var_dynamic_callee.get(&ce_var).cloned() {
            let ret_var = emit_direct_callback_call(fb, &cname, &call_args, span);
            fb.var_resolved_type.insert(ret_var, cname);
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
    let is_path_canon_method = matches!(
        method_name.to_ascii_lowercase().as_str(),
        "getcanonicalfile"
            | "getcanonicalpath"
            | "canonicalfile"
            | "canonicalpath"
            | "normalize"
            | "torealpath"
            | "toabsolutepath"
    );
    let recv_expr_var = receiver_node.map(|rnode| {
        let prev_sup = fb.suppress_eager_path_ctor_sink;
        if is_path_canon_method {
            fb.suppress_eager_path_ctor_sink = true;
        }
        let rv = lower_expr(fb, rnode, depth + 1);
        fb.suppress_eager_path_ctor_sink = prev_sup;
        rv
    });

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
                "arrow_function"
                    | "lambda_expression"
                    | "lambda"
                    | "closure_expression"
                    | "condition_closure_expression"
                    | "function_literal"
                    | "func_literal"
                    | "anonymous_function"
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

    // Save original local callable variable (for closure capture propagation) and any dynamically
    // resolved class/function name BEFORE rewriting `callee_raw` to `__lambda_*` or `WidgetA`.
    let orig_callee_var: Option<u16> = if receiver_opt.is_none() {
        let norm0 = normalize_var_name(fb.language, &callee_raw);
        fb.var_ids.get(&norm0).copied()
    } else {
        None
    };
    let mut dynamic_class_ctor: Option<String> = None;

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
        // Python `globals()[cls_name]()` / `locals()[cls_name]()` dynamic callee resolution
        if fb.language == "python"
            && let Some(inner_key) = callee_raw
                .strip_prefix("globals()[")
                .or_else(|| callee_raw.strip_prefix("locals()["))
                .and_then(|s| s.strip_suffix(']'))
        {
            let key_trimmed = inner_key.trim();
            let resolved_name = if is_quoted_string_literal_text(key_trimmed) {
                Some(unquote_string(key_trimmed))
            } else if is_simple_ident(key_trimmed) {
                let knorm = normalize_var_name(fb.language, key_trimmed);
                fb.var_ids
                    .get(&knorm)
                    .and_then(|v| fb.var_const_str.get(v).cloned())
            } else {
                None
            };
            if let Some(cname) = resolved_name {
                dynamic_class_ctor = Some(cname.clone());
                callee_raw = cname.clone();
                method_name = cname;
            }
        }
        let norm = normalize_var_name(fb.language, &callee_raw);
        if let Some(lname) = fb.var_lambda_fn.get(&norm).cloned() {
            callee_raw = lname.clone();
            method_name = lname;
        } else if let Some(&v) = fb.var_ids.get(&norm)
            && let Some(cname) = fb.var_dynamic_callee.get(&v).cloned()
        {
            dynamic_class_ctor = Some(cname.clone());
            callee_raw = cname.clone();
            method_name = cname;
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
    // (skip optional chaining `?.` / `?->`, and in Rust only fire on `.unwrap()` — never on `.is_some()` / `.unwrap_or()`).
    let call_text_raw = node_text(node);
    let is_null_deref_call = if fb.language == "rust" {
        method_name == "unwrap"
    } else {
        !call_text_raw.contains("?.")
            && !call_text_raw.contains("?->")
            && !matches!(
                method_lower.as_str(),
                "ispresent" | "isempty" | "orelse" | "orelseget" | "is_some" | "is_none"
            )
    };
    if is_null_deref_call
        && let Some(rv) = resolved_recv_var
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
        if is_c_or_cpp(fb.language)
            && matches!(
                method_lower.as_str(),
                "atoi" | "std::atoi" | "stoi" | "std::stoi"
            )
        {
            fb.emit(
                MapleInst {
                    op: OP_INT_CHECK,
                    aux: INT_CHECK_I32_RANGE,
                    dst: 31,
                    src1: folded_var,
                    src2: 0,
                    imm: HAZ_MEM_OOB,
                },
                span,
            );
        }
        return folded_var;
    }

    // 1. Direct semantic checks (Weak Cipher, Weak Hash, Weak PRNG, TLS Bypass, Insecure Cookie)
    if let Some(m) =
        catalog::check_direct_call(&callee_raw, &method_name, &arg_texts, &arg_const_strs)
    {
        fb.push_direct(m.rule_id, span, m.message, &callee_raw);
    }
    // Go `math/rand` import-gated weak PRNG check (zero FP when `crypto/rand` is imported!)
    if fb.language == "go"
        && fb.file_ctx.go_imports_math_rand
        && catalog::is_go_math_rand_call(&callee_lower)
    {
        fb.push_direct(
            18,
            span,
            format!(
                "Go `math/rand` call `{callee_raw}` uses a non-cryptographic PRNG; use `crypto/rand`"
            ),
            &callee_raw,
        );
    }

    // 1-pre. Python `getattr(mod, name)`, `xml.sax.make_parser()`, & `pathlib.Path` constructors
    if fb.language == "python" {
        if matches!(
            callee_lower.as_str(),
            "xml.sax.make_parser" | "sax.make_parser" | "make_parser"
        ) {
            let dst = fb.emit_unknown_clean(span);
            fb.safe_xml_parsers.insert(dst);
            return dst;
        }
        if callee_lower == "getattr"
            && let Some(Some(attr_name)) = arg_const_strs.get(1)
        {
            let dst = fb.emit_unknown_clean(span);
            fb.var_dynamic_callee.insert(dst, attr_name.clone());
            return dst;
        }
        if matches!(
            callee_lower.as_str(),
            "pathlib.path"
                | "pathlib.purepath"
                | "pathlib.posixpath"
                | "pathlib.windowspath"
                | "path"
                | "purepath"
                | "posixpath"
                | "windowspath"
                | "path.cwd"
                | "pathlib.path.cwd"
                | "path.home"
                | "pathlib.path.home"
        ) && arg_vars
            .iter()
            .all(|av| fb.var_const_str.contains_key(av) || fb.var_const_int.contains_key(av))
        {
            // Constant or 0-arg `Path("/var/data")` / `Path.cwd()` MUST still be tagged in `path_vars`
            // so `Path("/var/data") / user_input` propagates path taint via binary `/`!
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
            fb.path_vars.insert(dst);
            return dst;
        }
    }

    // 1-pre-php. PHP `array(...)`, queue `array_shift`/`array_pop`/`array_push`/`array_unshift`,
    //            `settype($x, "int"|...)` & `filter_var($x, $filter)` exact modeling
    if matches!(fb.language, "php" | "php_only") {
        if callee_lower == "array" {
            let has_assoc = arg_texts.iter().any(|t| t.contains("=>"));
            if has_assoc {
                return lower_dict_literal(fb, node, span, depth + 1);
            }
            let obj_var = fb.emit_unknown_clean(span);
            let mut all_const_values = !arg_vars.is_empty();
            let mut all_const_lits: Option<Vec<String>> = Some(Vec::new());
            for (idx, &av) in arg_vars.iter().enumerate() {
                let raw = arg_texts.get(idx).map(String::as_str).unwrap_or("");
                if !is_clean_const_var(fb, av, raw) {
                    all_const_values = false;
                }
                if let Some(ref mut lits) = all_const_lits {
                    if let Some(s) = fb.var_const_str.get(&av) {
                        lits.push(s.clone());
                    } else {
                        all_const_lits = None;
                    }
                }
                fb.emit(
                    MapleInst {
                        op: OP_STORE_KEY,
                        aux: 1,
                        dst: obj_var,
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
                        dst: obj_var,
                        src1: obj_var,
                        src2: av,
                        imm: 0,
                    },
                    span,
                );
            }
            fb.var_list_items.insert(
                obj_var,
                arg_vars
                    .iter()
                    .copied()
                    .take(MAX_LIST_TRACKED_ITEMS)
                    .collect(),
            );
            if all_const_values {
                fb.const_value_maps.insert(obj_var);
            }
            if let Some(lits) = all_const_lits
                && !lits.is_empty()
                && let Some(cs) = charset::charset_for_literal_allowlist(&lits)
            {
                fb.var_allowlist_charset.insert(obj_var, cs);
            }
            return obj_var;
        }
        if matches!(callee_lower.as_str(), "array_shift" | "array_pop")
            && let Some(&q_var) = arg_vars.first()
        {
            let popped = fb.var_list_items.get_mut(&q_var).and_then(|items| {
                if items.is_empty() {
                    None
                } else if callee_lower == "array_shift" {
                    Some(items.remove(0))
                } else {
                    items.pop()
                }
            });
            let src_v = popped.unwrap_or(q_var);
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
            return dst;
        }
        if matches!(callee_lower.as_str(), "array_push" | "array_unshift") && arg_vars.len() >= 2 {
            let q_var = arg_vars[0];
            for &val_v in &arg_vars[1..] {
                if !is_clean_const_var(fb, val_v, "") {
                    fb.const_value_maps.remove(&q_var);
                }
                if let Some(items) = fb.var_list_items.get_mut(&q_var)
                    && items.len() < MAX_LIST_TRACKED_ITEMS
                {
                    if callee_lower == "array_unshift" {
                        items.insert(0, val_v);
                    } else {
                        items.push(val_v);
                    }
                }
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: q_var,
                        src1: q_var,
                        src2: val_v,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(q_var, q_var, val_v);
            }
            return q_var;
        }
        if method_lower == "settype"
            && arg_vars.len() >= 2
            && let Some(Some(ty_s)) = arg_const_strs.get(1)
            && matches!(
                ty_s.trim().to_ascii_lowercase().as_str(),
                "int" | "integer" | "float" | "double" | "bool" | "boolean"
            )
            && let Some(tname) = arg_texts.first().and_then(|t| extract_out_param_var(t))
        {
            let x_var = fb.get_or_alloc_var(&tname);
            let san_tmp = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_SANITIZE,
                    aux: 0,
                    dst: san_tmp,
                    src1: x_var,
                    src2: 0,
                    imm: ALL_INJECTION_HAZ,
                },
                span,
            );
            let num_cs = MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.eE"));
            let mask_idx = fb.intern_charset_mask(num_cs);
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_INTERSECT,
                    aux: 0,
                    dst: x_var,
                    src1: san_tmp,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
            let prev = fb.var_sanitize_mask.get(&x_var).copied().unwrap_or(0);
            fb.var_sanitize_mask.insert(x_var, prev | ALL_INJECTION_HAZ);
            return fb.emit_const_int(1, span);
        }
        if method_lower == "filter_var" && !arg_vars.is_empty() {
            let input_v = arg_vars[0];
            let filt_upper = arg_texts
                .get(1)
                .map(|s| s.to_ascii_uppercase())
                .unwrap_or_default();
            if filt_upper.contains("FILTER_SANITIZE_NUMBER_INT")
                || filt_upper.contains("FILTER_SANITIZE_NUMBER_FLOAT")
                || filt_upper.contains("FILTER_VALIDATE_INT")
                || filt_upper.contains("FILTER_VALIDATE_FLOAT")
                || filt_upper.contains("FILTER_VALIDATE_BOOLEAN")
                || filt_upper.contains("FILTER_VALIDATE_BOOL")
                || filt_upper.contains("FILTER_VALIDATE_IP")
                || filt_upper.contains("FILTER_VALIDATE_MAC")
            {
                let san_tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: san_tmp,
                        src1: input_v,
                        src2: 0,
                        imm: ALL_INJECTION_HAZ,
                    },
                    span,
                );
                let cs = if filt_upper.contains("FILTER_VALIDATE_IP")
                    || filt_upper.contains("FILTER_VALIDATE_MAC")
                {
                    MapleCharSet128::hex().union(MapleCharSet128::from_bytes(b".:-"))
                } else {
                    MapleCharSet128::digits().union(MapleCharSet128::from_bytes(b"+-.eE"))
                };
                let mask_idx = fb.intern_charset_mask(cs);
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_CHARSET_INTERSECT,
                        aux: 0,
                        dst,
                        src1: san_tmp,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
                if let Some(&p) = fb.var_param_origin.get(&input_v) {
                    fb.var_param_origin.insert(dst, p);
                }
                let prev = fb.var_sanitize_mask.get(&input_v).copied().unwrap_or(0);
                fb.var_sanitize_mask.insert(dst, prev | ALL_INJECTION_HAZ);
                return dst;
            }
            if filt_upper.contains("FILTER_SANITIZE_SPECIAL_CHARS")
                || filt_upper.contains("FILTER_SANITIZE_FULL_SPECIAL_CHARS")
            {
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst,
                        src1: input_v,
                        src2: 0,
                        imm: HAZ_XSS,
                    },
                    span,
                );
                if let Some(&p) = fb.var_param_origin.get(&input_v) {
                    fb.var_param_origin.insert(dst, p);
                }
                if let Some(&sm) = fb.var_source_mask.get(&input_v) {
                    fb.var_source_mask.insert(dst, sm & !HAZ_XSS);
                }
                let prev = fb.var_sanitize_mask.get(&input_v).copied().unwrap_or(0);
                fb.var_sanitize_mask.insert(dst, prev | HAZ_XSS);
                return dst;
            }
            // `FILTER_SANITIZE_EMAIL` / `FILTER_VALIDATE_EMAIL` / unknown filters do NOT clear
            // SQLi/LDAPI/XPathI/CodeI/CMDi -> propagate full input taint via `OP_COPY`!
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: input_v,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, input_v);
            return dst;
        }
    }

    // 1a. C / C++ Systems Memory Safety (ABI v3.1 Typestate + OP_INT_CHECK + Format String)
    if is_c_or_cpp(fb.language) {
        // (0) 1-param `#define NAME(x) BODY` constant folding
        if receiver_opt.is_none()
            && arg_texts.len() == 1
            && let Some((param, body)) = fb.file_ctx.c_fn_macros.get(&callee_raw)
        {
            let substituted = substitute_c_macro_ident(body, param, &arg_texts[0]);
            if let Some(n) = eval_c_const_int_expr(fb, &substituted) {
                return fb.emit_const_int(n, span);
            }
        }

        // (i) Deallocation: `free(p)` / `std::free(p)` -> Offset-Ptr check (30) + Double-Free check (24) + set TS_FREED.
        //     When freeing a dereferenced pointer-to-pointer `free(*a)`, NEVER mark `a` itself as `TS_FREED`!
        if matches!(callee_lower.as_str(), "free" | "std::free")
            && let Some(&p_var) = arg_vars.first()
        {
            let is_subobject_free = arg_texts
                .first()
                .is_some_and(|t| !is_simple_ident(t.trim()));
            if is_subobject_free {
                // Freeing a pointee `*a`, struct field `u->buf`, or element `arr[i]`:
                // check/update a separate loaded slot so the enclosing variable stays valid!
                let pointee = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_LOAD_KEY,
                        aux: 1,
                        dst: pointee,
                        src1: p_var,
                        src2: 0,
                        imm: fnv1a_56(arg_texts[0].trim().as_bytes()),
                    },
                    span,
                );
                emit_c_free(fb, pointee, span);
            } else {
                emit_c_free(fb, p_var, span);
            }
            return fb.emit_unknown_clean(span);
        }

        // (ii) Nullable heap allocators: `malloc`, `calloc`, `realloc`
        if matches!(
            callee_lower.as_str(),
            "malloc" | "std::malloc" | "calloc" | "std::calloc" | "realloc" | "std::realloc"
        ) {
            // `realloc(old_p, new_size)` consumes `old_p` -> clear `TS_ALLOCATED` on `old_p`
            if method_lower == "realloc"
                && let Some(&old_p) = arg_vars.first()
            {
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst: old_p,
                        src1: 0,
                        src2: 0,
                        imm: TS_ALLOCATED,
                    },
                    span,
                );
            }
            // CWE-190 dynamic allocation size arithmetic overflow (`malloc(n * sizeof(T))` / `malloc(a + b)`):
            let size_arg_idx = if method_lower == "realloc" { 1 } else { 0 };
            if let (Some(sz_txt), Some(&sz_var)) =
                (arg_texts.get(size_arg_idx), arg_vars.get(size_arg_idx))
                && (sz_txt.contains('*') || sz_txt.contains('+'))
                && !fb.var_const_int.contains_key(&sz_var)
            {
                emit_sink_inst(fb, 31, HAZ_MEM_OOB, None, sz_var, span);
            }
            let dst = fb.emit_unknown_clean(span);
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: TS_MAYBE_NULL | TS_ALLOCATED,
                },
                span,
            );
            fb.maybe_null_vars.insert(dst);
            fb.heap_alloc_vars.insert(dst);
            fb.c_ptr_vars.insert(dst);
            fb.c_ptr_return_vars.insert(dst);
            let cap_opt = match method_lower.as_str() {
                "malloc" => arg_nodes
                    .first()
                    .zip(arg_vars.first())
                    .and_then(|(&an, &av)| extract_c_alloc_cap(fb, an, av)),
                "realloc" => arg_nodes
                    .get(1)
                    .zip(arg_vars.get(1))
                    .and_then(|(&an, &av)| extract_c_alloc_cap(fb, an, av)),
                "calloc" => arg_nodes
                    .first()
                    .zip(arg_vars.first())
                    .and_then(|(&an, &av)| extract_c_alloc_cap(fb, an, av)),
                _ => None,
            };
            if let Some(cap) = cap_opt
                && cap > 0
            {
                let cap_var = fb.emit_const_int(cap, span);
                fb.var_buf_cap.insert(dst, (cap_var, cap));
            }
            return dst;
        }

        // (iii) Nullable string search/dup helpers: `strdup`, `strndup`, `strchr`, `strrchr`, `strstr`, `memchr`
        if matches!(
            method_lower.as_str(),
            "strdup" | "strndup" | "strchr" | "strrchr" | "strstr" | "memchr"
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
            let is_dup = matches!(method_lower.as_str(), "strdup" | "strndup");
            let ts_bits = if is_dup {
                TS_MAYBE_NULL | TS_ALLOCATED
            } else {
                TS_MAYBE_NULL
            };
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: ts_bits,
                },
                span,
            );
            fb.maybe_null_vars.insert(dst);
            fb.c_ptr_return_vars.insert(dst);
            fb.c_ptr_vars.insert(dst);
            if is_dup {
                fb.heap_alloc_vars.insert(dst);
            }
            return dst;
        }

        // (iii-b) C `atoi(const_str)` out-of-range signed 32-bit literal check (CWE-190, `rule_id = 31`)
        if matches!(method_lower.as_str(), "atoi" | "std::atoi")
            && let Some(Some(lit)) = arg_const_strs.first()
            && let Ok(parsed) = lit.trim().parse::<i64>()
        {
            let cv = fb.emit_const_int(parsed, span);
            fb.emit(
                MapleInst {
                    op: OP_INT_CHECK,
                    aux: INT_CHECK_I32_RANGE,
                    dst: 31,
                    src1: cv,
                    src2: 0,
                    imm: HAZ_MEM_OOB,
                },
                span,
            );
            return cv;
        }

        // (iv) UAF check (`rule_id = 23`, `TS_FREED`) when passing pointers to C string/mem/print sinks
        if matches!(
            method_lower.as_str(),
            "printf"
                | "fprintf"
                | "sprintf"
                | "snprintf"
                | "puts"
                | "strcpy"
                | "strncpy"
                | "strcat"
                | "strncat"
                | "memcpy"
                | "memmove"
                | "memset"
                | "strlen"
                | "strcmp"
                | "strncmp"
        ) {
            for &av in &arg_vars {
                if !fb.var_const_str.contains_key(&av) && !fb.var_const_int.contains_key(&av) {
                    fb.emit(
                        MapleInst {
                            op: OP_TYPESTATE,
                            aux: TS_OP_CHECK,
                            dst: 23,
                            src1: av,
                            src2: 0,
                            imm: TS_FREED,
                        },
                        span,
                    );
                }
            }
        }

        // (v) CWE-134 Format String (`rule_id = 25`): non-constant format string argument
        let fmt_arg_idx = match method_lower.as_str() {
            "printf" | "vprintf" => Some(0usize),
            "fprintf" | "vfprintf" | "sprintf" | "vsprintf" | "syslog" => Some(1usize),
            "snprintf" | "vsnprintf" | "_snprintf" => Some(2usize),
            _ => None,
        };
        if let Some(fidx) = fmt_arg_idx
            && let Some(&fmt_var) = arg_vars.get(fidx)
            && arg_const_strs.get(fidx).and_then(|o| o.as_ref()).is_none()
            && !arg_texts
                .get(fidx)
                .is_some_and(|t| is_quoted_string_literal_text(t))
        {
            emit_sink_inst(fb, 25, ALL_INJECTION_HAZ, None, fmt_var, span);
        }

        // (vi) CWE-787/120 Buffer Overflow (`rule_id = 26`) via hardware `OP_INT_CHECK`
        //      - `gets(buf)`: unconditionally unsafe!
        if method_lower == "gets" {
            let over = fb.emit_const_int(2, span);
            let one = fb.emit_const_int(1, span);
            fb.emit(
                MapleInst {
                    op: OP_INT_CHECK,
                    aux: INT_CHECK_SIZE_LE,
                    dst: 26,
                    src1: over,
                    src2: one,
                    imm: HAZ_MEM_OOB,
                },
                span,
            );
            if let Some(buf_name) = arg_texts.first().and_then(|t| extract_out_param_var(t)) {
                let buf_var = fb.get_or_alloc_var(&buf_name);
                let mask = maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ | HAZ_MEM_OOB;
                fb.emit(
                    MapleInst {
                        op: OP_SOURCE,
                        aux: 0,
                        dst: buf_var,
                        src1: 0,
                        src2: 0,
                        imm: mask,
                    },
                    span,
                );
                fb.var_source_mask.insert(buf_var, mask);
            }
            return fb.emit_unknown_clean(span);
        }

        //      - `scanf` / `fscanf` / `sscanf`: unbounded `%s` / `%[...]`
        if matches!(method_lower.as_str(), "scanf" | "fscanf" | "sscanf") {
            let fidx = if method_lower == "scanf" {
                0usize
            } else {
                1usize
            };
            if let Some(Some(fmt)) = arg_const_strs.get(fidx) {
                let unbounded = find_unbounded_scanf_s_arg_offsets(fmt);
                for _off in unbounded {
                    let over = fb.emit_const_int(2, span);
                    let one = fb.emit_const_int(1, span);
                    fb.emit(
                        MapleInst {
                            op: OP_INT_CHECK,
                            aux: INT_CHECK_SIZE_LE,
                            dst: 26,
                            src1: over,
                            src2: one,
                            imm: HAZ_MEM_OOB,
                        },
                        span,
                    );
                }
            }
            if matches!(method_lower.as_str(), "scanf" | "fscanf") {
                let mask = maple_abi::BIT_CLI_ARG | ALL_INJECTION_HAZ | HAZ_MEM_OOB;
                for atxt in arg_texts.iter().skip(fidx + 1) {
                    if let Some(tname) = extract_out_param_var(atxt) {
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
                        fb.var_source_mask.insert(dst, mask);
                    }
                }
            } else if let Some(&src_v) = arg_vars.first() {
                for atxt in arg_texts.iter().skip(2) {
                    if let Some(tname) = extract_out_param_var(atxt) {
                        let dst = fb.get_or_alloc_var(&tname);
                        let saved_stack = fb.stack_array_vars.contains(&dst);
                        let saved_cap = fb.var_buf_cap.get(&dst).copied();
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
                        if saved_stack {
                            fb.stack_array_vars.insert(dst);
                        }
                        if let Some(c) = saved_cap {
                            fb.var_buf_cap.insert(dst, c);
                        }
                    }
                }
            }
            return fb.emit_unknown_clean(span);
        }

        //      - `strcpy(buf, src)` / `strcat(buf, src)` / `sprintf(buf, fmt, ...)` into tracked buffer
        if matches!(method_lower.as_str(), "strcpy" | "strcat")
            && arg_vars.len() >= 2
            && let Some(buf_var) = arg_texts
                .first()
                .and_then(|t| extract_out_param_var(t))
                .and_then(|n| {
                    fb.var_ids
                        .get(&normalize_var_name(fb.language, &n))
                        .copied()
                })
                .or_else(|| arg_vars.first().copied())
            && let Some(&(cap_var, _cap)) = fb.var_buf_cap.get(&buf_var)
        {
            let src_v = arg_vars[1];
            if let Some(Some(src_lit)) = arg_const_strs.get(1) {
                let req_len = fb.emit_const_int((src_lit.len() + 1) as i64, span);
                fb.emit(
                    MapleInst {
                        op: OP_INT_CHECK,
                        aux: INT_CHECK_SIZE_LE,
                        dst: 26,
                        src1: req_len,
                        src2: cap_var,
                        imm: HAZ_MEM_OOB,
                    },
                    span,
                );
            } else {
                fb.emit(
                    MapleInst {
                        op: OP_INT_CHECK,
                        aux: INT_CHECK_SIZE_LE,
                        dst: 26,
                        src1: src_v,
                        src2: cap_var,
                        imm: HAZ_MEM_OOB,
                    },
                    span,
                );
            }
        }
        if matches!(method_lower.as_str(), "sprintf" | "vsprintf")
            && arg_vars.len() >= 2
            && let Some(buf_var) = arg_texts
                .first()
                .and_then(|t| extract_out_param_var(t))
                .and_then(|n| {
                    fb.var_ids
                        .get(&normalize_var_name(fb.language, &n))
                        .copied()
                })
                .or_else(|| arg_vars.first().copied())
            && let Some(&(cap_var, _cap)) = fb.var_buf_cap.get(&buf_var)
        {
            if let Some(Some(fs)) = arg_const_strs.get(1) {
                let mut total_const_len = fs.len();
                let mut has_dynamic_str = false;
                let specs = parse_c_printf_specifiers(fs);
                for (i, &av) in arg_vars.iter().skip(2).enumerate() {
                    let is_num = specs.get(i).copied().unwrap_or(false);
                    if let Some(lit) = fb.var_const_str.get(&av) {
                        total_const_len = total_const_len.saturating_add(lit.len());
                    } else if let Some(&ci) = fb.var_const_int.get(&av) {
                        total_const_len = total_const_len.saturating_add(ci.to_string().len());
                    } else if !is_num {
                        has_dynamic_str = true;
                        fb.emit(
                            MapleInst {
                                op: OP_INT_CHECK,
                                aux: INT_CHECK_SIZE_LE,
                                dst: 26,
                                src1: av,
                                src2: cap_var,
                                imm: HAZ_MEM_OOB,
                            },
                            span,
                        );
                    }
                }
                if !has_dynamic_str {
                    // Subtract 2 bytes per `%s`/`%d` placeholder approximated conservatively
                    let approx_spec_overhead = specs.len() * 2;
                    let req_bytes = total_const_len.saturating_sub(approx_spec_overhead) + 1;
                    let req_len = fb.emit_const_int(req_bytes as i64, span);
                    fb.emit(
                        MapleInst {
                            op: OP_INT_CHECK,
                            aux: INT_CHECK_SIZE_LE,
                            dst: 26,
                            src1: req_len,
                            src2: cap_var,
                            imm: HAZ_MEM_OOB,
                        },
                        span,
                    );
                }
            } else {
                for &av in arg_vars.iter().skip(2) {
                    if !fb.var_const_str.contains_key(&av) && !fb.var_const_int.contains_key(&av) {
                        fb.emit(
                            MapleInst {
                                op: OP_INT_CHECK,
                                aux: INT_CHECK_SIZE_LE,
                                dst: 26,
                                src1: av,
                                src2: cap_var,
                                imm: HAZ_MEM_OOB,
                            },
                            span,
                        );
                    }
                }
            }
        }

        //      - Bounded-size writes into tracked buffer:
        //        `memcpy(buf, src, n)`, `memmove(buf, src, n)`, `strncpy(buf, src, n)`,
        //        `strncat(buf, src, n)`, `read(fd, buf, n)`, `recv(fd, buf, n, f)`, `fgets(buf, n, f)`
        let bounded_write_spec: Option<(usize, usize)> = match method_lower.as_str() {
            "memcpy" | "memmove" | "strncpy" | "strncat" => Some((0, 2)),
            "fgets" => Some((0, 1)),
            "read" | "recv" => Some((1, 2)),
            _ => None,
        };
        if let Some((buf_idx, n_idx)) = bounded_write_spec
            && let Some(&n_var) = arg_vars.get(n_idx)
        {
            let buf_var_opt = arg_texts
                .get(buf_idx)
                .and_then(|t| extract_out_param_var(t))
                .and_then(|n| {
                    fb.var_ids
                        .get(&normalize_var_name(fb.language, &n))
                        .copied()
                })
                .or_else(|| arg_vars.get(buf_idx).copied());
            if let Some(buf_var) = buf_var_opt {
                if let Some(&(cap_var, _cap)) = fb.var_buf_cap.get(&buf_var) {
                    fb.emit(
                        MapleInst {
                            op: OP_INT_CHECK,
                            aux: INT_CHECK_SIZE_LE,
                            dst: 26,
                            src1: n_var,
                            src2: cap_var,
                            imm: HAZ_MEM_OOB,
                        },
                        span,
                    );
                }
                if matches!(method_lower.as_str(), "memcpy" | "memmove")
                    && let Some(&src_v) = arg_vars.get(1)
                {
                    let saved_stack = fb.stack_array_vars.contains(&buf_var);
                    let saved_cap = fb.var_buf_cap.get(&buf_var).copied();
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
                    if saved_stack {
                        fb.stack_array_vars.insert(buf_var);
                    }
                    if let Some(c) = saved_cap {
                        fb.var_buf_cap.insert(buf_var, c);
                    }
                    apply_c_addr_of_arg_clears(fb, &arg_texts, span);
                    return buf_var;
                }
                if matches!(method_lower.as_str(), "fgets" | "read" | "recv") {
                    let src_bit = if method_lower == "recv" {
                        maple_abi::BIT_IPC_NET
                    } else {
                        maple_abi::BIT_CLI_ARG
                    };
                    let mask = src_bit | ALL_INJECTION_HAZ | HAZ_MEM_OOB;
                    fb.emit(
                        MapleInst {
                            op: OP_SOURCE,
                            aux: 0,
                            dst: buf_var,
                            src1: 0,
                            src2: 0,
                            imm: mask,
                        },
                        span,
                    );
                    fb.var_source_mask.insert(buf_var, mask);
                    if method_lower == "fgets" {
                        let ret = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst: ret,
                                src1: buf_var,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(ret, buf_var);
                        fb.c_ptr_return_vars.insert(ret);
                        apply_c_addr_of_arg_clears(fb, &arg_texts, span);
                        return ret;
                    }
                }
            }
        }

        // (vii) Track `size_t` / unsigned returns (`fread`, `fwrite`, `strlen`, `strnlen`)
        //       and pointer returns (`opendir`, `getcwd`) for CWE-253 wrong return checks.
        if matches!(
            method_lower.as_str(),
            "fread" | "fwrite" | "strlen" | "strnlen" | "std::strlen"
        ) {
            apply_c_addr_of_arg_clears(fb, &arg_texts, span);
            let dst = fb.emit_unknown_clean(span);
            fb.c_unsigned_vars.insert(dst);
            return dst;
        }
        if matches!(method_lower.as_str(), "opendir" | "getcwd") {
            apply_c_addr_of_arg_clears(fb, &arg_texts, span);
            let dst = fb.emit_unknown_clean(span);
            fb.c_ptr_return_vars.insert(dst);
            fb.maybe_null_vars.insert(dst);
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: TS_MAYBE_NULL,
                },
                span,
            );
            return dst;
        }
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
        "newdocumentbuilder"
            | "newsaxparser"
            | "newtransformer"
            | "createxmlstreamreader"
            | "createxmleventreader"
    ) && let Some(rv) = resolved_recv_var
    {
        // 1-arg `factory.newTransformer(xsltSource)` directly parses XSLT -> check `TS_XML_UNSAFE`!
        if method_lower == "newtransformer"
            && !arg_vars.is_empty()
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
        }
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
    if method_lower == "transform"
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
    if matches!(
        method_lower.as_str(),
        "setfeature" | "setproperty" | "setattribute"
    ) && let Some(rv) = resolved_recv_var
    {
        if fb.language == "python"
            && fb.safe_xml_parsers.contains(&rv)
            && is_python_xml_external_entity_enable(&arg_texts, &arg_const_strs)
        {
            fb.safe_xml_parsers.remove(&rv);
            return rv;
        }
        if is_xxe_hardening_call(&arg_texts, &arg_const_strs) {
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
        for &av in &arg_vars {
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

    // 1c. Compiled regex tracking (`re.compile(pat)`, `regexp.MustCompile(pat)`, `Pattern.compile(pat)`,
    //     Rust `Regex::new(pat)`, C POSIX `regcomp(&re, pat, flags)`)
    if callee_lower == "regcomp" && arg_vars.len() >= 2 {
        let pat_opt = arg_texts
            .get(1)
            .and_then(|raw| {
                let t = raw.trim();
                is_quoted_string_literal_text(t).then(|| unquote_regex_literal(t))
            })
            .or_else(|| arg_const_strs.get(1).and_then(|o| o.clone()));
        if let Some(pat) = pat_opt
            && let Some(cs) = charset::compile_anchored_regex_charset(&pat, true, true)
            && let Some(re_txt) = arg_texts.first()
            && let Some(re_name) = extract_out_param_var(re_txt)
        {
            let re_var = fb.get_or_alloc_var(&re_name);
            fb.var_regex_charset.insert(re_var, cs);
        }
        return fb.emit_unknown_clean(span);
    }
    if matches!(
        callee_lower.as_str(),
        "re.compile"
            | "regexp.mustcompile"
            | "regexp.compile"
            | "pattern.compile"
            | "regexp"
            | "regex::new"
            | "regex.new"
            | "std::regex"
            | "regex"
    ) {
        let pat_opt = arg_texts
            .first()
            .and_then(|raw| {
                let t = raw.trim();
                is_quoted_string_literal_text(t).then(|| unquote_regex_literal(t))
            })
            .or_else(|| arg_const_strs.first().and_then(|o| o.clone()));
        if let Some(pat) = pat_opt {
            let dst = fb.emit_unknown_clean(span);
            if let Some(cs) = charset::compile_regex_charset(&pat) {
                fb.var_regex_charset.insert(dst, cs);
            }
            if is_redos_pattern(&pat) {
                fb.redos_regex_vars.insert(dst);
            }
            return dst;
        }
    }

    // 1d. Ordered List / Set / Map / Buffer constructors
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
    if receiver_opt.is_none()
        && matches!(
            clean_ctor,
            "Set" | "HashSet" | "TreeSet" | "LinkedHashSet" | "set" | "frozenset"
        )
        && let Some(&a0) = arg_vars.first()
    {
        let dst = fb.emit_unknown_clean(span);
        if let Some(&cs) = fb.var_allowlist_charset.get(&a0) {
            fb.var_allowlist_charset.insert(dst, cs);
        }
        if fb.const_value_maps.contains(&a0) {
            fb.const_value_maps.insert(dst);
        }
        return dst;
    }
    if receiver_opt.is_none()
        && clean_ctor == "Map"
        && let Some(&a0) = arg_vars.first()
        && let Some(pairs) = fb.var_list_items.get(&a0).cloned()
        && !pairs.is_empty()
    {
        let dst = fb.emit_unknown_clean(span);
        let mut keys_lits: Option<Vec<String>> = Some(Vec::new());
        let mut all_const_vals = true;
        for pair_v in pairs {
            if let Some(pitems) = fb.var_list_items.get(&pair_v)
                && pitems.len() >= 2
            {
                if let Some(ref mut kl) = keys_lits {
                    if let Some(ks) = fb.var_const_str.get(&pitems[0]) {
                        kl.push(ks.clone());
                    } else {
                        keys_lits = None;
                    }
                }
                if !is_clean_const_var(fb, pitems[1], "") {
                    all_const_vals = false;
                }
            } else {
                keys_lits = None;
                all_const_vals = false;
            }
        }
        if let Some(kl) = keys_lits
            && !kl.is_empty()
            && let Some(cs) = charset::charset_for_literal_allowlist(&kl)
        {
            fb.var_allowlist_charset.insert(dst, cs);
        }
        if all_const_vals {
            fb.const_value_maps.insert(dst);
        }
        return dst;
    }
    if (callee_lower == "map.of" || callee_lower.ends_with(".map.of")) && arg_vars.len() >= 2 {
        let dst = fb.emit_unknown_clean(span);
        let mut keys_lits: Option<Vec<String>> = Some(Vec::new());
        let mut all_const_vals = true;
        for chunk in arg_vars.chunks(2) {
            if chunk.len() == 2 {
                if let Some(ref mut kl) = keys_lits {
                    if let Some(ks) = fb.var_const_str.get(&chunk[0]) {
                        kl.push(ks.clone());
                    } else {
                        keys_lits = None;
                    }
                }
                if !is_clean_const_var(fb, chunk[1], "") {
                    all_const_vals = false;
                }
            }
        }
        if let Some(kl) = keys_lits
            && !kl.is_empty()
            && let Some(cs) = charset::charset_for_literal_allowlist(&kl)
        {
            fb.var_allowlist_charset.insert(dst, cs);
        }
        if all_const_vals {
            fb.const_value_maps.insert(dst);
        }
        return dst;
    }
    if matches!(
        callee_lower.as_str(),
        "arrays.aslist"
            | "list.of"
            | "set.of"
            | "collections.singletonlist"
            | "collections.singleton"
    ) || callee_lower.ends_with(".arrays.aslist")
        || callee_lower.ends_with(".list.of")
        || callee_lower.ends_with(".set.of")
        || callee_lower.ends_with(".collections.singletonlist")
        || callee_lower.ends_with(".collections.singleton")
    {
        let dst = fb.emit_unknown_clean(span);
        let mut all_const: Option<Vec<String>> = Some(Vec::new());
        let mut all_const_vals = !arg_vars.is_empty();
        for (idx, &av) in arg_vars.iter().enumerate() {
            if !is_clean_const_var(fb, av, arg_texts.get(idx).map(String::as_str).unwrap_or("")) {
                all_const_vals = false;
            }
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
        fb.var_list_items.insert(
            dst,
            arg_vars
                .iter()
                .copied()
                .take(MAX_LIST_TRACKED_ITEMS)
                .collect(),
        );
        if all_const_vals {
            fb.const_value_maps.insert(dst);
        }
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
                aux: MERGE_STR_CONCAT,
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

    // 2. Out-param sources (`ShouldBindJSON(&x)`, `json.Unmarshal(b, &x)`, `Decode(&x)`,
    //    C++ `std::getline(std::cin, s)`, `std::cin.read(buf, n)`).
    //    Skip Go-style `Decoder.Decode(&out)` matching for Python `JSONDecoder(...).decode(data)`
    //    or when callbacks are attached.
    let skip_out_param = (method_lower == "decode"
        && (fb.language == "python"
            || resolved_recv_var.is_some_and(|rv| fb.var_attached_callbacks.contains_key(&rv))))
        || (is_c_or_cpp(fb.language)
            && matches!(
                method_lower.as_str(),
                "sprintf" | "snprintf" | "vsprintf" | "vsnprintf" | "_snprintf" | "asprintf"
            ));
    if !skip_out_param
        && let Some(out_kind) = catalog::classify_out_param_call_with_args(
            fb.language,
            &callee_lower,
            &method_lower,
            &arg_texts,
        )
    {
        match out_kind {
            catalog::OutParamKind::DirectSource { target_arg, mask } => {
                let mask = c_augment_source_mask(fb.language, mask);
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
                    fb.var_source_mask.insert(dst, mask);
                    if is_c_or_cpp(fb.language) && method_lower == "fgets" {
                        return dst;
                    }
                }
                return fb.emit_unknown_clean(span);
            }
            catalog::OutParamKind::PropagateFromArg { src_arg, dst_arg } => {
                if let (Some(&src_v), Some(atxt)) = (arg_vars.get(src_arg), arg_texts.get(dst_arg))
                    && let Some(tname) = extract_out_param_var(atxt)
                {
                    let dst = fb.get_or_alloc_var(&tname);
                    let saved_stack = fb.stack_array_vars.contains(&dst);
                    let saved_cap = fb.var_buf_cap.get(&dst).copied();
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
                    if saved_stack {
                        fb.stack_array_vars.insert(dst);
                    }
                    if let Some(c) = saved_cap {
                        fb.var_buf_cap.insert(dst, c);
                    }
                    if is_c_or_cpp(fb.language)
                        && matches!(method_lower.as_str(), "strcpy" | "strncpy" | "memcpy")
                    {
                        return dst;
                    }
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
    //    - Static server config `getenv("LDAP_BIND_DN")` / `System.getProperty("user.dir")` short-circuit
    //      to clean BEFORE Step 8 so MNET never speculatively re-taints trusted server config!
    //    - Local `new Cookie(k, v)` tracked in `fb.cookie_vars` propagates its own constructor taint
    //      via Step 7 rather than being blindly marked as untrusted `BIT_HTTP_COOKIE`.
    let is_safe_sysprop = callee_lower == "system.getproperty"
        && arg_const_strs
            .first()
            .and_then(|o| o.as_deref())
            .is_some_and(catalog::is_safe_system_property);
    let is_safe_env_config = (callee_lower.contains("getenv")
        || callee_lower.contains("envor")
        || callee_lower.contains("lookupenv")
        || callee_lower.contains("env::var")
        || matches!(
            method_lower.as_str(),
            "getenv" | "envor" | "lookupenv" | "getenvironmentvariable"
        ))
        && arg_const_strs
            .first()
            .and_then(|o| o.as_deref())
            .is_some_and(catalog::is_safe_server_config_env_var);
    if is_safe_sysprop || is_safe_env_config {
        let dst = fb.emit_unknown_clean(span);
        if is_c_or_cpp(fb.language) && method_lower == "getenv" {
            // In C/C++, even config env vars (`HOME`, `USER`, `PATH`) have untrusted length/bounds:
            // seed `BIT_ENV_VAR | HAZ_MEM_OOB` (without injection hazards!) + `TS_MAYBE_NULL`.
            let oob_mask = maple_abi::BIT_ENV_VAR | HAZ_MEM_OOB;
            fb.emit(
                MapleInst {
                    op: OP_SOURCE,
                    aux: 0,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: oob_mask,
                },
                span,
            );
            fb.var_source_mask.insert(dst, oob_mask);
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: TS_MAYBE_NULL,
                },
                span,
            );
            fb.maybe_null_vars.insert(dst);
            fb.c_ptr_return_vars.insert(dst);
        }
        return dst;
    }
    let is_local_cookie_accessor = matches!(method_name.as_str(), "getValue" | "getName")
        && resolved_recv_var.is_some_and(|rv| fb.cookie_vars.contains(&rv));
    if !is_local_cookie_accessor
        && let Some(source_mask) = catalog::classify_source_call_with_args(
            fb.language,
            &callee_raw,
            recv_str,
            recv_type_opt.as_deref(),
            &method_name,
            &arg_const_strs,
        )
    {
        let source_mask = c_augment_source_mask(fb.language, source_mask);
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
        if is_c_or_cpp(fb.language) && method_lower == "getenv" {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst,
                    src1: 0,
                    src2: 0,
                    imm: TS_MAYBE_NULL,
                },
                span,
            );
            fb.maybe_null_vars.insert(dst);
            fb.c_ptr_return_vars.insert(dst);
        }
        return dst;
    }

    // 3b. Go error-returning validators (`err := validate.Var(data, ...)`, `validate.Struct(req)`,
    //     `govalidator.ValidateStruct(req)`): bind pending error-validator mapping on the returned
    //     `err` var so `if err != nil { return }` or `if err == nil` emits `GuardSpec` on `data`!
    if fb.language == "go" {
        let is_validator_recv = callee_lower.contains("validate")
            || callee_lower.contains("validator")
            || recv_type_opt
                .as_deref()
                .is_some_and(|t| t.to_ascii_lowercase().contains("validate"));
        let err_target_idx = if is_validator_recv
            && matches!(
                method_lower.as_str(),
                "var" | "varwithvalue" | "struct" | "structexcept" | "structpartial"
            ) {
            Some(0usize)
        } else if is_validator_recv && matches!(method_lower.as_str(), "varctx" | "structctx") {
            Some(1usize)
        } else if callee_lower.starts_with("govalidator.validate") {
            Some(0usize)
        } else {
            None
        };
        if let Some(tidx) = err_target_idx
            && let Some(&target_v) = arg_vars.get(tidx)
        {
            let dst = fb.emit_unknown_clean(span);
            fb.var_err_validator.insert(
                dst,
                (target_v, fb.root_parent_var(target_v), ALL_INJECTION_HAZ),
            );
            return dst;
        }
    }

    // 3c. Rust iterator character-predicate `.filter(|c| c.is_alphanumeric())` / `.is_ascii_digit()`
    //     narrowing on string char streams (`.chars().filter(...).collect()`)!
    if fb.language == "rust"
        && method_lower == "filter"
        && let Some(rv) = resolved_recv_var
        && let Some(pred_txt) = arg_texts.first()
    {
        let pl = pred_txt.to_ascii_lowercase();
        let has_alnum = pl.contains("is_alphanumeric") || pl.contains("is_ascii_alphanumeric");
        let has_alpha = pl.contains("is_alphabetic") || pl.contains("is_ascii_alphabetic");
        let has_digit = pl.contains("is_ascii_digit") || pl.contains("is_numeric");
        let mut cs_opt = if has_alnum || (has_alpha && has_digit) {
            Some(MapleCharSet128::alnum())
        } else if has_digit {
            Some(MapleCharSet128::digits())
        } else if has_alpha {
            Some(MapleCharSet128::alpha())
        } else {
            None
        };
        if let Some(mut cs) = cs_opt {
            // Also preserve any explicitly OR'd safe punctuation characters like `'-'` / `'_'` / `'.'`
            for ch in *b"-_." {
                let pat = format!("'{}'", ch as char);
                if pl.contains(&pat) {
                    cs = cs.union(MapleCharSet128::from_bytes(&[ch]));
                }
            }
            cs_opt = Some(cs);
        }
        if let Some(cs) = cs_opt {
            let mask_idx = fb.intern_charset_mask(cs);
            let narrowed = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_CHARSET_INTERSECT,
                    aux: 0,
                    dst: narrowed,
                    src1: rv,
                    src2: 0,
                    imm: mask_idx,
                },
                span,
            );
            fb.emit_copy_metadata(narrowed, rv);
            let clear_mask = charset::hazards_cleared_by_charset(cs);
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
                let prev = fb.var_sanitize_mask.get(&rv).copied().unwrap_or(0);
                fb.var_sanitize_mask.insert(dst, prev | clear_mask);
                return dst;
            }
            return narrowed;
        }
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
        let pre_encode = fb
            .encoded_vars
            .get(&input_var)
            .copied()
            .unwrap_or(input_var);
        if clear_mask != ALL_INJECTION_HAZ {
            fb.encoded_vars.insert(san_var, pre_encode);
        }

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
            if clear_mask != ALL_INJECTION_HAZ {
                fb.encoded_vars.insert(dst, pre_encode);
            }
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
        &arg_texts,
        &arg_const_strs,
        span,
    ) {
        return cs_var;
    }

    // 4b-param. Parameterized SQL bind calls (`cmd.Parameters.AddWithValue`, `cmd.Parameters.Add`,
    //           `stmt.setString`, `stmt.setInt`, `stmt.bindParam`, `stmt.bindValue`, `stmt.bind_param`):
    //           NEVER taint the command/statement receiver and never trigger container/MNET heuristics!
    let is_param_bind_call = matches!(
        method_lower.as_str(),
        "addwithvalue"
            | "bindparam"
            | "bindvalue"
            | "bind_param"
            | "bind_value"
            | "bind_result"
            | "setstring"
            | "setint"
            | "setlong"
            | "setdouble"
            | "setfloat"
            | "setboolean"
            | "setbigdecimal"
            | "setdate"
            | "settimestamp"
            | "setbytes"
            | "setobject"
            | "setnstring"
            | "setparameter"
    ) || (matches!(method_lower.as_str(), "add" | "addrange")
        && recv_str.is_some_and(|r| r.to_ascii_lowercase().contains("parameters")));
    if is_param_bind_call {
        return fb.emit_unknown_clean(span);
    }

    // 4b-redos. ReDoS check (`rule_id = 37`, `CWE-1333`): matching a nested-quantifier regex against tainted input
    if matches!(
        method_lower.as_str(),
        "test" | "exec" | "match" | "search" | "fullmatch" | "matches" | "is_match" | "find"
    ) {
        let mut redos_target: Option<u16> = None;
        if let Some(rv) = resolved_recv_var
            && fb.redos_regex_vars.contains(&rv)
            && let Some(&a0) = arg_vars.first()
        {
            redos_target = Some(a0);
        } else if matches!(
            callee_lower.as_str(),
            "re.match" | "re.search" | "re.fullmatch" | "pattern.matches"
        ) && arg_vars.len() >= 2
            && let Some(pat) = arg_texts
                .first()
                .and_then(|t| {
                    let tr = t.trim();
                    is_quoted_string_literal_text(tr).then(|| unquote_regex_literal(tr))
                })
                .or_else(|| arg_const_strs.first().and_then(|o| o.clone()))
            && is_redos_pattern(&pat)
        {
            redos_target = Some(arg_vars[1]);
        } else if method_lower == "test"
            && recv_str.is_some_and(|r| r.trim().starts_with('/') && is_redos_pattern(r.trim()))
            && let Some(&a0) = arg_vars.first()
        {
            redos_target = Some(a0);
        }
        if let Some(tv) = redos_target {
            emit_sink_inst(fb, 37, ALL_INJECTION_HAZ, None, tv, span);
        }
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
        // Typestate override 1: XML parser/transformer created in-function (`DocumentBuilderFactory.newInstance()`,
        // `TransformerFactory.newInstance()`) checks `TS_XML_UNSAFE` instead of firing unconditionally when hardened!
        if spec.rule_id == 7
            && matches!(method_lower.as_str(), "parse" | "transform")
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

        // Precision override 1b: Python `xml.dom.minidom.parseString(data, parser)` / `parse(src, parser)`
        // with default safe `xml.sax.make_parser()` (disables external entities by default in Python 3.7+)!
        if fb.language == "python"
            && spec.rule_id == 7
            && matches!(method_lower.as_str(), "parsestring" | "parse")
            && arg_vars
                .get(1)
                .is_some_and(|p| fb.safe_xml_parsers.contains(p))
        {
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

        // Precision override 2b: PHP array-form `proc_open(['cmd', $arg], ...)` bypasses `/bin/sh` via `execve`!
        if matches!(fb.language, "php" | "php_only")
            && spec.rule_id == 2
            && callee_lower == "proc_open"
            && let Some(&a0) = arg_vars.first()
            && is_safe_non_shell_argv(fb, a0)
        {
            return fb.emit_unknown_clean(span);
        }

        // Precision override 3: Non-shell argv array/list in Java `Runtime.exec(args)` / `ProcessBuilder(args)`.
        // For `Runtime.exec(cmd, envp, workingDir)`: skip safe non-shell `arg 0`, still check `arg 1`
        // (`envp`, unless literal `null`), and never check `arg 2` (`workingDir`)!
        let is_java_runtime_exec = spec.rule_id == 2
            && method_name == "exec"
            && (recv_str
                .unwrap_or("")
                .to_ascii_lowercase()
                .contains("runtime")
                || recv_type_opt
                    .as_deref()
                    .unwrap_or("")
                    .to_ascii_lowercase()
                    .contains("runtime"));
        if spec.rule_id == 2
            && matches!(method_name.as_str(), "ProcessBuilder" | "command")
            && let Some(&a0) = arg_vars.first()
            && is_safe_non_shell_argv(fb, a0)
        {
            return fb.emit_unknown_clean(span);
        }
        if is_java_runtime_exec {
            if let Some(&a0) = arg_vars.first()
                && !is_safe_non_shell_argv(fb, a0)
            {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    a0,
                    span,
                );
            }
            if let Some(&a1) = arg_vars.get(1)
                && arg_texts.get(1).is_none_or(|t| t.trim() != "null")
            {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    a1,
                    span,
                );
            }
            return fb.emit_unknown_clean(span);
        }

        // Precision override 3b: PHP `file_get_contents($url)` when arg 0 carries a URL scheme
        // template (`http://...` / `https://...`) or URL-derived variable -> SSRF (rule 5).
        let spec = if callee_lower == "file_get_contents"
            && spec.rule_id == 4
            && let Some(&a0) = arg_vars.first()
            && (fb.url_derived_vars.contains(&a0)
                || fb.var_template_str.get(&a0).is_some_and(|t| {
                    let tl = t.trim().to_ascii_lowercase();
                    tl.starts_with("http://") || tl.starts_with("https://")
                })) {
            catalog::SinkSpec {
                rule_id: 5,
                name: "Server-Side Request Forgery (SSRF)",
                cwe: "CWE-918",
                hazard_mask: HAZ_SSRF,
                secondary_lang: None,
                primary_arg: Some(0),
            }
        } else {
            spec
        };

        // Precision override 4: Suppress eager `OP_SINK` on Java/Kotlin `File(base, user)` /
        // `Paths.get(base, user)` when immediately chained with `.getCanonicalFile()` / `.normalize()`
        // so a subsequent prefix guard can clear `HAZ_PATH` before actual file I/O sinks!
        let suppress_path_ctor_sink = spec.rule_id == 4
            && fb.suppress_eager_path_ctor_sink
            && matches!(
                callee_lower.as_str(),
                "file" | "java.io.file" | "paths.get" | "path.of"
            );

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
        if suppress_path_ctor_sink {
            // Skip eager sink emission; fall through to value-returning sink propagation below!
        } else if is_py_path_recv_sink && let Some(rv) = resolved_recv_var {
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
                // Flask `make_response((body, headers))` / `make_response((body, status, headers))`:
                // only `elem0` is the HTTP response body (XSS sink), never status or headers dict!
                let sink_v = if fb.language == "python"
                    && spec.rule_id == 3
                    && method_lower == "make_response"
                    && pidx == 0
                    && let Some(items) = fb.var_list_items.get(&v)
                    && let Some(&body_v) = items.first()
                {
                    body_v
                } else {
                    v
                };
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    sink_v,
                    span,
                );
            } else if arg_vars.is_empty()
                && let Some(rv) = resolved_recv_var.or_else(|| {
                    recv_str.and_then(|r| {
                        is_simple_ident(r.trim_start_matches('$')).then(|| fb.get_or_alloc_var(r))
                    })
                })
            {
                // 0-arg receiver sink fallback (`URL(t).openConnection()`, `parser.parse()`, etc.)
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    rv,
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
        } else if let Some(rv) = resolved_recv_var.or_else(|| {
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
            let sql_cmd_ctor = is_sql_command_ctor(&method_lower);
            let mut acc_opt = if sql_cmd_ctor { None } else { recv_expr_var };
            let prop_args: &[u16] = if sql_cmd_ctor {
                &arg_vars[..arg_vars.len().min(1)]
            } else {
                &arg_vars
            };
            for &av in prop_args {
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
                    || method_lower == "file"
                    || callee_lower == "pathlib.path"
                    || callee_lower == "paths.get"
                    || callee_lower == "path.of"
                {
                    fb.path_vars.insert(acc);
                    if let Some(&target_arg) = arg_vars
                        .iter()
                        .rev()
                        .find(|av| !fb.var_const_str.contains_key(av))
                        .or_else(|| arg_vars.first())
                    {
                        fb.record_derived_from(acc, target_arg);
                    }
                }
                return acc;
            }
        }
        let ret_clean = fb.emit_unknown_clean(span);
        if is_c_or_cpp(fb.language) && method_lower == "fopen" {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_SET,
                    dst: ret_clean,
                    src1: 0,
                    src2: 0,
                    imm: TS_MAYBE_NULL,
                },
                span,
            );
            fb.maybe_null_vars.insert(ret_clean);
            fb.c_ptr_return_vars.insert(ret_clean);
        }
        return ret_clean;
    }

    // 6. Container map/dict/ordered-list/ConfigParser/Properties/ResourceBundle operations
    if let Some(recv) = recv_str
        && catalog::classify_source_expr(fb.language, recv).is_none()
        && is_simple_ident(recv.trim_start_matches('$'))
    {
        if method_name == "set" && arg_nodes.len() >= 3 {
            let obj_var = fb.get_or_alloc_var(recv);
            fb.config_parser_vars.insert(obj_var);
            fb.written_prop_objs.insert(obj_var);
            if let Some(Some(opt_k)) = arg_const_strs.get(1) {
                fb.written_prop_keys.insert((obj_var, opt_k.clone()));
            }
            emit_store_key_node(fb, obj_var, arg_nodes[1], arg_vars[2], span, depth + 1);
            return obj_var;
        }
        if (matches!(
            method_name.as_str(),
            "put" | "set" | "setdefault" | "insert"
        ) || (method_name == "setProperty" && !is_static_namespace_receiver(recv)))
            && arg_nodes.len() >= 2
        {
            let obj_var = fb.get_or_alloc_var(recv);
            if method_name == "setProperty" {
                fb.written_prop_objs.insert(obj_var);
                if let Some(Some(pk)) = arg_const_strs.first() {
                    fb.written_prop_keys.insert((obj_var, pk.clone()));
                }
            }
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
                if let Some(Some(opt_k)) = arg_const_strs.get(1)
                    && !fb.written_prop_keys.contains(&(obj_var, opt_k.clone()))
                {
                    let sec_arg = arg_const_strs.first().and_then(|o| o.as_deref());
                    if let Some(props) = fb.file_ctx.resource_properties
                        && let Some(resolved_val) =
                            lookup_resource_property_ci(props, sec_arg, opt_k)
                    {
                        return fb.emit_const_str(resolved_val, span);
                    }
                    // Fallback default when key is absent from static `.ini`/`.properties`:
                    // supports both keyword `fallback="..."` AND positional 3rd arg!
                    if !fb.written_prop_objs.contains(&obj_var)
                        && let Some(fallback_val) =
                            extract_kwarg_const_str(&arg_texts, &arg_const_strs, fb, "fallback")
                                .or_else(|| arg_const_strs.get(2).and_then(|o| o.clone()))
                    {
                        return fb.emit_const_str(&fallback_val, span);
                    }
                }
                return emit_load_key_node(fb, obj_var, arg_nodes[1], span, depth + 1);
            }
        }
        // Java `ResourceBundle.getString("key")` / `bundle.getString("key")` static resource resolution
        if fb.language == "java"
            && method_name == "getString"
            && let Some(props) = fb.file_ctx.resource_properties
            && let Some(Some(k)) = arg_const_strs.first()
            && let Some(val) = props.get(k)
        {
            return fb.emit_const_str(val, span);
        }
        if matches!(
            method_name.as_str(),
            "get"
                | "getOrDefault"
                | "remove"
                | "pop"
                | "pop_front"
                | "pop_back"
                | "shift"
                | "poll"
                | "dequeue"
        ) || (method_name == "getProperty" && !is_static_namespace_receiver(recv))
        {
            let obj_var = fb.get_or_alloc_var(recv);
            // Java `props.getProperty("key" [, "default"])` static `.properties` resolution
            if method_name == "getProperty"
                && let Some(Some(k)) = arg_const_strs.first()
                && !fb.written_prop_keys.contains(&(obj_var, k.clone()))
            {
                if let Some(props) = fb.file_ctx.resource_properties
                    && let Some(val) = props.get(k)
                {
                    return fb.emit_const_str(val, span);
                }
                if !fb.written_prop_objs.contains(&obj_var)
                    && let Some(Some(def_val)) = arg_const_strs.get(1)
                {
                    return fb.emit_const_str(def_val, span);
                }
            }
            // Exact ordered-list / queue 0-arg pop/shift (`pop`, `pop_front`, `pop_back`, `shift`, `poll`, `dequeue`)
            if matches!(
                method_name.as_str(),
                "pop" | "pop_front" | "pop_back" | "shift" | "poll" | "dequeue"
            ) && arg_nodes.is_empty()
            {
                let is_front = matches!(
                    method_name.as_str(),
                    "pop_front" | "shift" | "poll" | "dequeue"
                );
                let popped = fb.var_list_items.get_mut(&obj_var).and_then(|items| {
                    if items.is_empty() {
                        None
                    } else if is_front {
                        Some(items.remove(0))
                    } else {
                        items.pop()
                    }
                });
                let src_v = popped.unwrap_or(obj_var);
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
                if fb.language == "rust"
                    && matches!(method_name.as_str(), "pop" | "pop_front" | "pop_back")
                {
                    fb.emit(
                        MapleInst {
                            op: OP_TYPESTATE,
                            aux: TS_OP_SET,
                            dst,
                            src1: 0,
                            src2: 0,
                            imm: TS_MAYBE_NULL,
                        },
                        span,
                    );
                    fb.maybe_null_vars.insert(dst);
                }
                return dst;
            }
            if !arg_nodes.is_empty() {
                // Constant-value allowlist map `.get(key [, default])` / `.getOrDefault(key, default)`:
                // key taint MUST NOT propagate into result!
                if matches!(method_name.as_str(), "get" | "getOrDefault")
                    && fb.const_value_maps.contains(&obj_var)
                {
                    if let Some(&def_v) = arg_vars.get(1) {
                        let dst = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst,
                                src1: def_v,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(dst, def_v);
                        return dst;
                    }
                    let clean = fb.emit_unknown_clean(span);
                    if matches!(fb.language, "python" | "java" | "rust") && method_name == "get" {
                        fb.emit(
                            MapleInst {
                                op: OP_TYPESTATE,
                                aux: TS_OP_SET,
                                dst: clean,
                                src1: 0,
                                src2: 0,
                                imm: TS_MAYBE_NULL,
                            },
                            span,
                        );
                        fb.maybe_null_vars.insert(clean);
                    }
                    return clean;
                }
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
                // High-precision polyglot nullability (`CWE-476`):
                // - Python 1-arg `dict.get(k)` (no default!)
                // - Java 1-arg `map.get(k)` (not `getOrDefault`, not a List indexed by integer)
                // - Rust `map.get(&k)` / `slice.get(i)` returning `Option`
                let is_java_map_get = fb.language == "java"
                    && method_name == "get"
                    && arg_nodes.len() == 1
                    && !fb.var_list_items.contains_key(&obj_var)
                    && resolve_const_int_node(fb, arg_nodes[0]).is_none()
                    && !recv_type_opt.as_deref().is_some_and(|t| {
                        let tl = t.to_ascii_lowercase();
                        tl.contains("list") || tl.contains("vector") || tl.contains("array")
                    });
                let is_py_dict_get = fb.language == "python"
                    && method_name == "get"
                    && arg_nodes.len() == 1
                    && !fb.var_list_items.contains_key(&obj_var)
                    && !fb.config_parser_vars.contains(&obj_var);
                let is_rust_opt_get = fb.language == "rust" && method_name == "get";
                if is_py_dict_get || is_java_map_get || is_rust_opt_get {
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
                if matches!(method_name.as_str(), "getOrDefault" | "getProperty")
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
        if matches!(
            method_name.as_str(),
            "add"
                | "append"
                | "push"
                | "push_back"
                | "push_front"
                | "unshift"
                | "enqueue"
                | "offer"
        ) && !arg_vars.is_empty()
        {
            let obj_var = fb.get_or_alloc_var(recv);
            // Update tracked ordered list items (1-arg append/push or 2-arg Java `list.add(idx, val)`)
            let added_val = if method_name == "add" && arg_vars.len() >= 2 {
                if fb.var_list_items.contains_key(&obj_var) {
                    if let Some(idx_val) = resolve_const_int_node(fb, arg_nodes[0])
                        && idx_val >= 0
                        && let Some(items) = fb.var_list_items.get_mut(&obj_var)
                        && (idx_val as usize) <= items.len()
                    {
                        if items.len() < MAX_LIST_TRACKED_ITEMS {
                            items.insert(idx_val as usize, arg_vars[1]);
                        }
                    } else {
                        fb.var_list_items.remove(&obj_var);
                    }
                }
                arg_vars[1]
            } else {
                if let Some(items) = fb.var_list_items.get_mut(&obj_var)
                    && items.len() < MAX_LIST_TRACKED_ITEMS
                {
                    if matches!(method_name.as_str(), "push_front" | "unshift") {
                        items.insert(0, arg_vars[0]);
                    } else {
                        items.push(arg_vars[0]);
                    }
                }
                arg_vars[0]
            };
            if !is_clean_const_var(fb, added_val, "") {
                fb.const_value_maps.remove(&obj_var);
            }
            let is_str_builder_append = method_name == "append"
                && !fb.var_list_items.contains_key(&obj_var)
                && recv_type_opt.as_deref().is_some_and(|t| {
                    let tl = t.to_ascii_lowercase();
                    tl.contains("stringbuilder") || tl.contains("stringbuffer")
                });
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: if is_str_builder_append {
                        MERGE_STR_CONCAT
                    } else {
                        0
                    },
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
    //    and de-sanitizing reversible decoders (`Base64.decodeBase64`, `URLDecoder.decode`, `html.unescape`)
    let is_desan_decoder = catalog::is_desanitizing_decoder(&callee_lower, &method_lower)
        || (method_lower == "decode"
            && recv_type_opt
                .as_deref()
                .is_some_and(|t| t.to_ascii_lowercase().contains("base64")));
    if is_desan_decoder {
        let arg_var = arg_vars.first().copied().or(resolved_recv_var);
        if let Some(av) = arg_var
            && let Some(&pre_encode_var) = fb.encoded_vars.get(&av)
        {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: pre_encode_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, pre_encode_var);
            return dst;
        }
    }
    if is_desan_decoder || catalog::is_taint_preserving_transformer(&callee_lower, &method_lower) {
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
        // and record `encoded_vars[narrowed] -> pre_encode_var` so reversible decoders restore
        // the exact original taint, `param_tag_bit`, and `MapleCharSet128`.
        if let Some(cs) = charset::charset_for_builtin_sanitizer(&callee_lower) {
            let pre_encode = fb.encoded_vars.get(&res).copied().unwrap_or(res);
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
            fb.encoded_vars.insert(narrowed, pre_encode);
            res = narrowed;
        }
        return res;
    }

    // 7b. Hardened/safe XML parsing & YAML/object deserialization short-circuit BEFORE Step 8
    //     so MNET speculative inference NEVER overrides explicitly safe parsers/loaders!
    if catalog::is_safe_xml_or_deser_call(fb.language, &callee_lower, &arg_texts) {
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
        // In C/C++, passing a struct field (`u->field`, `s.field`), array element (`arr[i]`),
        // pointee (`*pp`), or address (`&x`) to a callee must NOT apply the callee's
        // `param_typestate_out` (e.g. `TS_FREED` from `zfree(u->buf)`) onto the enclosing
        // struct/array variable `u` itself. Copy into a fresh temporary so dataflow taint
        // still propagates identically while `u` stays live.
        let arg_slot = if is_c_or_cpp(fb.language)
            && arg_texts
                .get(idx)
                .is_some_and(|t| !is_simple_ident(t.trim()))
        {
            let tmp = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst: tmp,
                    src1: av,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            tmp
        } else {
            av
        };
        fb.emit(
            MapleInst {
                op: OP_ARG,
                aux: idx as u8,
                dst: 0,
                src1: arg_slot,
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

    // In C/C++, passing `&x` to any callee (`swap(&a, &b)`, `strtol(s, &end, 10)`, `asprintf(&buf, ...)`)
    // can reassign/initialize `x`: clear `TS_FREED | TS_MAYBE_NULL | TS_ALLOCATED` and `c_uninit_vars`.
    // Also clear `TS_ALLOCATED` when a local heap pointer is handed off to a freeing/ownership-taking callee.
    if is_c_or_cpp(fb.language) {
        apply_c_addr_of_arg_clears(fb, &arg_texts, span);
        let takes_ownership = fb.file_ctx.c_freeing_fns.contains(&method_name)
            || method_lower.contains("free")
            || method_lower.contains("release")
            || method_lower.contains("destroy")
            || method_lower.contains("delete")
            || method_lower.contains("close")
            || method_lower.contains("cleanup")
            || method_lower.contains("push")
            || method_lower.contains("insert")
            || method_lower.contains("append")
            || method_lower.contains("enqueue")
            || method_lower.contains("register")
            || method_lower.contains("store")
            || method_lower.contains("add_")
            || method_lower.contains("set_");
        if takes_ownership {
            for &av in &arg_vars {
                if fb.heap_alloc_vars.contains(&av) {
                    fb.emit(
                        MapleInst {
                            op: OP_TYPESTATE,
                            aux: TS_OP_CLEAR,
                            dst: av,
                            src1: 0,
                            src2: 0,
                            imm: TS_ALLOCATED,
                        },
                        span,
                    );
                }
            }
        }
    }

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
    if let Some(closure_var) = orig_callee_var
        && (is_local_closure_var || callee_raw.starts_with("__lambda_"))
    {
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
    if let Some(cname) = dynamic_class_ctor {
        fb.var_resolved_type.insert(ret_var, cname);
    }

    // Constructor call (`new Wrapper(arg0)` / `Wrapper(arg0)` / `Wrapper.new(arg0)`):
    // propagate constructor arguments' taint into the constructed object instance `ret_var`!
    // For SQL command constructors (`new SqlCommand(query, conn, tx)`), ONLY arg 0 (`query`)
    // flows into the constructed command object, never `conn` (arg 1) or `tx` (arg 2).
    if is_ctor_call && !arg_vars.is_empty() {
        let ctor_args: &[u16] = if is_sql_command_ctor(&method_lower) {
            &arg_vars[..1]
        } else {
            &arg_vars
        };
        for &av in ctor_args {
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
            if !fb.var_const_str.contains_key(&av) && !fb.var_const_int.contains_key(&av) {
                fb.record_derived_from(ret_var, av);
            }
        }
    }

    // Receiver getter/accessor (`wrapper.getTheValue()`, `wrapper.getParam("k")`): propagate
    // receiver's stored field taint (from constructor `this.val = param`) into `ret_var`
    // (stays clean if receiver is clean!).
    let all_args_const_or_empty = arg_vars
        .iter()
        .all(|av| fb.var_const_str.contains_key(av) || fb.var_const_int.contains_key(av));
    let mut emitted_getter_merge = false;
    if (method_lower.starts_with("get")
        || method_lower.starts_with("read")
        || method_lower.starts_with("fetch")
        || matches!(method_lower.as_str(), "param" | "value"))
        && arg_vars.len() <= 2
        && all_args_const_or_empty
        && let Some(rv) = receiver_var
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
        emitted_getter_merge = true;
    }

    // Assembly INT8 unseen-API micro-classifier (`mnet`): runs ONLY for calls not matched by
    // deterministic `catalog.rs` tables, tagging all speculative `OP_SOURCE`/`OP_SINK`/`OP_MERGE`
    // instructions so `linker.rs` neutralizes them to `OP_NOP` if the call resolves internally!
    let mnet_role =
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
            )
        } else {
            None
        };

    // Sound-by-default receiver-chain propagation for unresolved external method calls
    // (guarded by boolean-predicate & numeric-reducer exclusions + neutralized to `OP_NOP` by
    // `linker.rs` whenever the call resolves to an internal workspace function!).
    let mnet_handled_ret = matches!(
        mnet_role,
        Some(
            mnet::InferredApiRole::Sanitize { .. }
                | mnet::InferredApiRole::GuardPredicate
                | mnet::InferredApiRole::SafeDeserXml
                | mnet::InferredApiRole::SourceHttp
                | mnet::InferredApiRole::SourceEnvFile
                | mnet::InferredApiRole::Propagator
        )
    );
    if !is_local_closure_var
        && !is_ctor_call
        && !emitted_getter_merge
        && !callee_raw.starts_with("__lambda_")
        && !mnet_handled_ret
        && !is_excluded_receiver_chain_method(&method_name, &method_lower)
        && let Some(rv) = receiver_var
        && recv_str.is_none_or(|r| !is_static_namespace_receiver(r))
        && !fb.xml_parser_vars.contains(&rv)
        && !fb.safe_deser_vars.contains(&rv)
    {
        let (sblk, slocal) = fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: ret_var,
                src1: rv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        if let Some(tpl) = fb.var_template_str.get(&rv).cloned() {
            fb.var_template_str.insert(ret_var, tpl);
        }
        fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
    }

    // Polyglot high-precision `TS_MAYBE_NULL` producers (`CWE-476`, `rule_id = 22`):
    // - JS/TS `str.match(re)` / `arr.find(...)`
    // - PHP `->first()`, `->find(...)`, `selectOne(...)`
    // - Python `cursor.fetchone()`, `re.search(...)`, `re.match(...)`
    // - Rust `slice.first()`, `slice.last()`, `iter.next()`, `iter.find(...)`
    let is_polyglot_maybe_null = (matches!(fb.language, "javascript" | "typescript")
        && matches!(method_name.as_str(), "match" | "find")
        && arg_vars.len() == 1
        && receiver_var.is_some())
        || (matches!(fb.language, "php" | "php_only")
            && matches!(method_lower.as_str(), "first" | "find" | "selectone"))
        || (fb.language == "python"
            && (method_name == "fetchone"
                || matches!(callee_lower.as_str(), "re.search" | "re.match")))
        || (fb.language == "rust"
            && receiver_var.is_some()
            && matches!(
                method_name.as_str(),
                "first" | "last" | "next" | "find" | "strip_prefix" | "strip_suffix"
            ));
    if is_polyglot_maybe_null {
        fb.emit(
            MapleInst {
                op: OP_TYPESTATE,
                aux: TS_OP_SET,
                dst: ret_var,
                src1: 0,
                src2: 0,
                imm: TS_MAYBE_NULL,
            },
            span,
        );
        fb.maybe_null_vars.insert(ret_var);
    }

    let receiver_source_call = receiver_var.and_then(|rv| fb.var_from_call.get(&rv).copied());

    fb.call_sites.push(PendingCallSite {
        inst_idx: 0,
        block_idx: blk as u16,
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
        resolved_targets: Vec::new(),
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
    // 1. Free-function `len(s)` and C/C++ integer string parsers (`atoi`, `atol`, `std::stoi`)
    if method_lower == "len"
        && recv_var.is_none()
        && let Some(&a0) = arg_vars.first()
        && let Some(s) = fb.var_const_str.get(&a0)
    {
        return Some(fb.emit_const_int(s.chars().count() as i64, span));
    }
    if matches!(
        method_lower,
        "atoi" | "atol" | "atoll" | "stoi" | "stol" | "stoll"
    ) && let Some(&a0) = arg_vars.first()
        && let Some(s) = fb.var_const_str.get(&a0)
    {
        let trimmed = s.trim_start();
        let bytes = trimmed.as_bytes();
        let mut idx = 0usize;
        if idx < bytes.len() && matches!(bytes[idx], b'+' | b'-') {
            idx += 1;
        }
        let digit_start = idx;
        while idx < bytes.len() && bytes[idx].is_ascii_digit() {
            idx += 1;
        }
        if idx > digit_start
            && let Ok(v) = trimmed[..idx].parse::<i64>()
        {
            return Some(fb.emit_const_int(v, span));
        }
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
        || ((k.contains("access_external_dtd")
            || k.contains("access_external_schema")
            || k.contains("access_external_stylesheet"))
            && (v.is_empty() || v == "\"\"" || v == "''"))
}

fn is_non_local_cleartext_http(url: &str) -> bool {
    let lower = url.trim().to_ascii_lowercase();
    let Some(rest) = lower.strip_prefix("http://") else {
        return false;
    };
    let host = rest.split(['/', ':', '?', '#']).next().unwrap_or("").trim();
    !host.is_empty()
        && !matches!(
            host,
            "localhost" | "127.0.0.1" | "::1" | "[::1]" | "0.0.0.0"
        )
        && !host.ends_with(".local")
        && !host.ends_with(".localhost")
}

fn is_python_xml_external_entity_enable(
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
) -> bool {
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
    (k.contains("external_ges")
        || k.contains("external_pes")
        || k.contains("external-general-entities")
        || k.contains("external-parameter-entities")
        || k.contains("external_entities")
        || k.contains("dtd"))
        && matches!(v.as_str(), "true" | "1")
}

/// Case-insensitive + `DEFAULT`-section fallback lookup for Python `ConfigParser` against
/// statically loaded `.ini` / `.properties` files.
fn lookup_resource_property_ci<'a>(
    props: &'a HashMap<String, String>,
    sec_opt: Option<&str>,
    opt_k: &str,
) -> Option<&'a str> {
    if let Some(sec) = sec_opt {
        let exact = format!("{sec}.{opt_k}");
        if let Some(v) = props.get(&exact) {
            return Some(v.as_str());
        }
    }
    if let Some(v) = props.get(opt_k) {
        return Some(v.as_str());
    }
    let default_exact = format!("DEFAULT.{opt_k}");
    if let Some(v) = props.get(&default_exact) {
        return Some(v.as_str());
    }
    let opt_lower = opt_k.to_ascii_lowercase();
    if let Some(sec) = sec_opt {
        let sec_opt_lower = format!("{}.{opt_lower}", sec.to_ascii_lowercase());
        for (k, v) in props {
            if k.to_ascii_lowercase() == sec_opt_lower {
                return Some(v.as_str());
            }
        }
    }
    let default_lower = format!("default.{opt_lower}");
    for (k, v) in props {
        let kl = k.to_ascii_lowercase();
        if kl == opt_lower || kl == default_lower {
            return Some(v.as_str());
        }
    }
    None
}

/// Extracts a Python keyword argument string value such as `fallback='WidgetA'`.
fn extract_kwarg_const_str(
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
    fb: &FnBuilder<'_>,
    kw_name: &str,
) -> Option<String> {
    for (idx, txt) in arg_texts.iter().enumerate() {
        let t = txt.trim();
        if let Some((lhs, rhs)) = t.split_once('=')
            && lhs.trim() == kw_name
            && !rhs.starts_with('=')
        {
            let r = rhs.trim();
            if is_quoted_string_literal_text(r) {
                return Some(unquote_string(r));
            }
            if let Some(s) = arg_const_strs.get(idx).and_then(|o| o.clone()) {
                return Some(s);
            }
            let norm = normalize_var_name(fb.language, r);
            if let Some(&v) = fb.var_ids.get(&norm)
                && let Some(s) = fb.var_const_str.get(&v)
            {
                return Some(s.clone());
            }
        }
    }
    None
}

/// Computes the exact required breakout character set when every `TAINT_SENTINEL` slot in
/// an XPath (`rule_id = 9`) or dynamic-code (`rule_id = 10`) template is strictly enclosed
/// inside single (`'...'`) or double (`"..."`) quotes. Returns `None` if any slot is unquoted
/// or if no sentinel appears.
fn quoted_slot_breakout_charset(rule_id: u32, template: &str) -> Option<MapleCharSet128> {
    if !matches!(rule_id, 9 | 10) || !template.contains(TAINT_SENTINEL) {
        return None;
    }
    let bytes = template.as_bytes();
    let sentinel = TAINT_SENTINEL.as_bytes();
    let mut i = 0usize;
    let mut in_quote: Option<u8> = None;
    let mut found_any = false;
    let mut required = MapleCharSet128::EMPTY;

    while i < bytes.len() {
        if i + sentinel.len() <= bytes.len() && &bytes[i..i + sentinel.len()] == sentinel {
            found_any = true;
            match in_quote {
                Some(b'\'') => {
                    required = required.with_byte(b'\'');
                    if rule_id == 10 {
                        required = required.with_byte(b'\\');
                    }
                }
                Some(b'"') => {
                    required = required.with_byte(b'"');
                    if rule_id == 10 {
                        required = required.with_byte(b'\\');
                    }
                }
                _ => return None, // Unquoted slot -> keep full default breakout charset!
            }
            i += sentinel.len();
            continue;
        }
        let b = bytes[i];
        if in_quote.is_some() && b == b'\\' && rule_id == 10 && i + 1 < bytes.len() {
            i += 2;
            continue;
        }
        match in_quote {
            None if b == b'\'' || b == b'"' => in_quote = Some(b),
            Some(q) if b == q => in_quote = None,
            _ => {}
        }
        i += 1;
    }

    if found_any && !required.is_empty() {
        Some(required)
    } else {
        None
    }
}

/// Detects regular expression patterns prone to catastrophic backtracking (ReDoS, CWE-1333),
/// such as nested quantifiers `(a+)+`, `(.*a){2,}`, `([a-z]+)*`, `(\w+)+`, or overlapping
/// alternation under repetition `(a|aa)+`, while avoiding false positives on delimiter-prefixed
/// repetitions like `^[a-z0-9]+(\.[a-z0-9]+)*$`.
fn is_redos_pattern(pat: &str) -> bool {
    let trimmed = pat.trim();
    // Strip JS/Ruby `/.../flags` wrapper if present
    let body = if trimmed.starts_with('/') && trimmed.len() >= 2 {
        if let Some(last_slash) = trimmed[1..].rfind('/') {
            &trimmed[1..1 + last_slash]
        } else {
            trimmed
        }
    } else {
        trimmed
    };
    let bytes = body.as_bytes();
    #[derive(Clone, Debug)]
    struct GroupFrame {
        start: usize,
        has_unbounded_quant: bool,
        has_leading_delim: bool,
        saw_atom_before_quant: usize,
        has_pipe: bool,
    }
    let mut stack: Vec<GroupFrame> = Vec::new();
    let mut i = 0usize;
    let mut in_class = false;

    let parse_repeat_quant = |pos: usize| -> Option<(usize, bool)> {
        if pos >= bytes.len() {
            return None;
        }
        match bytes[pos] {
            b'+' | b'*' => Some((pos + 1, true)),
            b'{' => {
                let mut j = pos + 1;
                let mut min_s = String::new();
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    min_s.push(bytes[j] as char);
                    j += 1;
                }
                if min_s.is_empty() || j >= bytes.len() {
                    return None;
                }
                if bytes[j] == b'}' {
                    let m: usize = min_s.parse().unwrap_or(0);
                    return Some((j + 1, m >= 2));
                }
                if bytes[j] == b',' {
                    j += 1;
                    let mut max_s = String::new();
                    while j < bytes.len() && bytes[j].is_ascii_digit() {
                        max_s.push(bytes[j] as char);
                        j += 1;
                    }
                    if j < bytes.len() && bytes[j] == b'}' {
                        let is_rep = if max_s.is_empty() {
                            true
                        } else {
                            max_s.parse::<usize>().unwrap_or(0) >= 2
                        };
                        return Some((j + 1, is_rep));
                    }
                }
                None
            }
            _ => None,
        }
    };

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\\' && i + 1 < bytes.len() {
            let escaped = bytes[i + 1];
            if !in_class && let Some(top) = stack.last_mut() {
                if top.saw_atom_before_quant == 0
                    && !top.has_unbounded_quant
                    && matches!(escaped, b'.' | b'/' | b'-' | b'_' | b':' | b',' | b';')
                {
                    top.has_leading_delim = true;
                }
                top.saw_atom_before_quant += 1;
            }
            i += 2;
            continue;
        }
        if in_class {
            if b == b']' {
                in_class = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'[' => {
                in_class = true;
                if let Some(top) = stack.last_mut() {
                    top.saw_atom_before_quant += 1;
                }
                i += 1;
            }
            b'(' => {
                let mut next = i + 1;
                // Skip non-capturing `(?:` / lookahead `(?=` / `(?!`
                if next + 1 < bytes.len()
                    && bytes[next] == b'?'
                    && matches!(bytes[next + 1], b':' | b'=' | b'!')
                {
                    next += 2;
                }
                stack.push(GroupFrame {
                    start: next,
                    has_unbounded_quant: false,
                    has_leading_delim: false,
                    saw_atom_before_quant: 0,
                    has_pipe: false,
                });
                i = next;
            }
            b'|' => {
                if let Some(top) = stack.last_mut() {
                    top.has_pipe = true;
                }
                i += 1;
            }
            b')' => {
                let close_pos = i;
                i += 1;
                if let Some(frame) = stack.pop() {
                    let group_body = &body[frame.start..close_pos];
                    let has_outer_rep = parse_repeat_quant(i).is_some_and(|(_, rep)| rep);
                    if has_outer_rep {
                        if frame.has_unbounded_quant && !frame.has_leading_delim {
                            return true;
                        }
                        if frame.has_pipe {
                            let alts: Vec<&str> = group_body.split('|').collect();
                            for (ai, a) in alts.iter().enumerate() {
                                for b_alt in alts.iter().skip(ai + 1) {
                                    if !a.is_empty()
                                        && !b_alt.is_empty()
                                        && (a.starts_with(b_alt)
                                            || b_alt.starts_with(a)
                                            || a.contains(".*")
                                            || b_alt.contains(".*"))
                                    {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                    if let Some(parent) = stack.last_mut() {
                        if frame.has_unbounded_quant || has_outer_rep {
                            parent.has_unbounded_quant = true;
                        }
                        parent.saw_atom_before_quant += 1;
                    }
                }
            }
            b'+' | b'*' | b'{' => {
                if let Some((next_pos, is_rep)) = parse_repeat_quant(i) {
                    if is_rep && let Some(top) = stack.last_mut() {
                        top.has_unbounded_quant = true;
                    }
                    i = next_pos;
                } else {
                    i += 1;
                }
            }
            b'/' | b'-' | b':' | b',' | b';' => {
                if let Some(top) = stack.last_mut() {
                    if top.saw_atom_before_quant == 0 && !top.has_unbounded_quant {
                        top.has_leading_delim = true;
                    }
                    top.saw_atom_before_quant += 1;
                }
                i += 1;
            }
            b'^' | b'$' | b'?' => {
                i += 1;
            }
            _ => {
                if let Some(top) = stack.last_mut() {
                    top.saw_atom_before_quant += 1;
                }
                i += 1;
            }
        }
    }
    false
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

#[allow(clippy::too_many_arguments)]
fn try_lower_charset_strip_call(
    fb: &mut FnBuilder<'_>,
    callee_lower: &str,
    method_lower: &str,
    recv_var: Option<u16>,
    arg_vars: &[u16],
    arg_texts: &[String],
    arg_const_strs: &[Option<String>],
    span: (u32, u32),
) -> Option<u16> {
    // 1. JS/TS regex-based HTML entity escape: `s.replace(/[&<>"']/g, ...)` / `s.replace(/[<>]/g, ...)`
    if method_lower == "replace"
        && arg_vars.len() >= 2
        && let Some(input_var) = recv_var
        && let Some(raw0) = arg_texts.first().map(|s| s.trim())
        && raw0.starts_with('/')
    {
        let pat = unquote_regex_literal(raw0);
        if let Some(cs) = charset::charset_for_regex_strip(&pat) {
            let repl_is_const_safe =
                arg_const_strs
                    .get(1)
                    .and_then(|o| o.as_deref())
                    .is_none_or(|r| {
                        let repl_bytes = charset::unescape_literal_bytes(r);
                        MapleCharSet128::from_bytes(&repl_bytes)
                            .difference(cs)
                            .is_empty()
                    });
            // For callback replacements like `.replace(/[&<>"']/g, m => entityMap[m])`:
            // if the stripped set removes `<`, `>`, `"`, `'` (HTML escape), clear `HAZ_XSS`!
            let removed = cs.complement();
            let is_html_entity_regex = removed.contains_byte(b'<') && removed.contains_byte(b'>');
            if repl_is_const_safe || is_html_entity_regex {
                let eff_cs = if is_html_entity_regex && !repl_is_const_safe {
                    MapleCharSet128::after_html_escape()
                } else {
                    cs
                };
                let mask_idx = fb.intern_charset_mask(eff_cs);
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
                let prev_stripped = fb
                    .var_stripped_chars
                    .get(&input_var)
                    .copied()
                    .unwrap_or(MapleCharSet128::EMPTY);
                let cum_stripped = prev_stripped.union(eff_cs.complement());
                fb.var_stripped_chars.insert(narrowed, cum_stripped);
                let mut clear_mask = charset::hazards_cleared_by_charset(cum_stripped.complement());
                if is_html_entity_regex {
                    clear_mask |= HAZ_XSS;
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
                return Some(narrowed);
            }
        }
    }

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

    // 2. SQL single-quote / double-quote doubling escape: `.replace("'", "''")` / `.replace("\"", "\"\"")`
    if !is_regex && ((pat == "'" && repl == "''") || (pat == "\"" && repl == "\"\"")) {
        let escaped_byte = pat.as_bytes()[0];
        let cs = MapleCharSet128::ALL.difference(MapleCharSet128::EMPTY.with_byte(escaped_byte));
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
        let prev_stripped = fb
            .var_stripped_chars
            .get(&input_var)
            .copied()
            .unwrap_or(MapleCharSet128::EMPTY);
        fb.var_stripped_chars
            .insert(narrowed, prev_stripped.with_byte(escaped_byte));
        return Some(narrowed);
    }

    // 3. Chained HTML entity escape step: `.replace("&", "&amp;")` preserves prior stripped set
    if !is_regex && pat == "&" && repl == "&amp;" {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: input_var,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, input_var);
        let prev_stripped = fb
            .var_stripped_chars
            .get(&input_var)
            .copied()
            .unwrap_or(MapleCharSet128::EMPTY);
        fb.var_stripped_chars
            .insert(dst, prev_stripped.with_byte(b'&'));
        return Some(dst);
    }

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

    // Track cumulative stripped bytes across chained `.replace("<", "&lt;").replace(">", "&gt;").replace("\"", "&quot;")`!
    let prev_stripped = fb
        .var_stripped_chars
        .get(&input_var)
        .copied()
        .unwrap_or(MapleCharSet128::EMPTY);
    let cum_stripped = prev_stripped.union(cs.complement());
    fb.var_stripped_chars.insert(narrowed, cum_stripped);

    let mut clear_mask = charset::hazards_cleared_by_charset(cum_stripped.complement());
    if cum_stripped.contains_byte(b'<')
        && cum_stripped.contains_byte(b'>')
        && cum_stripped.contains_byte(b'"')
    {
        clear_mask |= HAZ_XSS;
    }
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
        } else if is_quoted_string_literal_text(r) {
            Some(fb.emit_const_str(&unquote_string(r), span))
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

    // IR-native list/array string join:
    // - `parts.join(sep)` (JS/TS/Ruby) / `parts.joinToString(sep)` (Kotlin)
    // - `sep.join(parts)` (Python)
    // - `strings.Join(parts, sep)` (Go)
    // - `String.join(sep, parts)` / `string.Join(sep, parts)` (Java/C#)
    // - `implode(sep, parts)` / `implode(parts)` (PHP)
    // Emits standard `OP_MERGE { aux: MERGE_STR_CONCAT }` directly into `fb` so
    // `value_graph::eval_symbolic_string` handles joined lists automatically with zero shadow maps.
    let recv_lower_trim = recv_str.map(|r| r.trim().to_ascii_lowercase());
    let is_path_join = matches!(
        recv_lower_trim.as_deref(),
        Some("os.path" | "path" | "filepath")
    );
    if matches!(method_lower, "join" | "jointostring" | "implode") && !is_path_join {
        let join_plan: Option<(Vec<u16>, Option<u16>)> = if let Some(rv) = recv_val
            && let Some(items) = fb.var_list_items.get(&rv).cloned()
            && !items.is_empty()
        {
            let sep_opt = arg_vars.first().copied().or_else(|| match fb.language {
                "javascript" | "typescript" => Some(fb.emit_const_str(",", span)),
                "kotlin" => Some(fb.emit_const_str(", ", span)),
                _ => None,
            });
            Some((items, sep_opt))
        } else if method_lower == "join"
            && arg_vars.len() == 1
            && let Some(rv) = recv_val
            && !matches!(
                recv_lower_trim.as_deref(),
                Some("strings" | "string" | "system.string")
            )
            && let Some(items) = fb.var_list_items.get(&arg_vars[0]).cloned()
            && !items.is_empty()
        {
            Some((items, Some(rv)))
        } else if arg_vars.len() >= 2
            && let Some(items) = fb.var_list_items.get(&arg_vars[0]).cloned()
            && !items.is_empty()
        {
            Some((items, Some(arg_vars[1])))
        } else if arg_vars.len() >= 2
            && let Some(items) = fb.var_list_items.get(&arg_vars[1]).cloned()
            && !items.is_empty()
        {
            Some((items, Some(arg_vars[0])))
        } else if method_lower == "implode"
            && arg_vars.len() == 1
            && let Some(items) = fb.var_list_items.get(&arg_vars[0]).cloned()
            && !items.is_empty()
        {
            Some((items, None))
        } else {
            None
        };

        if let Some((items, sep_var)) = join_plan {
            let eff_sep =
                sep_var.filter(|sv| !fb.var_const_str.get(sv).is_some_and(|s| s.is_empty()));
            if items.len() == 1 {
                let dst = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst,
                        src1: items[0],
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, items[0]);
                return dst;
            }
            let mut joined_acc = items[0];
            for &item_v in &items[1..] {
                if let Some(sv) = eff_sep {
                    let tmp = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_MERGE,
                            aux: MERGE_STR_CONCAT,
                            dst: tmp,
                            src1: joined_acc,
                            src2: sv,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_merge_metadata(tmp, joined_acc, sv);
                    joined_acc = tmp;
                }
                let tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: tmp,
                        src1: joined_acc,
                        src2: item_v,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(tmp, joined_acc, item_v);
                joined_acc = tmp;
            }
            return joined_acc;
        }
    }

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
                    aux: MERGE_STR_CONCAT,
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
    let primary_var = acc;

    // Preserve call origin & template for 0-arg or fallback unwrappers (`x.trim()`, `load(x).unwrap_or_default()`)
    let orig_call = fb.var_from_call.get(&acc).copied();
    let orig_tpl = fb.var_template_str.get(&acc).cloned();
    let orig_san = fb.var_sanitize_mask.get(&acc).copied();

    if arg_vars.len() <= start_idx {
        // Unary transformer (e.g. `x.trim()`, `String(data)`, `load(x).unwrap_or_default()`, `x.decode()`):
        // emit `OP_COPY` preserving all metadata including `var_from_call` and `var_template_str`,
        // and link `derived_from` so `new URL(String(data)).hostname` tracks back to `data`.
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
        fb.record_derived_from(dst, primary_var);
        return dst;
    }

    // Python `'{0[key]}'.format(dict_var)` / `'{[key]}'.format(dict_var)` key-sensitive lookup:
    // extract `(arg_idx, key)` pairs from subscript placeholders and emit `OP_LOAD_KEY`!
    let mut format_subscript_vars: Vec<u16> = Vec::new();
    let mut subscripted_arg_indices: HashSet<usize> = HashSet::new();
    if fb.language == "python"
        && method_lower == "format"
        && let Some(ref fs) = recv_const_fmt
        && fs.contains('[')
    {
        let mut rest = fs.as_str();
        let mut auto_idx = 0usize;
        while let Some(open) = rest.find('{') {
            let after_open = &rest[open + 1..];
            if let Some(stripped) = after_open.strip_prefix('{') {
                rest = stripped;
                continue;
            }
            let Some(close) = after_open.find('}') else {
                break;
            };
            let field = &after_open[..close];
            let field_main = field.split([':', '!']).next().unwrap_or(field).trim();
            if let Some(lb) = field_main.find('[')
                && let Some(rb) = field_main[lb + 1..].find(']').map(|o| lb + 1 + o)
            {
                let idx_part = field_main[..lb].trim();
                let arg_idx = if idx_part.is_empty() {
                    let i = auto_idx;
                    auto_idx += 1;
                    i
                } else if let Ok(n) = idx_part.parse::<usize>() {
                    n
                } else {
                    rest = &after_open[close + 1..];
                    continue;
                };
                let key = field_main[lb + 1..rb].trim().trim_matches(['\'', '"']);
                if let Some(&dict_var) = arg_vars.get(arg_idx)
                    && !key.is_empty()
                {
                    let loaded = fb.alloc_tmp();
                    fb.emit(
                        MapleInst {
                            op: OP_LOAD_KEY,
                            aux: 1,
                            dst: loaded,
                            src1: dict_var,
                            src2: 0,
                            imm: fnv1a_56(key.as_bytes()),
                        },
                        span,
                    );
                    format_subscript_vars.push(loaded);
                    subscripted_arg_indices.insert(arg_idx);
                }
            } else if field_main.is_empty() {
                auto_idx += 1;
            }
            rest = &after_open[close + 1..];
        }
    }

    let extra_all_const = format_subscript_vars.is_empty()
        && arg_vars[start_idx..]
            .iter()
            .all(|av| fb.var_const_str.contains_key(av) || fb.var_const_int.contains_key(av));
    let is_fmt_call = matches!(method_lower, "format" | "format!" | "sprintf" | "fmt");
    let merge_aux = if is_fmt_call || matches!(method_lower, "append" | "concat" | "push_str") {
        MERGE_STR_CONCAT
    } else {
        0
    };
    let fmt_str_opt = if is_fmt_call {
        recv_const_fmt.as_deref().or(arg0_const_fmt.as_deref())
    } else {
        None
    };
    if let Some(fs) = fmt_str_opt
        && format_subscript_vars.is_empty()
    {
        let val_args = if recv_val.is_some() {
            arg_vars
        } else if arg_vars.len() > 1 {
            &arg_vars[1..]
        } else {
            &[]
        };
        let (parts, used_count) = split_format_parts(fs, val_args);
        let (mut fmt_acc, _) = emit_interleaved_str_parts(fb, &parts, span);
        for &extra_v in val_args.iter().skip(used_count) {
            let tmp = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: MERGE_STR_CONCAT,
                    dst: tmp,
                    src1: fmt_acc,
                    src2: extra_v,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(tmp, fmt_acc, extra_v);
            fmt_acc = tmp;
        }
        acc = fmt_acc;
    } else {
        for (rel_idx, &av) in arg_vars[start_idx..].iter().enumerate() {
            let abs_idx = start_idx + rel_idx;
            if subscripted_arg_indices.contains(&abs_idx) {
                continue;
            }
            let tmp = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: merge_aux,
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
        for loaded_v in format_subscript_vars {
            let tmp = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: merge_aux,
                    dst: tmp,
                    src1: acc,
                    src2: loaded_v,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(tmp, acc, loaded_v);
            acc = tmp;
        }
    }
    if extra_all_const {
        fb.record_derived_from(acc, primary_var);
        if let Some(&orig) = fb.encoded_vars.get(&primary_var) {
            fb.encoded_vars.insert(acc, orig);
        }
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
            | "as_ptr"
            | "as_c_str"
            | "as_bytes"
            | "as_str"
            | "to_string"
            | "to_owned"
            | "into_bytes"
            | "c_str"
            | "getbytes"
            | "tobytes"
    ) && let Some(tpl) = orig_tpl
    {
        // Keep original dynamic template across encoding/fallback/slice/FFI-pointer transforms
        if tpl.contains(TAINT_SENTINEL) {
            fb.var_template_str.insert(acc, tpl);
        }
    }

    // Go free-function `append(slice, x, ...)` preserves tracked ordered list elements on the returned slice.
    if method_lower == "append"
        && recv_val.is_none()
        && arg_vars.len() >= 2
        && let Some(mut items) = fb.var_list_items.get(&arg_vars[0]).cloned()
    {
        for &av in &arg_vars[1..] {
            if items.len() < MAX_LIST_TRACKED_ITEMS {
                items.push(av);
            }
        }
        fb.var_list_items.insert(acc, items);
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
    // Hardware CharSet128 breakout verification:
    // - For XPathI (9) / CodeI (10) where every tainted slot is strictly inside `'...'` or `"..."`,
    //   intersect `arg_var` with the exact breakout charset (`'` / `'"\`): if the variable's charset
    //   excludes the required quote breakout character, assembly clears `ALL_INJECTION_HAZ` and proves safety!
    // - For Header Injection (12), intersect with `{\r, \n}` so URL-encoded / CRLF-scrubbed values
    //   (e.g. `Set-Cookie` headers) are proven safe directly in assembly!
    let sink_var = if matches!(rule_id, 9 | 10)
        && let Some(tpl) = fb.var_template_str.get(&arg_var).cloned()
        && let Some(req_cs) = quoted_slot_breakout_charset(rule_id, &tpl)
    {
        let mask_idx = fb.intern_charset_mask(req_cs);
        let checked = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_CHARSET_INTERSECT,
                aux: 0,
                dst: checked,
                src1: arg_var,
                src2: 0,
                imm: mask_idx,
            },
            span,
        );
        fb.emit_copy_metadata(checked, arg_var);
        checked
    } else if rule_id == 12 {
        let crlf_cs = MapleCharSet128::from_bytes(b"\r\n");
        let mask_idx = fb.intern_charset_mask(crlf_cs);
        let checked = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_CHARSET_INTERSECT,
                aux: 0,
                dst: checked,
                src1: arg_var,
                src2: 0,
                imm: mask_idx,
            },
            span,
        );
        fb.emit_copy_metadata(checked, arg_var);
        checked
    } else {
        arg_var
    };

    let (blk, local_off) = fb.emit(
        MapleInst {
            op: OP_SINK,
            aux: 0,
            dst: rule_id as u16,
            src1: sink_var,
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
    if fb.language == "python" {
        try_extract_python_plain_string_literal_guard(fb, cond, &mut out);
    }
    out
}

fn extract_python_quote_char(raw: &str) -> Option<char> {
    let s = raw.trim();
    if matches!(
        s,
        "\"'\"" | "'\\''" | "\"\\'\"" | "'''\\''''" | "\"\"\"'\"\"\""
    ) {
        return Some('\'');
    }
    if matches!(
        s,
        "'\"'" | "\"\\\"\"" | "'\\\"'" | "\"\"\"\\\"\"\"\"" | "'''\"'''"
    ) {
        return Some('"');
    }
    None
}

/// Recognizes the defensive Python plain-string-literal guard enforcing that `x` is strictly
/// delimited by matching quotes `q` (`'` or `"`) with no interior `q` characters:
///   `if not x.startswith(q) or not x.endswith(q) or q in x[1:-1]: return / raise`
/// (and the conjunctive / outer-negated equivalents).
/// Emits `GuardSpec` clearing `HAZ_CODEI` on the validated branch (`on_true = false` for early-exit
/// disjunctions, so `OP_GUARD_SANITIZE(HAZ_CODEI)` holds on the fallthrough path when the body exits).
fn try_extract_python_plain_string_literal_guard(
    fb: &mut FnBuilder<'_>,
    mut cond: NodeRef<'_, '_>,
    out: &mut Vec<GuardSpec>,
) {
    fn unwrap_with_neg<'t, 'g>(mut n: NodeRef<'t, 'g>, mut neg: bool) -> (NodeRef<'t, 'g>, bool) {
        for _ in 0..32 {
            let kids: Vec<_> = n
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if kids.len() == 1 {
                n = kids[0];
                continue;
            }
            if kids.len() == 3
                && node_text(kids[0]).trim() == "("
                && node_text(kids[2]).trim() == ")"
            {
                n = kids[1];
                continue;
            }
            if kids.len() == 2 && node_text(kids[0]).trim() == "not" {
                neg = !neg;
                n = kids[1];
                continue;
            }
            break;
        }
        (n, neg)
    }

    let mut outer_negated = false;
    (cond, outer_negated) = unwrap_with_neg(cond, outer_negated);

    let top_kids: Vec<_> = cond
        .children()
        .filter(|c| !node_text(*c).trim().is_empty())
        .collect();
    if top_kids.len() != 3 {
        return;
    }
    let top_op = node_text(top_kids[1]).trim();
    if !matches!(top_op, "or" | "and") {
        return;
    }
    let is_and = top_op == "and";

    fn flatten_bool_op<'t, 'g>(
        mut node: NodeRef<'t, 'g>,
        op_tok: &str,
        out: &mut Vec<NodeRef<'t, 'g>>,
        depth: u32,
    ) {
        if depth > 32 {
            return;
        }
        for _ in 0..32 {
            let kids: Vec<_> = node
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if kids.len() == 1 {
                node = kids[0];
                continue;
            }
            if kids.len() == 3
                && node_text(kids[0]).trim() == "("
                && node_text(kids[2]).trim() == ")"
            {
                node = kids[1];
                continue;
            }
            break;
        }
        let kids: Vec<_> = node
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if kids.len() == 3 && node_text(kids[1]).trim() == op_tok {
            flatten_bool_op(kids[0], op_tok, out, depth + 1);
            flatten_bool_op(kids[2], op_tok, out, depth + 1);
        } else {
            out.push(node);
        }
    }

    let mut clauses = Vec::new();
    flatten_bool_op(cond, top_op, &mut clauses, 0);
    if clauses.len() < 3 {
        return;
    }

    // Map `(var_id, quote_char)` -> `(bitmask, optional_parent_var)`:
    // bit 0 = startswith(q), bit 1 = endswith(q), bit 2 = q in x[1:-1]
    let mut tracker: HashMap<(u16, char), (u8, Option<u16>)> = HashMap::new();

    for clause in clauses {
        let (inner, clause_neg) = unwrap_with_neg(clause, false);

        // Pattern A: `x.startswith(q)` / `x.endswith(q)`
        if let Some(parts) = decompose_call(inner) {
            let (recv_opt, method) = split_callee(&parts.callee_raw);
            if matches!(method.as_str(), "startswith" | "endswith")
                && parts.args.len() == 1
                && let Some(q) = extract_python_quote_char(node_text(parts.args[0]))
                && clause_neg == !is_and
            {
                let target_opt = parts
                    .receiver_node
                    .and_then(|rn| resolve_guarded_target(fb, rn))
                    .or_else(|| {
                        let r = recv_opt?;
                        let norm = normalize_var_name(fb.language, r.trim());
                        fb.var_ids.get(&norm).map(|&vid| (vid, None, false))
                    });
                if let Some((vid, pvar, _)) = target_opt {
                    let bit = if method == "startswith" { 0b001 } else { 0b010 };
                    let entry = tracker.entry((vid, q)).or_insert((0, pvar));
                    entry.0 |= bit;
                    if entry.1.is_none() {
                        entry.1 = pvar;
                    }
                    continue;
                }
            }
        }

        // Pattern B: `q in x[1:-1]` / `q not in x[1:-1]`
        let ckids: Vec<_> = inner
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        let mem_parts: Option<(NodeRef<'_, '_>, NodeRef<'_, '_>, bool)> =
            if ckids.len() == 3 && node_text(ckids[1]).trim() == "in" {
                Some((ckids[0], ckids[2], clause_neg))
            } else if ckids.len() == 4
                && node_text(ckids[1]).trim() == "not"
                && node_text(ckids[2]).trim() == "in"
            {
                Some((ckids[0], ckids[3], !clause_neg))
            } else {
                None
            };
        if let Some((lhs, mut rhs, in_neg)) = mem_parts
            && in_neg == is_and
            && let Some(q) = extract_python_quote_char(node_text(lhs))
        {
            for _ in 0..32 {
                let rkids: Vec<_> = rhs
                    .children()
                    .filter(|c| !node_text(*c).trim().is_empty())
                    .collect();
                if rkids.len() == 1 {
                    rhs = rkids[0];
                    continue;
                }
                if rkids.len() == 3
                    && node_text(rkids[0]).trim() == "("
                    && node_text(rkids[2]).trim() == ")"
                {
                    rhs = rkids[1];
                    continue;
                }
                break;
            }
            let rkids: Vec<_> = rhs
                .children()
                .filter(|c| !node_text(*c).trim().is_empty())
                .collect();
            if rkids.len() == 4
                && node_text(rkids[1]).trim() == "["
                && node_text(rkids[3]).trim() == "]"
            {
                let slice_compact: String = node_text(rkids[2])
                    .chars()
                    .filter(|c| !c.is_whitespace())
                    .collect();
                if slice_compact == "1:-1"
                    && let Some((vid, pvar, _)) = resolve_guarded_target(fb, rkids[0])
                {
                    let entry = tracker.entry((vid, q)).or_insert((0, pvar));
                    entry.0 |= 0b100;
                    if entry.1.is_none() {
                        entry.1 = pvar;
                    }
                }
            }
        }
    }

    let on_true = is_and != outer_negated;
    for ((vid, _q), (bits, pvar)) in tracker {
        if bits == 0b111 {
            out.push(GuardSpec {
                var_id: vid,
                parent_var: pvar,
                clear_mask: HAZ_CODEI,
                charset_mask: None,
                clear_typestate: 0,
                on_true,
            });
        }
    }
}

/// Resolves a guarded target expression (`x`, `u.netloc`, `u.Hostname()`, `urlparse(bar).netloc`,
/// `str(p)`, `String(data)`, `parsed.hostname or ''`, `host ?? ""`, Bash `"$x"`) into
/// `(target_var_id, optional_root_parent_var, is_url_component)`.
fn resolve_guarded_target(
    fb: &mut FnBuilder<'_>,
    mut expr: NodeRef<'_, '_>,
) -> Option<(u16, Option<u16>, bool)> {
    // Iteratively unwrap single-child wrappers and parentheses
    for _ in 0..64 {
        let kids: Vec<_> = expr
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if kids.len() == 1 {
            expr = kids[0];
            continue;
        }
        if kids.len() == 3 && node_text(kids[0]).trim() == "(" && node_text(kids[2]).trim() == ")" {
            expr = kids[1];
            continue;
        }
        // Unwrap fallback expressions (`parsed.hostname or ''`, `host ?? ""`, `host || ""`)
        if kids.len() == 3
            && matches!(node_text(kids[1]).trim(), "or" | "??" | "||")
            && is_const_literal_text(node_text(kids[2]).trim())
        {
            expr = kids[0];
            continue;
        }
        // Unwrap PHP / C / Java / C# 4-child cast expressions: `(string)$data`, `(int)$x`, `(String)v`
        if kids.len() == 4 && node_text(kids[0]).trim() == "(" && node_text(kids[2]).trim() == ")" {
            expr = kids[3];
            continue;
        }
        // Unwrap PHP / C / Java / JS type-cast expressions: `(string)$data`, `(int)$x`, `data as string`
        if matches!(expr.kind(), "cast_expression" | "as_expression") {
            if let Some(&last) = kids.last()
                && node_text(kids[0]).trim() == "("
            {
                expr = last;
                continue;
            }
            if kids.len() >= 2 && node_text(kids[0]).trim().starts_with('(') {
                expr = *kids.last().unwrap();
                continue;
            }
            if kids.len() == 3 && node_text(kids[1]).trim() == "as" {
                expr = kids[0];
                continue;
            }
        }
        // Unwrap JS/Python string conversion calls: `String(data)`, `str(data)`, `data.toString()`, `data.trim()`
        if let Some(parts) = decompose_call(expr) {
            let cl = parts.callee_raw.to_ascii_lowercase();
            let (_, m) = split_callee(&parts.callee_raw);
            let ml = m.to_ascii_lowercase();
            if matches!(cl.as_str(), "string" | "str" | "tostring") && parts.args.len() == 1 {
                expr = parts.args[0];
                continue;
            }
            if matches!(ml.as_str(), "tostring" | "trim" | "strip")
                && parts.args.is_empty()
                && let Some(rn) = parts.receiver_node
            {
                expr = rn;
                continue;
            }
        }
        break;
    }

    let t = node_text(expr).trim();
    if fb.language == "bash" {
        let stripped = t
            .strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
            .unwrap_or(t)
            .trim();
        if let Some(rest) = stripped.strip_prefix('$') {
            let inner = rest
                .strip_prefix('{')
                .and_then(|s| s.strip_suffix('}'))
                .unwrap_or(rest);
            let name = inner
                .split([':', '-', '+', '=', '?', '/', '#', '%'])
                .next()
                .unwrap_or(inner)
                .trim();
            if is_simple_ident(name) {
                let v = fb.get_or_alloc_var(name);
                return Some((v, fb.root_parent_var(v), fb.url_derived_vars.contains(&v)));
            }
        }
    }
    if is_simple_ident(t.trim_start_matches('$')) {
        let v = fb.get_or_alloc_var(t);
        let pvar = fb.root_parent_var(v);
        let is_url = fb.url_derived_vars.contains(&v);
        return Some((v, pvar, is_url));
    }
    // C/C++ subscript target (`argv[1]` in `strlen(argv[1]) >= sizeof(buf)`): resolve base array var
    if is_c_or_cpp(fb.language)
        && let Some((obj_node, _)) = decompose_subscript(expr)
    {
        let obj_t = node_text(obj_node).trim();
        if is_simple_ident(obj_t) {
            let v = fb.get_or_alloc_var(obj_t);
            let pvar = fb.root_parent_var(v);
            let is_url = fb.url_derived_vars.contains(&v);
            return Some((v, pvar, is_url));
        }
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
    // Zero-arg URL/string accessor call: `u.Hostname()`, `u.Scheme()`, `str(p)`, `String(x)`,
    // `urlparse(bar).netloc`, `new URL(String(data)).hostname`
    let tl = t.to_ascii_lowercase();
    if tl.contains(".hostname()")
        || tl.contains(".scheme()")
        || tl.contains(".gethost()")
        || tl.contains(".netloc")
        || tl.contains(".hostname")
        || tl.starts_with("str(")
        || tl.starts_with("string(")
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

/// Helper for C `strcmp`/`strncmp`/`strcasecmp`/`strncasecmp` and POSIX `regexec(&re, x, ...)`
/// guards. `match_on_true` indicates whether `call == 0` (match/equal) holds on the TRUE branch.
fn try_extract_c_zero_return_guard(
    fb: &mut FnBuilder<'_>,
    call_node: NodeRef<'_, '_>,
    match_on_true: bool,
    guards: &mut Vec<GuardSpec>,
) -> bool {
    let unwrapped = unwrap_transparent_expr(call_node);
    let Some(parts) = decompose_call(unwrapped) else {
        return false;
    };
    let callee_lower = parts.callee_raw.to_ascii_lowercase();
    let args = parts.args;
    if matches!(
        callee_lower.as_str(),
        "strcmp" | "strncmp" | "strcasecmp" | "strncasecmp"
    ) && args.len() >= 2
    {
        let a0_t = node_text(args[0]).trim();
        let a1_t = node_text(args[1]).trim();
        let (target_opt, lit_opt) = if is_quoted_string_literal_text(a1_t) {
            (resolve_guarded_target(fb, args[0]), Some(a1_t))
        } else if is_quoted_string_literal_text(a0_t) {
            (resolve_guarded_target(fb, args[1]), Some(a0_t))
        } else {
            (None, None)
        };
        if let (Some((v, pvar, _)), Some(lit_raw)) = (target_opt, lit_opt) {
            let unq = unquote_regex_literal(lit_raw);
            let cs = MapleCharSet128::from_bytes(unq.as_bytes());
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask: ALL_INJECTION_HAZ,
                charset_mask: Some(cs),
                clear_typestate: 0,
                on_true: match_on_true,
            });
            return true;
        }
    }
    if callee_lower == "regexec" && args.len() >= 2 {
        let re_txt = node_text(args[0]).trim();
        let re_cs = extract_out_param_var(re_txt).and_then(|name| fb.lookup_regex_charset(&name));
        if let (Some(cs), Some((v, pvar, is_url))) = (re_cs, resolve_guarded_target(fb, args[1])) {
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
                on_true: match_on_true,
            });
            return true;
        }
    }
    false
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
    if depth > 32 {
        return;
    }
    // Unwrap transparent wrappers (matching `lower_expr`'s 64-level depth for Java!),
    // parentheses, Bash `[[ ... ]]` / `[ ... ]` (ignoring trailing `;` in Bash condition blocks),
    // and leading unary `!` / `not`.
    for _ in 0..64 {
        let kids: Vec<_> = cond
            .children()
            .filter(|c| {
                let t = node_text(*c).trim();
                !t.is_empty() && t != ";"
            })
            .collect();
        if kids.len() == 1 {
            cond = kids[0];
            continue;
        }
        if kids.len() == 3
            && ((node_text(kids[0]).trim() == "(" && node_text(kids[2]).trim() == ")")
                || (node_text(kids[0]).trim() == "[[" && node_text(kids[2]).trim() == "]]")
                || (node_text(kids[0]).trim() == "[" && node_text(kids[2]).trim() == "]"))
        {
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
    //    - `!negated && (&& | and)`: `A && B` -> guards with `on_true == true` hold on true;
    //      if BOTH sides have exact allowlist guards (`on_true == false`, `ALL_INJECTION_HAZ`) on
    //      the same variable (e.g. `if (strcmp(x, "a") != 0 && strcmp(x, "b") != 0) return;`),
    //      their charset union holds on the false/post-early-return branch!
    //    - `negated && (|| | or)`: `!(A || B) == !A && !B` -> guards with `on_true == true` hold
    //    - `!negated && (|| | or)`: `A || B` -> on FALSE branch `!(A || B) == !A && !B`, so
    //      guards with `on_true == false` hold on the false/post-early-return branch!
    //    - `negated && (&& | and)`: `!(A && B)` -> on FALSE branch `A && B`, so `on_true == false`
    if kids.len() >= 3 {
        let op = node_text(kids[1]).trim();
        if matches!(op, "&&" | "and" | "||" | "or") {
            let is_and = matches!(op, "&&" | "and");
            let keep_on_true = is_and != negated;
            let mut lhs_guards = Vec::new();
            let mut rhs_guards = Vec::new();
            extract_guard_sanitizers_rec(fb, kids[0], negated, &mut lhs_guards, depth + 1);
            extract_guard_sanitizers_rec(fb, kids[2], negated, &mut rhs_guards, depth + 1);
            for g in lhs_guards.iter().chain(rhs_guards.iter()) {
                if g.on_true == keep_on_true {
                    guards.push(g.clone());
                }
            }
            // Exact equality allowlist union across `&&` (e.g. `x != "a" && x != "b"` -> on FALSE, `x ∈ {"a", "b"}`)
            if is_and && !negated {
                for lg in &lhs_guards {
                    if !lg.on_true
                        && lg.clear_mask == ALL_INJECTION_HAZ
                        && let Some(lcs) = lg.charset_mask
                    {
                        for rg in &rhs_guards {
                            if !rg.on_true
                                && rg.var_id == lg.var_id
                                && rg.clear_mask == ALL_INJECTION_HAZ
                                && let Some(rcs) = rg.charset_mask
                            {
                                guards.push(GuardSpec {
                                    var_id: lg.var_id,
                                    parent_var: lg.parent_var.or(rg.parent_var),
                                    clear_mask: ALL_INJECTION_HAZ,
                                    charset_mask: Some(lcs.union(rcs)),
                                    clear_typestate: 0,
                                    on_true: false,
                                });
                            }
                        }
                    }
                }
            }
            return;
        }
    }

    // 0b. Simple identifier: truthiness null-check (`if x:` / `if not x: return`) AND
    //     Go comma-ok map allowlist check (`_, ok := allowed[x]; if !ok { return }`)
    let cond_txt = node_text(cond).trim();
    if is_simple_ident(cond_txt.trim_start_matches('$')) {
        let norm = normalize_var_name(fb.language, cond_txt);
        if let Some(&v) = fb.var_ids.get(&norm) {
            if fb.maybe_null_vars.contains(&v) || is_c_or_cpp(fb.language) {
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: None,
                    clear_mask: 0,
                    charset_mask: None,
                    clear_typestate: TS_MAYBE_NULL,
                    on_true: !negated,
                });
                if is_c_or_cpp(fb.language) {
                    // On the NULL branch (`!p`), allocation failed so `p` holds no heap memory to leak.
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: None,
                        clear_mask: 0,
                        charset_mask: None,
                        clear_typestate: TS_ALLOCATED,
                        on_true: negated,
                    });
                }
            }
            if let Some(&(map_var, key_var)) = fb.var_map_membership.get(&v) {
                let cs = fb.var_allowlist_charset.get(&map_var).copied().or_else(|| {
                    fb.var_ids.iter().find_map(|(name, &vid)| {
                        (vid == map_var)
                            .then(|| fb.module_allowlists.get(name).copied())
                            .flatten()
                    })
                });
                let is_allowlist_name = fb.var_ids.iter().any(|(name, &vid)| {
                    if vid != map_var {
                        return false;
                    }
                    let nl = name.to_ascii_lowercase();
                    nl.contains("allow")
                        || nl.contains("white")
                        || nl.contains("permit")
                        || nl.contains("valid")
                        || nl.contains("safe")
                });
                if cs.is_some() || is_allowlist_name {
                    guards.push(GuardSpec {
                        var_id: key_var,
                        parent_var: fb.root_parent_var(key_var),
                        clear_mask: if cs.is_some() {
                            ALL_INJECTION_HAZ
                        } else {
                            HAZ_SSRF | HAZ_PATH | HAZ_REDIRECT | HAZ_CMDI | HAZ_SQLI | HAZ_XSS
                        },
                        charset_mask: cs,
                        clear_typestate: 0,
                        on_true: !negated,
                    });
                }
            }
        }
        return;
    }

    // 0c. Go/Python/JS map allowlist subscript guard (`if !allowed[x] { return }` / `if allowed[x] { ... }`)
    if let Some((map_node, key_node)) = decompose_subscript(cond) {
        let map_txt = node_text(map_node).trim();
        if is_simple_ident(map_txt)
            && let Some((v, pvar, _)) = resolve_guarded_target(fb, key_node)
        {
            let cs = fb.lookup_allowlist_charset(map_txt);
            let ml = map_txt.to_ascii_lowercase();
            let is_allowlist_name = fb.language == "go"
                && (ml.contains("allow")
                    || ml.contains("white")
                    || ml.contains("permit")
                    || ml.contains("valid")
                    || ml.contains("safe"));
            if cs.is_some() || is_allowlist_name {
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
                return;
            }
        }
    }

    // 1. Boolean validator / regex / allowlist / negative-substring call
    if let Some(parts) = decompose_call(cond) {
        // 1-pre. C zero-return guards: `!strcmp(x, "lit")`, `if (strcmp(x, "lit")) return;`,
        //        `!regexec(&re, x, ...)`, `if (regexec(&re, x, ...)) return;`
        if try_extract_c_zero_return_guard(fb, cond, negated, guards) {
            return;
        }

        let callee_raw = parts.callee_raw;
        let callee_lower = callee_raw.to_ascii_lowercase();
        let args = parts.args;
        let (recv_opt, method) = split_callee(&callee_raw);
        let method_lower = method.to_ascii_lowercase();

        // 1a. Regex matching guards (`re.match(pat, x)`, `re.fullmatch(pat, x)`, `x.matches(pat)`,
        //     `regexp.MustCompile(pat).MatchString(x)`, `regexp.MatchString(pat, x)`, `/pat/.test(x)`,
        //     `preg_match(pat, x)`, Rust `re.is_match(x)`, C++ `std::regex_match(x, re)`)
        if matches!(callee_lower.as_str(), "std::regex_match" | "regex_match")
            && args.len() >= 2
            && let Some((v, pvar, is_url)) = resolve_guarded_target(fb, args[0])
        {
            let re_txt = node_text(args[1]).trim();
            let re_cs = if is_simple_ident(re_txt) {
                fb.lookup_regex_charset(re_txt)
            } else if let Some(pat) = extract_inline_regex_arg(re_txt) {
                charset::compile_anchored_regex_charset(&pat, false, false)
            } else {
                None
            };
            if let Some(cs) = re_cs {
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
        }

        // 1a-null. Rust Option nullability guards: `if opt.is_some()` / `if opt.is_none()`
        if fb.language == "rust"
            && matches!(method.as_str(), "is_some" | "is_none")
            && args.is_empty()
        {
            let target_info = parts
                .receiver_node
                .and_then(|rn| resolve_guarded_target(fb, rn))
                .or_else(|| {
                    recv_opt.as_deref().and_then(|r| {
                        is_simple_ident(r).then(|| {
                            let v = fb.get_or_alloc_var(r);
                            (v, fb.root_parent_var(v), false)
                        })
                    })
                });
            if let Some((v, _, _)) = target_info {
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: None,
                    clear_mask: 0,
                    charset_mask: None,
                    clear_typestate: TS_MAYBE_NULL,
                    on_true: (method == "is_some") != negated,
                });
                return;
            }
        }

        // 1a-php. PHP allowlist membership guards: `in_array($x, $allowed, true)` / `array_key_exists($k, $map)`
        if matches!(callee_lower.as_str(), "in_array" | "array_key_exists")
            && args.len() >= 2
            && let Some((v, pvar, is_url)) = resolve_guarded_target(fb, args[0])
        {
            let hay_txt = node_text(args[1]).trim();
            let cs = extract_literal_allowlist_strings(args[1])
                .and_then(|lits| charset::charset_for_literal_allowlist(&lits))
                .or_else(|| {
                    is_simple_ident(hay_txt.trim_start_matches('$'))
                        .then(|| fb.lookup_allowlist_charset(hay_txt))
                        .flatten()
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
            "matches" | "fullmatch" | "matchstring" | "is_match"
        ) || (method_lower == "test"
            && recv_opt.as_deref().is_some_and(|r| {
                r.trim().starts_with('/')
                    || r.to_ascii_lowercase().contains("reg")
                    || r.to_ascii_lowercase().contains("pat")
                    || fb.lookup_regex_charset(r).is_some()
            }))
            || (method_lower == "match"
                && recv_opt
                    .as_deref()
                    .is_some_and(|r| fb.lookup_regex_charset(r).is_some()));
        if is_regex_call {
            let (require_start, require_end) = match method_lower.as_str() {
                "fullmatch" | "matches" => (false, false),
                "match" => (false, true),
                _ => (true, true),
            };
            // Determine `(compiled_charset, target_arg_or_recv)`
            let mut regex_cs: Option<MapleCharSet128> = None;
            let mut target_info: Option<(u16, Option<u16>, bool)> = None;

            // Case A: `re.match(pat, x)` / `Pattern.matches(pat, x)` / `regexp.MatchString(pat, x)` / `preg_match($re, $x)`
            let mut saw_const_regex_pattern = false;
            if args.len() >= 2 {
                let pat_txt = node_text(args[0]).trim();
                if is_quoted_string_literal_text(pat_txt) {
                    saw_const_regex_pattern = true;
                    let pat = unquote_regex_literal(pat_txt);
                    regex_cs =
                        charset::compile_anchored_regex_charset(&pat, require_start, require_end);
                } else if is_simple_ident(pat_txt.trim_start_matches('$')) {
                    let norm = normalize_var_name(fb.language, pat_txt);
                    regex_cs = fb.lookup_regex_charset(pat_txt).or_else(|| {
                        fb.var_ids
                            .get(&norm)
                            .and_then(|v| fb.var_const_str.get(v))
                            .inspect(|_| {
                                saw_const_regex_pattern = true;
                            })
                            .and_then(|pat| {
                                charset::compile_anchored_regex_charset(
                                    pat,
                                    require_start,
                                    require_end,
                                )
                            })
                    });
                }
                target_info = resolve_guarded_target(fb, args[1]);
            }
            // Case B: `x.matches(pat)` (receiver is target, arg 0 is pattern)
            else if args.len() == 1
                && method_lower == "matches"
                && let Some(ref recv) = recv_opt
            {
                let pat_txt = node_text(args[0]).trim();
                if is_quoted_string_literal_text(pat_txt) {
                    saw_const_regex_pattern = true;
                    let pat = unquote_regex_literal(pat_txt);
                    regex_cs = charset::compile_anchored_regex_charset(&pat, false, false);
                } else if is_simple_ident(pat_txt.trim_start_matches('$')) {
                    let norm = normalize_var_name(fb.language, pat_txt);
                    regex_cs = fb.lookup_regex_charset(pat_txt).or_else(|| {
                        fb.var_ids
                            .get(&norm)
                            .and_then(|v| fb.var_const_str.get(v))
                            .inspect(|_| {
                                saw_const_regex_pattern = true;
                            })
                            .and_then(|pat| {
                                charset::compile_anchored_regex_charset(pat, false, false)
                            })
                    });
                }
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
                        saw_const_regex_pattern = true;
                        regex_cs = charset::compile_anchored_regex_charset(
                            rtrim,
                            require_start,
                            require_end,
                        );
                    } else if let Some(pat) = extract_inline_regex_arg(rtrim) {
                        saw_const_regex_pattern = true;
                        regex_cs = charset::compile_anchored_regex_charset(
                            &pat,
                            require_start,
                            require_end,
                        );
                    } else if is_simple_ident(rtrim) {
                        regex_cs = fb.lookup_regex_charset(rtrim);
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
            // Conservative: if regex pattern was a literal/const wildcard like `.*` or `/^.*$/`
            // that failed `compile_anchored_regex_charset`, do NOT fall through and falsely clear taint!
            if saw_const_regex_pattern
                || args
                    .first()
                    .is_some_and(|a| is_quoted_string_literal_text(node_text(*a).trim()))
            {
                return;
            }
        }

        // 1a-py. Python `any(c in bar for c in "'\"\\;")` negative char-denylist guard (safe on FALSE!)
        if fb.language == "python" && callee_lower == "any" && args.len() == 1 {
            let gen_txt = node_text(args[0]).trim();
            if let Some((before_for, after_for)) = gen_txt.split_once(" for ")
                && let Some((_, target_part)) = before_for.split_once(" in ")
                && let Some((_, chars_part)) = after_for.split_once(" in ")
            {
                let target_name = target_part.trim();
                let chars_lit = chars_part.trim();
                if is_simple_ident(target_name) && is_quoted_string_literal_text(chars_lit) {
                    let norm = normalize_var_name(fb.language, target_name);
                    if let Some(&v) = fb.var_ids.get(&norm) {
                        let unesc = charset::unescape_literal_bytes(&unquote_string(chars_lit));
                        let cs = charset::charset_excluding_bytes(&unesc);
                        let clear_mask = charset::hazards_cleared_by_charset(cs);
                        guards.push(GuardSpec {
                            var_id: v,
                            parent_var: fb.root_parent_var(v),
                            clear_mask,
                            charset_mask: Some(cs),
                            clear_typestate: 0,
                            on_true: negated,
                        });
                        return;
                    }
                }
            }
        }

        // 1a-c. Verified C/C++ `<ctype.h>` char-class validator functions in current file
        //       (e.g. `if (!is_valid(s)) return;`): emit their EXACT proven charset!
        if is_c_or_cpp(fb.language)
            && let Some(&cs) = fb.file_ctx.c_char_validators.get(&method)
            && let Some(&a0) = args.first()
            && let Some((v, pvar, _)) = resolve_guarded_target(fb, a0)
        {
            let clear_mask = charset::hazards_cleared_by_charset(cs);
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
                        recv_opt
                            .as_deref()
                            .and_then(|r| fb.lookup_allowlist_charset(r))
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
        //     Do NOT speculatively trust a `validate*`/`isValid*`/`sanitize*` helper defined in the current
        //     file unless it was verified as a real validator (e.g. `c_char_validators` above)!
        let is_named_validator = method_lower.starts_with("is_safe")
            || method_lower.starts_with("issafe")
            || method_lower.starts_with("verify_")
            || method_lower.starts_with("validate")
            || method_lower.starts_with("is_valid")
            || method_lower.starts_with("isvalid")
            || method_lower.starts_with("sanitize");
        let is_local_unverified_validator =
            is_named_validator && fb.file_ctx.defined_fns.contains(&method);
        if !is_local_unverified_validator
            && let Some(clear_mask) = catalog::classify_guard_predicate(&callee_raw, &method)
        {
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
        //     Skip if the callee is defined locally in the current file (unverified local helper).
        if fb.file_ctx.defined_fns.contains(&method) {
            return;
        }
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

    // 3. Binary comparisons: Bash `=~` / glob, `in`, `is None`, `==`, `!=`
    if kids.len() >= 3 {
        let op = node_text(kids[1]).trim();
        let lhs_t = node_text(kids[0]).trim();
        let rhs_t = node_text(kids[2]).trim();

        // 3a. Bash `[[ "$x" =~ $re ]]` / `[[ ! "$x" =~ $re ]]`
        if fb.language == "bash" && op == "=~" {
            if let Some((v, pvar, is_url)) = resolve_guarded_target(fb, kids[0]) {
                let rhs_unq = rhs_t
                    .strip_prefix('"')
                    .and_then(|s| s.strip_suffix('"'))
                    .unwrap_or(rhs_t)
                    .trim();
                let pat_opt = if let Some(rest) = rhs_unq.strip_prefix('$') {
                    let var_n = rest
                        .strip_prefix('{')
                        .and_then(|s| s.strip_suffix('}'))
                        .unwrap_or(rest)
                        .trim();
                    let norm = normalize_var_name(fb.language, var_n);
                    fb.var_ids
                        .get(&norm)
                        .and_then(|rv| fb.var_const_str.get(rv).cloned())
                } else {
                    Some(unquote_string(rhs_t))
                };
                if let Some(pat) = pat_opt
                    && let Some(cs) = charset::compile_anchored_regex_charset(&pat, true, true)
                {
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
                }
            }
            return;
        }

        // 3b. Bash `[[ "$x" == /var/app/data/* ]]` / `[[ "$x" != *..* ]]` / `[[ "$x" == "lit" ]]`
        if fb.language == "bash" && matches!(op, "==" | "=" | "!=") {
            if let Some((v, pvar, _)) = resolve_guarded_target(fb, kids[0]) {
                let is_eq = matches!(op, "==" | "=");
                let rhs_unq = unquote_string(rhs_t);
                if rhs_unq.contains("..") {
                    // Negative traversal glob (`[[ "$x" == *..* ]]` -> safe on false; `!= *..*` -> safe on true)
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask: HAZ_PATH,
                        charset_mask: None,
                        clear_typestate: 0,
                        on_true: if is_eq { negated } else { !negated },
                    });
                } else if rhs_unq.ends_with('*') && rhs_unq.starts_with('/') {
                    // Prefix directory glob (`[[ "$x" == /var/app/data/* ]]`)
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask: HAZ_PATH,
                        charset_mask: None,
                        clear_typestate: 0,
                        on_true: if is_eq { !negated } else { negated },
                    });
                } else if !rhs_unq.contains('*')
                    && !rhs_unq.contains('?')
                    && !rhs_unq.starts_with('$')
                {
                    let cs = MapleCharSet128::from_bytes(rhs_unq.as_bytes());
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: pvar,
                        clear_mask: ALL_INJECTION_HAZ,
                        charset_mask: Some(cs),
                        clear_typestate: 0,
                        on_true: if is_eq { !negated } else { negated },
                    });
                }
            }
            return;
        }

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

            // C `strcmp(x, "lit") == 0` / `!= 0` and POSIX `regexec(&re, x, ...) == 0` / `!= 0`
            if rhs_t == "0"
                && try_extract_c_zero_return_guard(fb, kids[0], effective_on_true, guards)
            {
                return;
            }
            if lhs_t == "0"
                && try_extract_c_zero_return_guard(fb, kids[2], effective_on_true, guards)
            {
                return;
            }

            // Boolean/integer-result predicate comparisons:
            // `preg_match($re, $x) == 1` / `=== 1` / `!= 0` / `!== 0` / `== true` (and negated `== 0` / `!== 1` / `== false`)
            let lhs_call = decompose_call(unwrap_transparent_expr(kids[0]));
            let rhs_call = decompose_call(unwrap_transparent_expr(kids[2]));
            if lhs_call.is_some()
                && matches!(rhs_t, "1" | "true" | "True" | "0" | "false" | "False")
            {
                let rhs_truthy = matches!(rhs_t, "1" | "true" | "True");
                let call_negated = if rhs_truthy {
                    !effective_on_true
                } else {
                    effective_on_true
                };
                extract_guard_sanitizers_rec(fb, kids[0], call_negated, guards, depth + 1);
                return;
            }
            if rhs_call.is_some()
                && matches!(lhs_t, "1" | "true" | "True" | "0" | "false" | "False")
            {
                let lhs_truthy = matches!(lhs_t, "1" | "true" | "True");
                let call_negated = if lhs_truthy {
                    !effective_on_true
                } else {
                    effective_on_true
                };
                extract_guard_sanitizers_rec(fb, kids[2], call_negated, guards, depth + 1);
                return;
            }

            // Nullability & Go error-validator guard (`x != null` / `p == NULL` / `p == nullptr` / `p == 0`)
            if (matches!(
                rhs_t,
                "None" | "null" | "nil" | "undefined" | "NULL" | "nullptr"
            ) || (is_c_or_cpp(fb.language) && rhs_t == "0"))
                && let Some((v, _, _)) = resolve_guarded_target(fb, kids[0])
            {
                if let Some(&(target_v, pvar, clear_mask)) = fb.var_err_validator.get(&v) {
                    guards.push(GuardSpec {
                        var_id: target_v,
                        parent_var: pvar,
                        clear_mask,
                        charset_mask: None,
                        clear_typestate: 0,
                        on_true: effective_on_true,
                    });
                }
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: None,
                    clear_mask: 0,
                    charset_mask: None,
                    clear_typestate: TS_MAYBE_NULL,
                    on_true: !effective_on_true,
                });
                if is_c_or_cpp(fb.language) {
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: None,
                        clear_mask: 0,
                        charset_mask: None,
                        clear_typestate: TS_ALLOCATED,
                        on_true: effective_on_true,
                    });
                }
                return;
            }
            if (matches!(
                lhs_t,
                "None" | "null" | "nil" | "undefined" | "NULL" | "nullptr"
            ) || (is_c_or_cpp(fb.language) && lhs_t == "0"))
                && let Some((v, _, _)) = resolve_guarded_target(fb, kids[2])
            {
                if let Some(&(target_v, pvar, clear_mask)) = fb.var_err_validator.get(&v) {
                    guards.push(GuardSpec {
                        var_id: target_v,
                        parent_var: pvar,
                        clear_mask,
                        charset_mask: None,
                        clear_typestate: 0,
                        on_true: effective_on_true,
                    });
                }
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: None,
                    clear_mask: 0,
                    charset_mask: None,
                    clear_typestate: TS_MAYBE_NULL,
                    on_true: !effective_on_true,
                });
                if is_c_or_cpp(fb.language) {
                    guards.push(GuardSpec {
                        var_id: v,
                        parent_var: None,
                        clear_mask: 0,
                        charset_mask: None,
                        clear_typestate: TS_ALLOCATED,
                        on_true: effective_on_true,
                    });
                }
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
        } else if is_c_or_cpp(fb.language) && matches!(op, "<" | "<=" | ">" | ">=") {
            // C/C++ upper-bounds guards clearing `HAZ_MEM_OOB`:
            // `n < cap`, `n <= cap`, `if (n >= cap) return;`, `if (n > sizeof(buf)) return;`,
            // `if (strlen(s) >= sizeof(buf)) return;`
            let resolve_len_or_var = |fb: &mut FnBuilder<'_>, n: NodeRef<'_, '_>| -> Option<u16> {
                if let Some((v, _, _)) = resolve_guarded_target(fb, n) {
                    return Some(v);
                }
                if let Some(parts) = decompose_call(unwrap_transparent_expr(n))
                    && matches!(
                        parts.callee_raw.to_ascii_lowercase().as_str(),
                        "strlen" | "strnlen" | "std::strlen"
                    )
                    && let Some(&a0) = parts.args.first()
                    && let Some((v, _, _)) = resolve_guarded_target(fb, a0)
                {
                    return Some(v);
                }
                None
            };
            let is_non_pos_literal = |s: &str| {
                let t = s.trim();
                t == "0" || t.starts_with('-')
            };
            let is_pos_bound_expr = |s: &str| {
                let t = s.trim();
                t.starts_with("sizeof")
                    || t.parse::<i64>().is_ok_and(|v| v > 0)
                    || (!is_non_pos_literal(t) && !t.is_empty())
            };
            let lhs_is_bound_const =
                lhs_t.starts_with("sizeof") || lhs_t.parse::<i64>().is_ok_and(|v| v > 0);

            if !lhs_is_bound_const
                && is_pos_bound_expr(rhs_t)
                && let Some(v) = resolve_len_or_var(fb, kids[0])
            {
                // `v < cap` / `v <= cap` -> bounded on TRUE; `v > cap` / `v >= cap` -> bounded on FALSE
                let bounded_on_true = matches!(op, "<" | "<=");
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: fb.root_parent_var(v),
                    clear_mask: HAZ_MEM_OOB,
                    charset_mask: None,
                    clear_typestate: 0,
                    on_true: if bounded_on_true { !negated } else { negated },
                });
            } else if lhs_is_bound_const && let Some(v) = resolve_len_or_var(fb, kids[2]) {
                // `cap > v` / `cap >= v` -> bounded on TRUE; `cap < v` / `cap <= v` -> bounded on FALSE
                let bounded_on_true = matches!(op, ">" | ">=");
                guards.push(GuardSpec {
                    var_id: v,
                    parent_var: fb.root_parent_var(v),
                    clear_mask: HAZ_MEM_OOB,
                    charset_mask: None,
                    clear_typestate: 0,
                    on_true: if bounded_on_true { !negated } else { negated },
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
                is_simple_ident(rhs_t)
                    .then(|| fb.lookup_allowlist_charset(rhs_t))
                    .flatten()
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
        Some(unquote_regex_literal(inner))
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
                        top.file_ctx,
                    );
                    fb.is_constructor = is_ctor;
                    fb.class_field_flows = file.class_fields.clone();
                    fb.module_allowlists = top.collect_named_allowlists();
                    fb.module_regexes = top.collect_named_regexes();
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

        // Record and lower Kotlin/Swift class-level field declarations & initializers
        // (`val x = expr`, `private val svc: UserService = ...`, `let secret = "..."`, `static var ...`)
        if matches!(lang, FlatLang::Kotlin | FlatLang::Swift)
            && !class_stack.is_empty()
            && matches!(txt, "val" | "var" | "let")
            && i + 1 < items.len()
            && items[i + 1].kind() == "identifier"
        {
            let fname = node_text(items[i + 1]).trim().to_string();
            let stmt_end = find_flat_stmt_end(items, i);
            if i + 3 < stmt_end
                && node_text(items[i + 2]).trim() == ":"
                && let Some(fields_map) = class_fields.last_mut()
            {
                let ftype = node_text(items[i + 3]).trim();
                if let Some(clean_ty) = normalize_type_name(ftype) {
                    fields_map.insert(fname.clone(), clean_ty);
                }
            }
            if let Some(eq_rel) = items[i + 2..stmt_end]
                .iter()
                .position(|n| node_text(*n).trim() == "=")
            {
                let eq_idx = i + 2 + eq_rel;
                let rhs_slice = &items[eq_idx + 1..stmt_end];
                let field_span = (
                    node_span(items[i]).0,
                    items[stmt_end - 1].byte_range().end as u32,
                );
                let rhs_var = lower_flat_expr(top, rhs_slice, lang, field_span, 0);
                let rhs_raw: String = rhs_slice.iter().map(|n| node_text(*n)).collect();
                check_flat_direct_assign(top, &fname, rhs_var, rhs_raw.trim(), field_span);
                if let Some(inferred_ty) = infer_type_from_rhs_text(rhs_raw.trim())
                    && let Some(fields_map) = class_fields.last_mut()
                {
                    fields_map.entry(fname.clone()).or_insert(inferred_ty);
                }
                let fvar = top.get_or_alloc_var(&fname);
                top.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst: fvar,
                        src1: rhs_var,
                        src2: 0,
                        imm: 0,
                    },
                    field_span,
                );
                top.emit_copy_metadata(fvar, rhs_var);
                if let Some(cls) = class_stack.last().cloned() {
                    let sm = top.var_source_mask.get(&rhs_var).copied().unwrap_or(0);
                    if sm != 0 {
                        merge_field_flow(
                            &mut file.class_fields,
                            (cls, fname),
                            FieldFlow {
                                from_ctor_param: None,
                                source_mask: sm,
                            },
                        );
                    }
                }
                i = stmt_end;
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
                    let fn_span = (node_span(node).0, node_span(items[bidx]).1);
                    let inner = flat_block_inner(items[bidx], lang);
                    // Kotlin TLS bypass (`rule_id = 19`, CWE-295):
                    // - `X509TrustManager` empty `checkServerTrusted(...) {}`
                    // - `HostnameVerifier` `verify(...) { return true }`
                    if lang == FlatLang::Kotlin {
                        let non_punct: Vec<&str> = inner
                            .iter()
                            .map(|n| node_text(*n).trim())
                            .filter(|t| !t.is_empty() && !matches!(*t, ";" | "\n"))
                            .collect();
                        if name == "checkServerTrusted" && non_punct.is_empty() {
                            file.direct_findings.push(DirectFinding {
                                file_id: file.file_id,
                                function_name: qualified_name.clone(),
                                rule_id: 19,
                                start_byte: fn_span.0,
                                end_byte: fn_span.1,
                                message: "Empty `checkServerTrusted` implementation disables TLS certificate validation".to_string(),
                                matched_text: "checkServerTrusted".to_string(),
                            });
                        } else if name == "verify"
                            && params.len() == 2
                            && (non_punct == ["true"] || non_punct == ["return", "true"])
                        {
                            file.direct_findings.push(DirectFinding {
                                file_id: file.file_id,
                                function_name: qualified_name.clone(),
                                rule_id: 19,
                                start_byte: fn_span.0,
                                end_byte: fn_span.1,
                                message: "`HostnameVerifier.verify` unconditionally returns `true`, disabling hostname verification".to_string(),
                                matched_text: "verify".to_string(),
                            });
                        }
                    }
                    let mut fb = FnBuilder::new(
                        "",
                        file.language,
                        file.file_id,
                        name,
                        qualified_name,
                        class_name,
                        fn_span,
                        is_entry,
                        std::mem::take(&mut pending_decs),
                        top.file_ctx,
                    );
                    fb.is_constructor = is_ctor;
                    fb.class_field_flows = file.class_fields.clone();
                    fb.module_allowlists = top.collect_named_allowlists();
                    fb.module_regexes = top.collect_named_regexes();
                    fb.seed_class_fields(class_fields);
                    fb.seed_params(&params, has_route);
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
                    let rhs_txt: String = items[eq_idx + 1..end]
                        .iter()
                        .map(|n| node_text(*n))
                        .collect();
                    let end_byte = items
                        .get(end.saturating_sub(1))
                        .map_or(node_span(node).1, |n| node_span(*n).1);
                    let class_name = class_stack.last().cloned();
                    let qualified_name = match &class_name {
                        Some(c) => format!("{c}.{name}"),
                        None => name.clone(),
                    };
                    if name == "verify" && params.len() == 2 && rhs_txt.trim() == "true" {
                        file.direct_findings.push(DirectFinding {
                            file_id: file.file_id,
                            function_name: qualified_name.clone(),
                            rule_id: 19,
                            start_byte: node_span(node).0,
                            end_byte,
                            message: "`HostnameVerifier.verify` unconditionally returns `true`, disabling hostname verification".to_string(),
                            matched_text: "verify".to_string(),
                        });
                    }
                    let has_route = pending_decs
                        .iter()
                        .any(|d| catalog::is_entrypoint_decorator(d));
                    let is_entry = catalog::is_entrypoint_signature(
                        file.language,
                        &name,
                        &params,
                        &pending_decs,
                    );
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
                        top.file_ctx,
                    );
                    fb.class_field_flows = file.class_fields.clone();
                    fb.module_allowlists = top.collect_named_allowlists();
                    fb.module_regexes = top.collect_named_regexes();
                    fb.seed_class_fields(class_fields);
                    fb.seed_params(&params, has_route);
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

    // Swift `guard <clauses...> else { ... }` (supports `guard let x = expr`, `guard let (a, b) = expr`,
    // `guard cond`, and multi-clause `guard let url = URL(string: s), let host = url.host, allowed.contains(host) else { throw ... }`)
    if lang == FlatLang::Swift && (kind == "guard" || txt == "guard") {
        let mut else_pos = None;
        let mut j = i + 1;
        while j + 1 < items.len() {
            if (items[j].kind() == "else" || node_text(items[j]).trim() == "else")
                && items[j + 1].kind() == "block"
            {
                else_pos = Some(j);
                break;
            }
            j += 1;
        }
        if let Some(ep) = else_pos {
            let clauses_slice = &items[i + 1..ep];
            let else_block_node = items[ep + 1];
            let clauses = split_flat_args(clauses_slice);
            let mut on_true_guards: Vec<GuardSpec> = Vec::new();

            for cl in clauses {
                if cl.is_empty() {
                    continue;
                }
                let first_t = node_text(cl[0]).trim();
                if matches!(first_t, "let" | "var")
                    && let Some(eq_pos) = cl.iter().position(|n| node_text(*n).trim() == "=")
                    && eq_pos >= 2
                {
                    let rhs_slice = &cl[eq_pos + 1..];
                    let rhs_var = lower_flat_expr(fb, rhs_slice, lang, span, depth + 1);
                    let rhs_raw: String = rhs_slice.iter().map(|n| node_text(*n)).collect();
                    if cl[1].kind() == "parenthesized" {
                        let tup_inner = flat_block_inner(cl[1], lang);
                        for seg in split_flat_args(&tup_inner) {
                            if let Some(id_node) = seg.first()
                                && is_ident_node(*id_node)
                            {
                                let bn = node_text(*id_node).trim();
                                if bn != "_" {
                                    let dst = fb.get_or_alloc_var(bn);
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
                        }
                    } else {
                        let name = node_text(cl[1]).trim();
                        if eq_pos >= 4 && node_text(cl[2]).trim() == ":" {
                            fb.record_var_type(name, node_text(cl[3]).trim());
                        }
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
                        if !fb.derived_from.contains_key(&dst) {
                            fb.record_derived_from(dst, rhs_var);
                        }
                    }
                } else {
                    let prev_cond = fb.in_condition;
                    fb.in_condition = true;
                    let _ = lower_flat_expr(fb, cl, lang, span, depth + 1);
                    fb.in_condition = prev_cond;
                    for g in extract_flat_guard_sanitizers(fb, cl, lang) {
                        if g.on_true {
                            on_true_guards.push(g);
                        }
                    }
                }
            }

            // Branch to `cont_blk` (guard passed) vs `else_blk` (must exit in Swift — never joins!)
            let cond_var = fb.emit_unknown_clean(span);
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
            let cont_blk = fb.new_block();
            let else_blk = fb.new_block();
            fb.set_branch_edges(cblk, cont_blk, else_blk);

            let snap = fb.snapshot_flow_state();
            fb.switch_to(else_blk);
            let einner = flat_block_inner(else_block_node, lang);
            lower_flat_stmts(fb, &einner, lang, depth + 1);
            fb.mark_terminated();
            fb.restore_flow_state(&snap);

            fb.switch_to(cont_blk);
            for g in &on_true_guards {
                emit_guard_spec(fb, g, span);
            }
            return (ep + 2 - i, None);
        }
    }

    // Kotlin / Swift `if (cond) { ... } else { ... }` (including braceless single-stmt Kotlin `if`)
    if matches!(lang, FlatLang::Kotlin | FlatLang::Swift) && (kind == "if" || txt == "if") {
        // Braceless Kotlin `if (cond) stmt` (e.g. `if (!ok) return@get`)
        if lang == FlatLang::Kotlin
            && i + 2 < items.len()
            && items[i + 1].kind() == "parenthesized"
            && items[i + 2].kind() != "block"
        {
            let cond_inner = flat_block_inner(items[i + 1], lang);
            let prev_cond = fb.in_condition;
            fb.in_condition = true;
            let cond_var = lower_flat_expr(fb, &cond_inner, lang, span, depth + 1);
            fb.in_condition = prev_cond;
            let guards = extract_flat_guard_sanitizers(fb, &cond_inner, lang);
            let then_end = find_flat_stmt_end(items, i + 2);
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

            let pre_snap = fb.snapshot_flow_state();
            fb.switch_to(tblk);
            for g in &guards {
                if g.on_true {
                    emit_guard_spec(fb, g, span);
                }
            }
            lower_flat_stmts(fb, &items[i + 2..then_end], lang, depth + 1);
            let ttail = fb.cur_block;
            let tterm = fb.is_cur_terminated();
            let tsnap = fb.snapshot_flow_state();
            fb.connect_fallthrough(ttail, mblk);

            fb.restore_flow_state(&pre_snap);
            fb.switch_to(fblk);
            for g in &guards {
                if !g.on_true {
                    emit_guard_spec(fb, g, span);
                }
            }
            let ftail = fb.cur_block;
            let fsnap = fb.snapshot_flow_state();
            fb.connect_fallthrough(ftail, mblk);

            if tterm {
                fb.restore_flow_state(&fsnap);
            } else {
                fb.join_flow_states(&tsnap, &fsnap);
            }
            fb.switch_to(mblk);
            return (then_end - i, None);
        }

        let mut j = i + 1;
        let cond_start = j;
        while j < items.len() && items[j].kind() != "block" {
            j += 1;
        }
        if j < items.len() && items[j].kind() == "block" {
            let cond_slice = &items[cond_start..j];
            let unwrapped_cond: Vec<NodeRef<'_, '_>>;
            let cond_eff: &[NodeRef<'_, '_>] =
                if cond_slice.len() == 1 && cond_slice[0].kind() == "parenthesized" {
                    unwrapped_cond = flat_block_inner(cond_slice[0], lang);
                    &unwrapped_cond
                } else {
                    cond_slice
                };
            let prev_cond = fb.in_condition;
            fb.in_condition = true;
            let cond_var = lower_flat_expr(fb, cond_eff, lang, span, depth + 1);
            fb.in_condition = prev_cond;
            let guards = extract_flat_guard_sanitizers(fb, cond_eff, lang);

            let then_block_node = items[j];
            let mut next_i = j + 1;
            let mut else_block_node = None;
            let mut else_if_idx = None;
            if next_i + 1 < items.len()
                && (items[next_i].kind() == "else" || node_text(items[next_i]).trim() == "else")
            {
                if items[next_i + 1].kind() == "block" {
                    else_block_node = Some(items[next_i + 1]);
                    next_i += 2;
                } else if items[next_i + 1].kind() == "if"
                    || node_text(items[next_i + 1]).trim() == "if"
                {
                    else_if_idx = Some(next_i + 1);
                }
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

            let pre_snap = fb.snapshot_flow_state();
            fb.switch_to(tblk);
            for g in &guards {
                if g.on_true {
                    emit_guard_spec(fb, g, span);
                }
            }
            let tinner = flat_block_inner(then_block_node, lang);
            lower_flat_stmts(fb, &tinner, lang, depth + 1);
            let ttail = fb.cur_block;
            let tterm = fb.is_cur_terminated();
            let tsnap = fb.snapshot_flow_state();
            fb.connect_fallthrough(ttail, mblk);

            fb.restore_flow_state(&pre_snap);
            fb.switch_to(fblk);
            for g in &guards {
                if !g.on_true {
                    emit_guard_spec(fb, g, span);
                }
            }
            if let Some(eb) = else_block_node {
                let einner = flat_block_inner(eb, lang);
                lower_flat_stmts(fb, &einner, lang, depth + 1);
            } else if let Some(eif) = else_if_idx {
                let (consumed_eif, _) = lower_flat_one_stmt(fb, items, eif, lang, depth + 1);
                next_i = eif + consumed_eif.max(1);
            }
            let ftail = fb.cur_block;
            let fterm = fb.is_cur_terminated();
            let fsnap = fb.snapshot_flow_state();
            fb.connect_fallthrough(ftail, mblk);

            match (tterm, fterm) {
                (true, false) => fb.restore_flow_state(&fsnap),
                (false, true) => fb.restore_flow_state(&tsnap),
                _ => fb.join_flow_states(&tsnap, &fsnap),
            }
            fb.switch_to(mblk);
            if tterm && fterm {
                fb.mark_terminated();
            }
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

    // Kotlin / Swift terminating `throw expr`
    if matches!(lang, FlatLang::Kotlin | FlatLang::Swift) && (kind == "throw" || txt == "throw") {
        let end = find_flat_stmt_end(items, i);
        if i + 1 < end {
            let _ = lower_flat_expr(fb, &items[i + 1..end], lang, span, depth + 1);
        }
        fb.mark_terminated();
        return (end - i, None);
    }

    // `return expr` and Kotlin labeled `return@get` / `return@post` / `return@...`
    if kind == "return" || txt == "return" || txt.starts_with("return@") {
        let end = find_flat_stmt_end(items, i);
        let mut expr_start = i + 1;
        if lang == FlatLang::Kotlin
            && expr_start + 1 < end
            && node_text(items[expr_start]).trim() == "@"
        {
            expr_start += 2;
        }
        let rv = if expr_start < end {
            lower_flat_expr(fb, &items[expr_start..end], lang, span, depth + 1)
        } else {
            fb.emit_unknown_clean(span)
        };
        emit_return_inst(fb, rv, span);
        return (end - i, None);
    }

    // `val x = expr` / `var x = expr` / `let x = expr` (with optional `: Type` annotation
    // and tuple destructuring `let (data, _) = expr` / `val (a, b) = expr`)
    if matches!(txt, "val" | "var" | "let") && i + 1 < items.len() {
        let end = find_flat_stmt_end(items, i);
        if items[i + 1].kind() == "parenthesized" {
            if let Some(eq_rel) = items[i + 2..end]
                .iter()
                .position(|n| node_text(*n).trim() == "=")
            {
                let rhs_start = i + 2 + eq_rel + 1;
                let rhs_slice = &items[rhs_start..end];
                let rhs_var = lower_flat_expr(fb, rhs_slice, lang, span, depth + 1);
                let tup_inner = flat_block_inner(items[i + 1], lang);
                for seg in split_flat_args(&tup_inner) {
                    if let Some(id_node) = seg.first()
                        && is_ident_node(*id_node)
                    {
                        let bn = node_text(*id_node).trim();
                        if bn != "_" {
                            let dst = fb.get_or_alloc_var(bn);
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
                }
            }
            return (end - i, None);
        }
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
        // Relational link for Ruby/Kotlin/Swift validator objects (`validator.field = data`):
        if !fb.var_const_str.contains_key(&rhs_var) && !fb.var_const_int.contains_key(&rhs_var) {
            fb.record_derived_from(obj_var, rhs_var);
        }
        // Track Swift `proc.executableURL = URL(fileURLWithPath: "/usr/bin/sips")` / `launchPath`
        if lang == FlatLang::Swift
            && matches!(field_name, "executableURL" | "launchPath")
            && let Some(bin_str) = fb.var_const_str.get(&rhs_var).cloned()
        {
            fb.var_exec_bin.insert(obj_var, bin_str);
        }
        // Track Swift `XMLParser.shouldResolveExternalEntities = true/false`
        if lang == FlatLang::Swift && field_name == "shouldResolveExternalEntities" {
            let rtrim = rhs_raw.trim();
            if rtrim.eq_ignore_ascii_case("true") {
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_SET,
                        dst: obj_var,
                        src1: 0,
                        src2: 0,
                        imm: TS_XML_UNSAFE,
                    },
                    span,
                );
                fb.xml_parser_vars.insert(obj_var);
            } else if rtrim.eq_ignore_ascii_case("false") {
                fb.emit(
                    MapleInst {
                        op: OP_TYPESTATE,
                        aux: TS_OP_CLEAR,
                        dst: obj_var,
                        src1: 0,
                        src2: 0,
                        imm: TS_XML_UNSAFE,
                    },
                    span,
                );
            }
        }
        // Track Kotlin `XMLInputFactory` property syntax: `factory.isSupportingExternalEntities = false`
        if lang == FlatLang::Kotlin
            && matches!(
                field_name,
                "isSupportingExternalEntities" | "isExpandEntityReferences"
            )
            && rhs_raw.trim().eq_ignore_ascii_case("false")
        {
            fb.emit(
                MapleInst {
                    op: OP_TYPESTATE,
                    aux: TS_OP_CLEAR,
                    dst: obj_var,
                    src1: 0,
                    src2: 0,
                    imm: TS_XML_UNSAFE,
                },
                span,
            );
        }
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
            let is_str_append =
                !fb.var_const_int.contains_key(&dst) && !fb.var_const_int.contains_key(&rhs_var);
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: if is_str_append { MERGE_STR_CONCAT } else { 0 },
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
            // Replay dict-literal key entries onto `dst` so key-sensitive `OP_LOAD_KEY(dst, k)`
            // sees entries stored on the temporary created by `lower_dict_literal`!
            if let Some(entries) = fb.var_dict_entries.get(&rhs_var).cloned() {
                for (k, val_v) in entries {
                    fb.emit(
                        MapleInst {
                            op: OP_STORE_KEY,
                            aux: 1,
                            dst,
                            src1: 0,
                            src2: val_v,
                            imm: fnv1a_56(k.as_bytes()),
                        },
                        span,
                    );
                }
            }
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
    let lhs_lower = lhs_name.trim().to_ascii_lowercase();
    let rhs_trim = rhs_raw.trim();
    // Swift `unarchiver.requiresSecureCoding = false` -> Unsafe Deserialization (`rule_id = 6`, CWE-502)
    if (lhs_lower == "requiressecurecoding" || lhs_lower.ends_with(".requiressecurecoding"))
        && rhs_trim.eq_ignore_ascii_case("false")
    {
        fb.push_direct(
            6,
            span,
            format!("`NSKeyedUnarchiver` secure coding disabled via `{lhs_name} = false`"),
            lhs_name,
        );
        return;
    }
    // Kotlin `cookie.apply { secure = false }` / `Cookie(...).apply { isSecure = false }`
    if matches!(
        lhs_lower.as_str(),
        "secure" | "issecure" | "httponly" | "ishttponly"
    ) && rhs_trim.eq_ignore_ascii_case("false")
        && fb
            .apply_recv_var
            .is_some_and(|rv| fb.cookie_vars.contains(&rv))
    {
        fb.push_direct(
            20,
            span,
            format!("Cookie security flag disabled inside `.apply` via `{lhs_name} = false`"),
            lhs_name,
        );
        return;
    }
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

    // Strip trailing semicolons and Swift force-unwrap `!` (`URL(string: x)!`)
    let mut end = slice.len();
    while end > 0
        && (node_text(slice[end - 1]).trim() == ";"
            || (lang == FlatLang::Swift && node_text(slice[end - 1]).trim() == "!"))
    {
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

    // Array literal: `[elem1, elem2, ...]` (e.g., Swift `proc.arguments = ["-c", q]`, `allowed = ["a", "b"]`)
    if slice.len() == 1 && slice[0].kind() == "bracketed" {
        let inner = flat_block_inner(slice[0], lang);
        let elem_slices = split_flat_args(&inner);
        let obj_var = fb.emit_unknown_clean(span);
        let mut elem_vars = Vec::with_capacity(elem_slices.len());
        let mut all_const: Option<Vec<String>> = Some(Vec::new());
        for (idx, esl) in elem_slices.into_iter().enumerate() {
            let ev = lower_flat_expr(fb, esl, lang, span, depth + 1);
            if elem_vars.len() < MAX_LIST_TRACKED_ITEMS {
                elem_vars.push(ev);
            }
            if let Some(ref mut lits) = all_const {
                if let Some(s) = fb.var_const_str.get(&ev) {
                    lits.push(s.clone());
                } else {
                    all_const = None;
                }
            }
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
        fb.var_list_items.insert(obj_var, elem_vars);
        if let Some(lits) = all_const
            && let Some(cs) = charset::charset_for_literal_allowlist(&lits)
        {
            fb.var_allowlist_charset.insert(obj_var, cs);
        }
        return obj_var;
    }

    // Kotlin expression-level `if (cond) then_expr else else_expr` with guard extraction
    if lang == FlatLang::Kotlin
        && slice.len() >= 4
        && (slice[0].kind() == "if" || node_text(slice[0]).trim() == "if")
        && slice[1].kind() == "parenthesized"
        && let Some(else_pos) = slice
            .iter()
            .skip(2)
            .position(|n| n.kind() == "else" || node_text(*n).trim() == "else")
            .map(|p| p + 2)
        && else_pos > 2
        && else_pos + 1 < slice.len()
    {
        let cond_inner = flat_block_inner(slice[1], lang);
        let prev_cond = fb.in_condition;
        fb.in_condition = true;
        let cond_var = lower_flat_expr(fb, &cond_inner, lang, span, depth + 1);
        fb.in_condition = prev_cond;
        let guards = extract_flat_guard_sanitizers(fb, &cond_inner, lang);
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
        let tv = lower_flat_expr(fb, &slice[2..else_pos], lang, span, depth + 1);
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
        let fv = lower_flat_expr(fb, &slice[else_pos + 1..], lang, span, depth + 1);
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
        return res_var;
    }

    // Swift / Ruby ternary expression `cond ? then_expr : else_expr` with guard extraction
    if slice.len() >= 5
        && let Some(q_pos) = slice.iter().position(|n| node_text(*n).trim() == "?")
        && q_pos > 0
        && let Some(c_pos) = slice[q_pos + 1..]
            .iter()
            .position(|n| node_text(*n).trim() == ":")
            .map(|p| q_pos + 1 + p)
        && c_pos > q_pos + 1
        && c_pos + 1 < slice.len()
    {
        let cond_sl = &slice[..q_pos];
        let prev_cond = fb.in_condition;
        fb.in_condition = true;
        let cond_var = lower_flat_expr(fb, cond_sl, lang, span, depth + 1);
        fb.in_condition = prev_cond;
        let guards = extract_flat_guard_sanitizers(fb, cond_sl, lang);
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
        let tv = lower_flat_expr(fb, &slice[q_pos + 1..c_pos], lang, span, depth + 1);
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
        let fv = lower_flat_expr(fb, &slice[c_pos + 1..], lang, span, depth + 1);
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
        return res_var;
    }

    // Ruby stabby lambda / proc / lambda `.call(args)`:
    // `->(v) { ... }.call(x)`, `proc { |v| ... }.call(x)`, `lambda { |v| ... }.call(x)`
    if lang == FlatLang::Ruby
        && slice.len() >= 4
        && slice.last().is_some_and(|n| n.kind() == "parenthesized")
        && let Some(call_pos) = slice.iter().rposition(|n| node_text(*n).trim() == "call")
        && call_pos >= 2
        && node_text(slice[call_pos - 1]).trim() == "."
        && slice[call_pos - 2].kind() == "block"
    {
        let blk = slice[call_pos - 2];
        let head = &slice[..call_pos - 2];
        let head_first = head.first().map(|n| node_text(*n).trim()).unwrap_or("");
        if matches!(head_first, "->" | "proc" | "lambda") {
            let arg_inner = flat_block_inner(*slice.last().unwrap(), lang);
            let arg_slices = split_flat_args(&arg_inner);
            let mut arg_vars = Vec::with_capacity(arg_slices.len());
            for asl in arg_slices {
                arg_vars.push(lower_flat_expr(fb, asl, lang, span, depth + 1));
            }
            // Bind block parameter(s) to call args and lower block body inline!
            let mut blk_inner = flat_block_inner(blk, lang);
            let mut params: Vec<String> = Vec::new();
            // Stabby lambda params `->(v) { ... }`
            if head_first == "->"
                && let Some(pnode) = head.iter().find(|n| n.kind() == "parenthesized")
            {
                for pn in flat_block_inner(*pnode, lang) {
                    if is_ident_node(pn) {
                        params.push(node_text(pn).trim().to_string());
                    }
                }
            }
            // Block params `{ |v| ... }`
            if blk_inner
                .first()
                .is_some_and(|n| node_text(*n).trim() == "|")
                && let Some(close_bar) = blk_inner
                    .iter()
                    .skip(1)
                    .take(8)
                    .position(|n| node_text(*n).trim() == "|")
            {
                for &p in &blk_inner[1..=close_bar] {
                    if is_ident_node(p) {
                        params.push(node_text(p).trim().to_string());
                    }
                }
                blk_inner = blk_inner[close_bar + 2..].to_vec();
            }
            for (pidx, pname) in params.iter().enumerate() {
                if let Some(&av) = arg_vars.get(pidx) {
                    let pv = fb.get_or_alloc_var(pname);
                    fb.emit(
                        MapleInst {
                            op: OP_COPY,
                            aux: 0,
                            dst: pv,
                            src1: av,
                            src2: 0,
                            imm: 0,
                        },
                        span,
                    );
                    fb.emit_copy_metadata(pv, av);
                }
            }
            let body_val = lower_flat_expr(fb, &blk_inner, lang, span, depth + 1);
            return body_val;
        }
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
                // Timing-unsafe `==` / `!=` on secret/token/hmac/signature values in Kotlin/Swift (`rule_id = 16`)
                if matches!(lang, FlatLang::Kotlin | FlatLang::Swift) && matches!(t, "==" | "!=") {
                    let lhs_txt: String = slice[..idx].iter().map(|n| node_text(*n)).collect();
                    let rhs_txt: String = slice[idx + 1..].iter().map(|n| node_text(*n)).collect();
                    let lt = lhs_txt.trim();
                    let rt = rhs_txt.trim();
                    let is_trivial_null_empty = |s: &str| {
                        matches!(s, "null" | "nil" | "\"\"" | "''" | "true" | "false" | "0")
                    };
                    let has_secret_token = |s: &str| {
                        let sl = s.to_ascii_lowercase();
                        sl.contains("secret")
                            || sl.contains("token")
                            || sl.contains("hmac")
                            || sl.contains("signature")
                            || sl.contains("digest")
                            || sl.contains("apikey")
                            || sl.contains("api_key")
                    };
                    if !is_trivial_null_empty(lt)
                        && !is_trivial_null_empty(rt)
                        && (has_secret_token(lt) || has_secret_token(rt))
                    {
                        fb.push_direct(
                            16,
                            span,
                            "Timing-unsafe `==` comparison on secret/HMAC/signature value; use constant-time equality".to_string(),
                            t,
                        );
                    }
                }
                let lhs = lower_flat_expr(fb, &slice[..idx], lang, span, depth + 1);
                let rhs = lower_flat_expr(fb, &slice[idx + 1..], lang, span, depth + 1);
                let dst = fb.alloc_tmp();
                let is_str_plus = t == "+"
                    && (fb.var_const_str.contains_key(&lhs)
                        || fb.var_const_str.contains_key(&rhs)
                        || fb.var_template_str.contains_key(&lhs)
                        || fb.var_template_str.contains_key(&rhs));
                let is_merge_op = matches!(t, "?:" | "??") || is_str_plus;
                if is_merge_op {
                    fb.emit(
                        MapleInst {
                            op: OP_MERGE,
                            aux: if is_str_plus { MERGE_STR_CONCAT } else { 0 },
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

    // Check joined text for source expressions (e.g. `params["id"]`, `call.parameters["q"]`,
    // `call.request.headers["X-User"]`, `call.receive<ByteArray>()`, `req.query["q"]`)
    let joined: String = slice.iter().map(|n| node_text(*n)).collect();
    let joined_compact_lower = joined.replace([' ', '\t'], "").to_ascii_lowercase();
    if lang == FlatLang::Kotlin {
        let ktor_mask = if joined_compact_lower.starts_with("call.request.headers[")
            || joined_compact_lower.starts_with("call.request.header(")
        {
            Some(maple_abi::BIT_HTTP_HEADER | ALL_INJECTION_HAZ)
        } else if joined_compact_lower.starts_with("call.parameters[")
            || joined_compact_lower.starts_with("call.request.queryparameters[")
        {
            Some(maple_abi::BIT_HTTP_PARAM | ALL_INJECTION_HAZ)
        } else if joined_compact_lower.starts_with("call.request.cookies[") {
            Some(maple_abi::BIT_HTTP_COOKIE | ALL_INJECTION_HAZ)
        } else if joined_compact_lower.starts_with("call.receive<")
            || joined_compact_lower == "call.receive()"
            || joined_compact_lower == "call.receivetext()"
            || joined_compact_lower == "call.receivechannel()"
        {
            Some(maple_abi::BIT_HTTP_BODY | ALL_INJECTION_HAZ)
        } else {
            None
        };
        if let Some(mask) = ktor_mask {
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
    }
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
        fb.var_source_mask.insert(dst, mask);
        return dst;
    }

    // Call expression: `[recv, ".", ] method, parenthesized` (supports chained calls like `sql.raw(q).all()`!)
    if slice.len() >= 2 && slice.last().is_some_and(|n| n.kind() == "parenthesized") {
        let arg_node = *slice.last().unwrap();
        let callee_slice = &slice[..slice.len() - 1];
        let callee_raw: String = callee_slice.iter().map(|n| node_text(*n).trim()).collect();

        // Check for compound chained receiver before the last `.` / `?.` / `::` (e.g. `sql.raw(q)` in `sql.raw(q).all()`)
        let outer_method_lower = callee_raw
            .rsplit(['.', ':', '?'])
            .next()
            .unwrap_or("")
            .to_ascii_lowercase();
        let is_path_canon_call = matches!(
            outer_method_lower.as_str(),
            "canonicalfile"
                | "canonicalpath"
                | "getcanonicalfile"
                | "getcanonicalpath"
                | "normalize"
                | "torealpath"
                | "toabsolutepath"
                | "standardizedfileurl"
                | "standardized"
        );
        let recv_expr_var = callee_slice
            .iter()
            .rposition(|n| matches!(node_text(*n).trim(), "." | "?." | "::"))
            .and_then(|dot_idx| {
                let recv_sl = &callee_slice[..dot_idx];
                let has_compound = recv_sl
                    .iter()
                    .any(|n| matches!(n.kind(), "parenthesized" | "bracketed" | "block"));
                if has_compound {
                    let prev_sup = fb.suppress_eager_path_ctor_sink;
                    if is_path_canon_call {
                        fb.suppress_eager_path_ctor_sink = true;
                    }
                    let rv = lower_flat_expr(fb, recv_sl, lang, span, depth + 1);
                    fb.suppress_eager_path_ctor_sink = prev_sup;
                    Some(rv)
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

    // Dotted field access: `obj.field` (or chained `File(base, user).canonicalFile`, `url.host`)
    if let Some(dot_idx) = slice
        .iter()
        .rposition(|n| matches!(node_text(*n).trim(), "." | "?."))
        && dot_idx > 0
        && dot_idx + 1 < slice.len()
    {
        let field_name = node_text(slice[dot_idx + 1]).trim();
        let fl = field_name.to_ascii_lowercase();
        let is_path_canon_prop = matches!(
            fl.as_str(),
            "canonicalfile"
                | "canonicalpath"
                | "absolutefile"
                | "absolutepath"
                | "standardizedfileurl"
                | "standardized"
                | "resolvingsymlinksinpath"
        );
        let prev_sup = fb.suppress_eager_path_ctor_sink;
        if is_path_canon_prop {
            fb.suppress_eager_path_ctor_sink = true;
        }
        let obj_var = lower_flat_expr(fb, &slice[..dot_idx], lang, span, depth + 1);
        fb.suppress_eager_path_ctor_sink = prev_sup;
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
        let is_url_comp = matches!(
            fl.as_str(),
            "host" | "hostname" | "scheme" | "port" | "authority" | "absolutestring"
        );
        let is_path_comp = is_path_canon_prop
            || matches!(
                fl.as_str(),
                "path" | "lastpathcomponent" | "name" | "parent"
            );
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
    let mut parts: Vec<StrPart> = Vec::new();
    let mut has_interp = false;
    collect_flat_string_parts(fb, atom, lang, &mut parts, &mut has_interp, depth);
    if has_interp {
        if !parts.iter().any(|p| matches!(p, StrPart::Var(_))) {
            // All interpolations were safe parameterized binds (e.g. Swift SQLKit `\(bind: x)`).
            let mut tpl = String::new();
            for p in &parts {
                if let StrPart::Const(s) = p {
                    tpl.push_str(s);
                }
            }
            return fb.emit_const_str(&tpl, span);
        }
        let (acc, tpl) = emit_interleaved_str_parts(fb, &parts, span);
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
        let raw_parts = extract_braced_interpolations_parts(&unq, open, close);
        if raw_parts
            .iter()
            .any(|p| matches!(p, RawInterpPart::Expr(_)))
        {
            let lowered_parts: Vec<StrPart> = raw_parts
                .into_iter()
                .map(|p| match p {
                    RawInterpPart::Const(s) => StrPart::Const(s),
                    RawInterpPart::Expr(vn) => StrPart::Var(fb.get_or_alloc_var(&vn)),
                })
                .collect();
            let (acc, tpl_s) = emit_interleaved_str_parts(fb, &lowered_parts, span);
            fb.var_const_str.remove(&acc);
            fb.var_template_str.insert(acc, tpl_s);
            return acc;
        }
    }
    if lang == FlatLang::Kotlin && unq.contains('$') {
        let raw_parts = extract_php_interpolations_parts(&unq);
        if raw_parts
            .iter()
            .any(|p| matches!(p, RawInterpPart::Expr(_)))
        {
            let lowered_parts: Vec<StrPart> = raw_parts
                .into_iter()
                .map(|p| match p {
                    RawInterpPart::Const(s) => StrPart::Const(s),
                    RawInterpPart::Expr(vn) => StrPart::Var(fb.get_or_alloc_var(&vn)),
                })
                .collect();
            let (acc, tpl_s) = emit_interleaved_str_parts(fb, &lowered_parts, span);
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
    parts: &mut Vec<StrPart>,
    has_interp: &mut bool,
    depth: u32,
) {
    if depth > 64 {
        return;
    }
    match node.kind() {
        "str_text" => {
            parts.push(StrPart::Const(node_text(node).to_string()));
            return;
        }
        "template_identifier" => {
            *has_interp = true;
            let raw = node_text(node).trim();
            let ident = raw.trim_start_matches('$');
            if !ident.is_empty() {
                parts.push(StrPart::Var(fb.get_or_alloc_var(ident)));
            }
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
            // Swift SQLKit safe parameterized bind `\(bind: email)`: emit `?`, do NOT merge taint!
            if lang == FlatLang::Swift
                && expr_slice.len() >= 2
                && node_text(expr_slice[0]).trim() == "bind"
                && node_text(expr_slice[1]).trim() == ":"
            {
                parts.push(StrPart::Const("?".to_string()));
                return;
            }
            // Strip Swift SQLKit unsafe labels (`\(unsafeRaw: x)`, `\(raw: x)`, `\(ident: x)`)
            let lowered_slice = if lang == FlatLang::Swift
                && expr_slice.len() >= 3
                && node_text(expr_slice[1]).trim() == ":"
            {
                &expr_slice[2..]
            } else {
                &expr_slice[..]
            };
            let v = if !lowered_slice.is_empty() {
                lower_flat_expr(fb, lowered_slice, lang, node_span(node), depth + 1)
            } else {
                fb.emit_unknown_clean(node_span(node))
            };
            parts.push(StrPart::Var(v));
            return;
        }
        "str_open" | "str_close" => return,
        _ => {}
    }
    for ch in node.children() {
        collect_flat_string_parts(fb, ch, lang, parts, has_interp, depth + 1);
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
            fb.file_ctx,
        );
        child_fb.var_types = fb.var_types.clone();
        child_fb.module_allowlists = fb.collect_named_allowlists();
        child_fb.module_regexes = fb.collect_named_regexes();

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

    // Kotlin `HostnameVerifier { _, _ -> true }` TLS bypass (`rule_id = 19`, CWE-295)
    if lang == FlatLang::Kotlin
        && head_text.to_ascii_lowercase().contains("hostnameverifier")
        && (blk_text.contains("-> true")
            || blk_text.contains("->true")
            || blk_text.trim() == "{ true }")
    {
        fb.push_direct(
            19,
            span,
            "`HostnameVerifier` lambda unconditionally returns `true`, disabling TLS hostname verification".to_string(),
            "HostnameVerifier",
        );
        return fb.emit_unknown_clean(span);
    }

    // Ruby `proc { ... }` / `lambda { ... }` / `->(v) { ... }` assigned to a local variable:
    // propagate any captured tainted variables so `f.call(x)` carries captured + argument taint!
    if lang == FlatLang::Ruby
        && head
            .first()
            .is_some_and(|n| matches!(node_text(*n).trim(), "->" | "proc" | "lambda"))
    {
        let mut acc: Option<u16> = None;
        for id in collect_identifiers_vec(blk) {
            let norm = normalize_var_name(fb.language, &id);
            if let Some(&cv) = fb.var_ids.get(&norm) {
                acc = Some(match acc {
                    None => {
                        let d = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_COPY,
                                aux: 0,
                                dst: d,
                                src1: cv,
                                src2: 0,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_copy_metadata(d, cv);
                        d
                    }
                    Some(prev) => {
                        let d = fb.alloc_tmp();
                        fb.emit(
                            MapleInst {
                                op: OP_MERGE,
                                aux: 0,
                                dst: d,
                                src1: prev,
                                src2: cv,
                                imm: 0,
                            },
                            span,
                        );
                        fb.emit_merge_metadata(d, prev, cv);
                        d
                    }
                });
            }
        }
        return acc.unwrap_or_else(|| fb.emit_unknown_clean(span));
    }

    // Ruby `|tok|`, Kotlin `st -> ...`, and Swift `x in ...` lambda parameter headers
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
    } else if lang == FlatLang::Kotlin
        && let Some(arrow_pos) = inner
            .iter()
            .take(8)
            .position(|n| node_text(*n).trim() == "->")
    {
        for &p in &inner[..arrow_pos] {
            if is_ident_node(p) {
                let pn = node_text(p).trim();
                if pn != "_" {
                    block_params.push(pn.to_string());
                }
            }
        }
        body_start = arrow_pos + 1;
    } else if lang == FlatLang::Swift
        && let Some(in_pos) = inner
            .iter()
            .take(8)
            .position(|n| node_text(*n).trim() == "in")
    {
        for &p in &inner[..in_pos] {
            if is_ident_node(p) {
                let pn = node_text(p).trim();
                if pn != "_" {
                    block_params.push(pn.to_string());
                }
            }
        }
        body_start = in_pos + 1;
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
    let is_kotlin_scope = lang == FlatLang::Kotlin
        && matches!(
            verb_leaf.as_str(),
            "use" | "apply" | "also" | "let" | "run" | "with"
        );
    let mut recv_var_opt: Option<u16> = None;
    let mut is_apply_like = false;

    if (is_iter_block || is_kotlin_scope)
        && let Some(dot_idx) = head
            .iter()
            .rposition(|n| matches!(node_text(*n).trim(), "." | "?."))
        && dot_idx > 0
        && head.last().is_some_and(|n| is_ident_node(*n))
    {
        let recv_sl = &head[..dot_idx];
        let recv_raw: String = recv_sl.iter().map(|n| node_text(*n).trim()).collect();
        let recv_var = lower_flat_expr(fb, recv_sl, lang, span, depth + 1);
        recv_var_opt = Some(recv_var);

        // Infer common receiver types (e.g. `conn.createStatement().use { st -> ... }`)
        let recv_lower = recv_raw.to_ascii_lowercase();
        let inferred_param_type: Option<&str> = if recv_lower.contains("preparestatement") {
            Some("PreparedStatement")
        } else if recv_lower.contains("createstatement") {
            Some("Statement")
        } else if recv_lower.contains("documentbuilderfactory") {
            Some("DocumentBuilderFactory")
        } else if recv_lower.contains("newdocumentbuilder") {
            Some("DocumentBuilder")
        } else {
            None
        };

        if lang == FlatLang::Kotlin && matches!(verb_leaf.as_str(), "apply" | "run") {
            is_apply_like = true;
        } else if !block_params.is_empty() {
            for bp in &block_params {
                if let Some(ty) = inferred_param_type {
                    fb.record_var_type(bp, ty);
                }
                let dst = fb.get_or_alloc_var(bp);
                fb.emit(
                    MapleInst {
                        op: OP_COPY,
                        aux: 0,
                        dst,
                        src1: recv_var,
                        src2: 0,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_copy_metadata(dst, recv_var);
            }
        } else if is_kotlin_scope {
            // Implicit Kotlin `it` parameter when no explicit `x ->` header is given
            if let Some(ty) = inferred_param_type {
                fb.record_var_type("it", ty);
            }
            let it_var = fb.get_or_alloc_var("it");
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst: it_var,
                    src1: recv_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(it_var, recv_var);
        }
    } else if lang == FlatLang::Kotlin
        && verb_leaf == "with"
        && head.len() >= 2
        && head.last().is_some_and(|n| n.kind() == "parenthesized")
    {
        let arg_inner = flat_block_inner(*head.last().unwrap(), lang);
        let recv_var = lower_flat_expr(fb, &arg_inner, lang, span, depth + 1);
        recv_var_opt = Some(recv_var);
        is_apply_like = true;
    } else if !head.is_empty() {
        // ALWAYS lower `head` even when `head.last().kind() != "parenthesized"` so receiver call
        // chains and side effects are never dropped!
        let head_var = lower_flat_expr(fb, head, lang, span, depth + 1);
        recv_var_opt = Some(head_var);
        for bp in &block_params {
            let dst = fb.get_or_alloc_var(bp);
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: head_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, head_var);
        }
    }

    let prev_apply = if is_apply_like {
        recv_var_opt.and_then(|rv| fb.apply_recv_var.replace(rv))
    } else {
        None
    };
    let saved_term = fb.is_cur_terminated();
    let mut last_body_val: Option<u16> = None;
    let body_slice = &inner[body_start..];
    let mut bi = 0;
    while bi < body_slice.len() && !fb.is_cur_terminated() {
        let (consumed, ev) = lower_flat_one_stmt(fb, body_slice, bi, lang, depth + 1);
        if ev.is_some() {
            last_body_val = ev;
        }
        bi += consumed.max(1);
    }
    if is_apply_like {
        fb.apply_recv_var = prev_apply;
    }
    if !saved_term && let Some(t) = fb.terminated.get_mut(fb.cur_block as usize) {
        *t = false;
    }
    if lang == FlatLang::Kotlin
        && matches!(verb_leaf.as_str(), "apply" | "also")
        && let Some(rv) = recv_var_opt
    {
        return rv;
    }
    if lang == FlatLang::Kotlin
        && matches!(verb_leaf.as_str(), "let" | "run" | "use" | "with")
        && let Some(lv) = last_body_val
    {
        return lv;
    }
    fb.emit_unknown_clean(span)
}

/// Resolves a flat-grammar guarded target (`x`, `url.host`, `candidate.path`, `candidate.canonicalPath`)
/// into `(var_id, root_parent_var, is_url_derived, is_path_derived)`.
fn resolve_flat_guarded_target(
    fb: &mut FnBuilder<'_>,
    slice: &[NodeRef<'_, '_>],
    lang: FlatLang,
) -> Option<(u16, Option<u16>, bool, bool)> {
    let mut s = strip_flat_prefix_keywords(slice);
    if s.len() == 1 && s[0].kind() == "parenthesized" {
        let inner = flat_block_inner(s[0], lang);
        if inner.is_empty() {
            return None;
        }
        return resolve_flat_guarded_target(fb, &inner, lang);
    }
    // Strip trailing `()` if this is a 0-arg accessor like `candidate.getCanonicalPath()`
    if s.len() >= 2
        && s.last().is_some_and(|n| n.kind() == "parenthesized")
        && flat_block_inner(*s.last().unwrap(), lang).is_empty()
    {
        s = &s[..s.len() - 1];
    }
    if s.is_empty() {
        return None;
    }
    if s.len() == 1 && is_ident_node(s[0]) {
        let name = node_text(s[0]).trim();
        let v = fb.get_or_alloc_var(name);
        return Some((
            v,
            fb.root_parent_var(v),
            fb.url_derived_vars.contains(&v),
            fb.path_vars.contains(&v),
        ));
    }
    // Dotted projection (`url.host`, `candidate.path`, `candidate.canonicalFile.path`)
    if let Some(dot_idx) = s
        .iter()
        .rposition(|n| matches!(node_text(*n).trim(), "." | "?."))
        && dot_idx > 0
        && dot_idx + 1 < s.len()
    {
        let field = node_text(s[dot_idx + 1]).trim().to_ascii_lowercase();
        let (base_v, base_p, base_url, base_path) =
            resolve_flat_guarded_target(fb, &s[..dot_idx], lang)?;
        let is_url = base_url
            || matches!(
                field.as_str(),
                "host" | "hostname" | "scheme" | "port" | "authority" | "absolutestring"
            );
        let is_path = base_path
            || matches!(
                field.as_str(),
                "path"
                    | "canonicalpath"
                    | "canonicalfile"
                    | "absolutepath"
                    | "absolutefile"
                    | "standardizedfileurl"
                    | "lastpathcomponent"
            );
        return Some((base_v, base_p, is_url, is_path));
    }
    None
}

/// Extracts literal allowlist charset from a flat-grammar expression (`ALLOWED`, `%w[a b]`,
/// `setOf("a", "b")`, `listOf("a", "b")`, `["a", "b"]`).
fn resolve_flat_allowlist_charset(
    fb: &FnBuilder<'_>,
    slice: &[NodeRef<'_, '_>],
    lang: FlatLang,
) -> Option<MapleCharSet128> {
    if slice.is_empty() {
        return None;
    }
    let raw: String = slice.iter().map(|n| node_text(*n)).collect();
    let trimmed = raw.trim().trim_end_matches('.');
    if let Some(lits) = parse_ruby_percent_words(trimmed) {
        return charset::charset_for_literal_allowlist(&lits);
    }
    if is_simple_ident(trimmed) {
        return fb.lookup_allowlist_charset(trimmed);
    }
    // Inline `["a", "b"]`
    if slice.len() == 1 && slice[0].kind() == "bracketed" {
        let inner = flat_block_inner(slice[0], lang);
        let mut lits = Vec::new();
        for seg in split_flat_args(&inner) {
            if seg.len() == 1 {
                let t = node_text(seg[0]).trim();
                if is_quoted_string_literal_text(t) {
                    lits.push(unquote_string(t));
                    continue;
                }
            }
            return None;
        }
        return charset::charset_for_literal_allowlist(&lits);
    }
    // Inline Kotlin `setOf("a", "b")` / `listOf("a", "b")` / `arrayOf("a", "b")`
    if slice.len() >= 2
        && slice.last().is_some_and(|n| n.kind() == "parenthesized")
        && let Some(first_name) = slice
            .iter()
            .take(slice.len() - 1)
            .rfind(|n| is_ident_node(**n))
            .map(|n| node_text(*n).trim().to_ascii_lowercase())
        && matches!(
            first_name.as_str(),
            "setof" | "listof" | "arrayof" | "mutablesetof" | "hashsetof" | "of"
        )
    {
        let inner = flat_block_inner(*slice.last().unwrap(), lang);
        let mut lits = Vec::new();
        for seg in split_flat_args(&inner) {
            if seg.len() == 1 {
                let t = node_text(seg[0]).trim();
                if is_quoted_string_literal_text(t) {
                    lits.push(unquote_string(t));
                    continue;
                }
            }
            return None;
        }
        return charset::charset_for_literal_allowlist(&lits);
    }
    None
}

/// Extracts a regex charset from a flat-grammar expression (`re_var`, `Regex("...")`, `"..."`).
fn resolve_flat_regex_charset(
    fb: &FnBuilder<'_>,
    slice: &[NodeRef<'_, '_>],
    lang: FlatLang,
    require_start: bool,
    require_end: bool,
) -> Option<MapleCharSet128> {
    if slice.is_empty() {
        return None;
    }
    if slice.len() == 1 {
        let t = node_text(slice[0]).trim();
        if is_quoted_string_literal_text(t) {
            let pat = unquote_regex_literal(t);
            return charset::compile_anchored_regex_charset(&pat, require_start, require_end);
        }
        if is_simple_ident(t) {
            return fb.lookup_regex_charset(t).or_else(|| {
                let norm = normalize_var_name(fb.language, t);
                fb.var_ids
                    .get(&norm)
                    .and_then(|v| fb.var_const_str.get(v))
                    .and_then(|pat| {
                        charset::compile_anchored_regex_charset(pat, require_start, require_end)
                    })
            });
        }
    }
    // Inline `Regex("...")` / `Pattern.compile("...")`
    if slice.len() >= 2 && slice.last().is_some_and(|n| n.kind() == "parenthesized") {
        let head_t: String = slice[..slice.len() - 1]
            .iter()
            .map(|n| node_text(*n).trim())
            .collect();
        let hl = head_t.to_ascii_lowercase();
        if matches!(
            hl.as_str(),
            "regex" | "regexp" | "pattern.compile" | "regexp.new"
        ) {
            let inner = flat_block_inner(*slice.last().unwrap(), lang);
            if let Some(first_seg) = split_flat_args(&inner).first()
                && first_seg.len() == 1
            {
                let t = node_text(first_seg[0]).trim();
                if is_quoted_string_literal_text(t) {
                    let pat = unquote_regex_literal(t);
                    return charset::compile_anchored_regex_charset(
                        &pat,
                        require_start,
                        require_end,
                    );
                }
            }
        }
    }
    None
}

/// Extracts guard sanitizers / charset allowlists from flat-grammar conditions (Kotlin `if`/`require`/`check`,
/// Swift `if`/`guard`, Ruby `unless`/`if`), supporting De Morgan `&&`/`||`, regexes, allowlists,
/// path prefix checks, Swift `range(of:options:.regularExpression)`, and Ruby `validator.valid?`.
fn extract_flat_guard_sanitizers(
    fb: &mut FnBuilder<'_>,
    cond: &[NodeRef<'_, '_>],
    lang: FlatLang,
) -> Vec<GuardSpec> {
    let mut guards = Vec::new();
    extract_flat_guard_sanitizers_rec(fb, cond, lang, false, &mut guards, 0);
    guards
}

fn extract_flat_guard_sanitizers_rec(
    fb: &mut FnBuilder<'_>,
    cond: &[NodeRef<'_, '_>],
    lang: FlatLang,
    mut negated: bool,
    guards: &mut Vec<GuardSpec>,
    depth: u32,
) {
    if depth > 24 {
        return;
    }
    let mut slice = cond;
    while !slice.is_empty() && matches!(node_text(slice[0]).trim(), "!" | "not") {
        negated = !negated;
        slice = &slice[1..];
    }
    if slice.len() == 1 && slice[0].kind() == "parenthesized" {
        let inner = flat_block_inner(slice[0], lang);
        extract_flat_guard_sanitizers_rec(fb, &inner, lang, negated, guards, depth + 1);
        return;
    }
    if slice.is_empty() {
        return;
    }

    // 0. Compound boolean clauses via De Morgan's Law (`&&`/`and`, `||`/`or`)
    for (op_set, is_and) in [(&["||", "or"][..], false), (&["&&", "and"][..], true)] {
        if let Some(op_idx) = slice
            .iter()
            .position(|n| op_set.contains(&node_text(*n).trim()))
            && op_idx > 0
            && op_idx + 1 < slice.len()
        {
            let keep_on_true = is_and != negated;
            let mut lhs_g = Vec::new();
            let mut rhs_g = Vec::new();
            extract_flat_guard_sanitizers_rec(
                fb,
                &slice[..op_idx],
                lang,
                negated,
                &mut lhs_g,
                depth + 1,
            );
            extract_flat_guard_sanitizers_rec(
                fb,
                &slice[op_idx + 1..],
                lang,
                negated,
                &mut rhs_g,
                depth + 1,
            );
            for g in lhs_g.iter().chain(rhs_g.iter()) {
                if g.on_true == keep_on_true {
                    guards.push(g.clone());
                }
            }
            return;
        }
    }

    // 1. Swift `x.range(of: pattern, options: .regularExpression) != nil` (or `== nil`)
    if lang == FlatLang::Swift
        && slice.len() >= 4
        && node_text(*slice.last().unwrap()).trim() == "nil"
        && matches!(node_text(slice[slice.len() - 2]).trim(), "!=" | "==")
    {
        let is_not_nil = node_text(slice[slice.len() - 2]).trim() == "!=";
        let lhs_sl = &slice[..slice.len() - 2];
        // Swift `regex.firstMatch(in: x, ...) != nil` / `regex.firstMatch(of: x) != nil`
        if let Some(fm_pos) = lhs_sl
            .iter()
            .rposition(|n| node_text(*n).trim() == "firstMatch")
            && fm_pos >= 2
            && let Some(arg_paren) = lhs_sl.get(fm_pos + 1)
            && arg_paren.kind() == "parenthesized"
        {
            let arg_inner = flat_block_inner(*arg_paren, lang);
            let args = split_flat_args(&arg_inner);
            let target_arg = args.first().map(|a| {
                if a.len() >= 3 && node_text(a[1]).trim() == ":" {
                    &a[2..]
                } else {
                    *a
                }
            });
            if let Some(tsl) = target_arg
                && let Some((v, pvar, is_url, _)) = resolve_flat_guarded_target(fb, tsl, lang)
                && let Some(cs) =
                    resolve_flat_regex_charset(fb, &lhs_sl[..fm_pos - 1], lang, true, true)
            {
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
                    on_true: if is_not_nil { !negated } else { negated },
                });
                return;
            }
        }
        if let Some(range_pos) = lhs_sl.iter().rposition(|n| node_text(*n).trim() == "range")
            && range_pos >= 2
            && let Some(arg_paren) = lhs_sl.get(range_pos + 1)
            && arg_paren.kind() == "parenthesized"
        {
            let arg_inner = flat_block_inner(*arg_paren, lang);
            let args = split_flat_args(&arg_inner);
            let has_regex_opt = args.iter().any(|seg| {
                let s: String = seg.iter().map(|n| node_text(*n)).collect();
                s.to_ascii_lowercase().contains("regularexpression")
            });
            if has_regex_opt
                && let Some(first_arg) = args.first()
                && let Some((v, pvar, is_url, _)) =
                    resolve_flat_guarded_target(fb, &lhs_sl[..range_pos - 1], lang)
            {
                let pat_sl = if first_arg.len() >= 3 && node_text(first_arg[1]).trim() == ":" {
                    &first_arg[2..]
                } else {
                    *first_arg
                };
                if let Some(cs) = resolve_flat_regex_charset(fb, pat_sl, lang, true, true) {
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
                        on_true: if is_not_nil { !negated } else { negated },
                    });
                    return;
                }
            }
        }
    }

    // 2. Kotlin `regex.matches(x)` / `x.matches(regex)` / `Regex("...").matches(x)`
    if let Some(m_pos) = slice
        .iter()
        .rposition(|n| matches!(node_text(*n).trim(), "matches" | "fullMatch"))
        && m_pos >= 2
        && let Some(arg_paren) = slice.get(m_pos + 1)
        && arg_paren.kind() == "parenthesized"
    {
        let recv_sl = &slice[..m_pos - 1];
        let arg_inner = flat_block_inner(*arg_paren, lang);
        let args = split_flat_args(&arg_inner);
        if let Some(arg0) = args.first() {
            // Case A: `regex.matches(x)` (pattern on receiver, target in arg0)
            if let Some(cs) = resolve_flat_regex_charset(fb, recv_sl, lang, false, false)
                && let Some((v, pvar, is_url, _)) = resolve_flat_guarded_target(fb, arg0, lang)
            {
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
            // Case B: `x.matches(regex)` (target on receiver, pattern in arg0)
            if let Some(cs) = resolve_flat_regex_charset(fb, arg0, lang, false, false)
                && let Some((v, pvar, is_url, _)) = resolve_flat_guarded_target(fb, recv_sl, lang)
            {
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
        }
    }

    // 3. Kotlin `path.startsWith(base)` and Swift `path.hasPrefix(base)` -> clears `HAZ_PATH`
    if let Some(p_pos) = slice
        .iter()
        .rposition(|n| matches!(node_text(*n).trim(), "startsWith" | "hasPrefix"))
        && p_pos >= 2
        && let Some(arg_paren) = slice.get(p_pos + 1)
        && arg_paren.kind() == "parenthesized"
        && let Some((v, pvar, _, _)) = resolve_flat_guarded_target(fb, &slice[..p_pos - 1], lang)
    {
        guards.push(GuardSpec {
            var_id: v,
            parent_var: pvar,
            clear_mask: HAZ_PATH,
            charset_mask: None,
            clear_typestate: 0,
            on_true: !negated,
        });
        return;
    }

    // 4. Ruby `%w[ls cat].include?(x)` / Kotlin `set.contains(x)` / Swift `allowed.contains(x)`
    if let Some(inc_pos) = slice
        .iter()
        .rposition(|n| matches!(node_text(*n).trim(), "include?" | "contains"))
        && inc_pos >= 1
        && let Some(arg_paren) = slice.get(inc_pos + 1)
        && arg_paren.kind() == "parenthesized"
    {
        let arg_inner = flat_block_inner(*arg_paren, lang);
        if let Some((v, pvar, is_url, _)) = resolve_flat_guarded_target(fb, &arg_inner, lang) {
            let recv_end =
                if inc_pos >= 1 && matches!(node_text(slice[inc_pos - 1]).trim(), "." | "?.") {
                    inc_pos - 1
                } else {
                    inc_pos
                };
            let cs = resolve_flat_allowlist_charset(fb, &slice[..recv_end], lang);
            let mut clear_mask = if cs.is_some() {
                ALL_INJECTION_HAZ
            } else {
                HAZ_SSRF | HAZ_PATH | HAZ_REDIRECT | HAZ_CMDI | HAZ_SQLI | HAZ_XSS
            };
            if is_url {
                clear_mask |= HAZ_SSRF | HAZ_REDIRECT;
            }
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

    // 5. Kotlin `x in set` / `x !in set`
    if lang == FlatLang::Kotlin
        && let Some(in_pos) = slice
            .iter()
            .position(|n| matches!(node_text(*n).trim(), "in" | "!in"))
        && in_pos > 0
        && in_pos + 1 < slice.len()
    {
        let mut is_not_in = node_text(slice[in_pos]).trim() == "!in";
        let lhs_end = if !is_not_in && in_pos >= 2 && node_text(slice[in_pos - 1]).trim() == "!" {
            is_not_in = true;
            in_pos - 1
        } else {
            in_pos
        };
        if let Some((v, pvar, is_url, _)) = resolve_flat_guarded_target(fb, &slice[..lhs_end], lang)
        {
            let cs = resolve_flat_allowlist_charset(fb, &slice[in_pos + 1..], lang);
            let mut clear_mask = if cs.is_some() {
                ALL_INJECTION_HAZ
            } else {
                HAZ_SSRF | HAZ_PATH | HAZ_REDIRECT | HAZ_CMDI | HAZ_SQLI | HAZ_XSS
            };
            if is_url {
                clear_mask |= HAZ_SSRF | HAZ_REDIRECT;
            }
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask,
                charset_mask: cs,
                clear_typestate: 0,
                on_true: if is_not_in { negated } else { !negated },
            });
            return;
        }
    }

    // 6. Ruby `validator.valid?` guard
    if lang == FlatLang::Ruby
        && slice.len() >= 3
        && node_text(*slice.last().unwrap()).trim() == "valid?"
        && node_text(slice[slice.len() - 2]).trim() == "."
        && let Some((v, pvar, _, _)) =
            resolve_flat_guarded_target(fb, &slice[..slice.len() - 2], lang)
    {
        guards.push(GuardSpec {
            var_id: v,
            parent_var: pvar,
            clear_mask: ALL_INJECTION_HAZ,
            charset_mask: None,
            clear_typestate: 0,
            on_true: !negated,
        });
        return;
    }

    // 7. Ruby regex guard `x =~ /\A[a-z0-9_-]+\z/` or `x !~ /.../`
    if let Some(op_idx) = slice
        .iter()
        .position(|n| matches!(node_text(*n).trim(), "=~" | "!~"))
        && op_idx > 0
        && op_idx + 1 < slice.len()
    {
        let is_not_match = node_text(slice[op_idx]).trim() == "!~";
        let rhs_t: String = slice[op_idx + 1..].iter().map(|n| node_text(*n)).collect();
        if let Some((v, pvar, is_url, _)) = resolve_flat_guarded_target(fb, &slice[..op_idx], lang)
            && let Some(cs) = charset::compile_anchored_regex_charset(rhs_t.trim(), true, true)
        {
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
                on_true: if is_not_match { negated } else { !negated },
            });
            return;
        }
    }

    // 8. Constant-literal equality guards (`url.scheme == "https"`, `host != "api.example.com"`)
    if let Some(eq_idx) = slice
        .iter()
        .position(|n| matches!(node_text(*n).trim(), "==" | "!="))
        && eq_idx > 0
        && eq_idx + 1 < slice.len()
    {
        let is_eq = node_text(slice[eq_idx]).trim() == "==";
        let lhs_sl = &slice[..eq_idx];
        let rhs_sl = &slice[eq_idx + 1..];
        let lhs_t: String = lhs_sl.iter().map(|n| node_text(*n)).collect();
        let rhs_t: String = rhs_sl.iter().map(|n| node_text(*n)).collect();
        let lhs_trim = lhs_t.trim();
        let rhs_trim = rhs_t.trim();
        if is_quoted_string_literal_text(rhs_trim)
            && let Some((v, pvar, is_url, _)) = resolve_flat_guarded_target(fb, lhs_sl, lang)
        {
            let cs = MapleCharSet128::from_bytes(unquote_string(rhs_trim).as_bytes());
            let clear_mask = if is_url && pvar.is_some() {
                HAZ_SSRF | HAZ_REDIRECT
            } else {
                ALL_INJECTION_HAZ
            };
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask,
                charset_mask: Some(cs),
                clear_typestate: 0,
                on_true: if is_eq { !negated } else { negated },
            });
            return;
        }
        if is_quoted_string_literal_text(lhs_trim)
            && let Some((v, pvar, is_url, _)) = resolve_flat_guarded_target(fb, rhs_sl, lang)
        {
            let cs = MapleCharSet128::from_bytes(unquote_string(lhs_trim).as_bytes());
            let clear_mask = if is_url && pvar.is_some() {
                HAZ_SSRF | HAZ_REDIRECT
            } else {
                ALL_INJECTION_HAZ
            };
            guards.push(GuardSpec {
                var_id: v,
                parent_var: pvar,
                clear_mask,
                charset_mask: Some(cs),
                clear_typestate: 0,
                on_true: if is_eq { !negated } else { negated },
            });
            return;
        }
    }

    // 9. Flat-grammar boolean guard predicate call (`is_safe_redirect_url(target)`,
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
                if let Some((v, pvar, is_url, _)) = resolve_flat_guarded_target(fb, seg, lang) {
                    has_url_arg |= is_url;
                    if !targets.iter().any(|(vid, _, _)| *vid == v) {
                        targets.push((v, pvar, is_url));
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

    // 0. Kotlin inline guards `require(cond)` / `check(cond)`: emit `on_true` guards directly!
    if lang == FlatLang::Kotlin
        && matches!(callee_lower.as_str(), "require" | "check")
        && let Some(&cond_sl) = arg_slices.first()
    {
        let prev_cond = fb.in_condition;
        fb.in_condition = true;
        let _ = lower_flat_expr(fb, cond_sl, lang, span, depth + 1);
        fb.in_condition = prev_cond;
        for g in extract_flat_guard_sanitizers(fb, cond_sl, lang) {
            if g.on_true {
                emit_guard_spec(fb, &g, span);
            }
        }
        return fb.emit_unknown_clean(span);
    }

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

    let resolved_recv_var = recv_expr_var
        .or_else(|| recv_str.and_then(|r| is_simple_ident(r).then(|| fb.get_or_alloc_var(r))));

    if let Some(m) = catalog::check_direct_call(callee_raw, &method, &arg_texts, &arg_const_strs) {
        fb.push_direct(m.rule_id, span, m.message, callee_raw);
    }

    // 1. Unified Typestate Machine (XML parsers & SnakeYAML SafeConstructor)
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
    if lang == FlatLang::Swift && method == "XMLParser" {
        // Swift Foundation `XMLParser` defaults `shouldResolveExternalEntities = false` (safe by default)
        let dst = fb.emit_unknown_clean(span);
        fb.xml_parser_vars.insert(dst);
        return dst;
    }
    if matches!(
        method_lower.as_str(),
        "newdocumentbuilder"
            | "newsaxparser"
            | "newtransformer"
            | "createxmlstreamreader"
            | "createxmleventreader"
    ) && let Some(rv) = resolved_recv_var
    {
        if method_lower == "newtransformer"
            && !arg_vars.is_empty()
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
        }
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
    if method_lower == "transform"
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
    if matches!(
        method_lower.as_str(),
        "setfeature" | "setproperty" | "setattribute"
    ) && let Some(rv) = resolved_recv_var.or(fb.apply_recv_var)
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

    // 1b. Compiled regex tracking (`Regex(pat)`, `NSRegularExpression(pattern: pat)`, `Pattern.compile(pat)`, `Regexp.new(pat)`)
    if matches!(
        callee_lower.as_str(),
        "regex" | "pattern.compile" | "regexp.new" | "regexp" | "nsregularexpression"
    ) {
        let pat_opt = arg_const_strs.first().and_then(|o| o.clone()).or_else(|| {
            arg_texts.first().and_then(|raw| {
                let t = raw
                    .split_once(':')
                    .map_or(raw.as_str(), |(_, rhs)| rhs)
                    .trim();
                is_quoted_string_literal_text(t).then(|| unquote_regex_literal(t))
            })
        });
        if let Some(pat) = pat_opt {
            let dst = fb.emit_unknown_clean(span);
            if let Some(cs) = charset::compile_regex_charset(&pat) {
                fb.var_regex_charset.insert(dst, cs);
            }
            if is_redos_pattern(&pat) {
                fb.redos_regex_vars.insert(dst);
            }
            return dst;
        }
    }

    // 1b-2. Kotlin `Cookie(...)` tracking + `JWT.decode(...)` unverified token check (`rule_id = 19`)
    if lang == FlatLang::Kotlin && method == "Cookie" && arg_vars.len() >= 2 {
        let dst = fb.emit_unknown_clean(span);
        fb.cookie_vars.insert(dst);
        return dst;
    }
    if matches!(lang, FlatLang::Kotlin | FlatLang::Swift)
        && (callee_lower == "jwt.decode" || callee_lower.ends_with(".jwt.decode"))
    {
        fb.push_direct(
            19,
            span,
            format!("`{callee_raw}` decodes JWT payload without verifying cryptographic signature"),
            callee_raw,
        );
    }

    // 1b-3. Swift `URL(string: ...)`, `URLRequest(url: ...)`, `req.setValue(val, forHTTPHeaderField: ...)`
    //       and Kotlin cleartext `http://` + `Authorization` header (`rule_id = 36`, CWE-319)
    if lang == FlatLang::Swift && method == "URL" && !arg_vars.is_empty() {
        let first_lbl = arg_texts.first().map(String::as_str).unwrap_or("");
        let is_file_url = first_lbl.trim_start().starts_with("fileURLWithPath:");
        let a0 = arg_vars[0];
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: a0,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, a0);
        if !is_file_url {
            fb.url_derived_vars.insert(dst);
            if let Some(u) = fb.var_const_str.get(&a0)
                && is_non_local_cleartext_http(u)
            {
                fb.cleartext_http_vars.insert(dst);
            }
        }
        return dst;
    }
    if lang == FlatLang::Swift
        && method == "URLRequest"
        && let Some(&a0) = arg_vars.first()
    {
        let dst = fb.alloc_tmp();
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst,
                src1: a0,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(dst, a0);
        if fb.cleartext_http_vars.contains(&a0) {
            fb.cleartext_http_vars.insert(dst);
        }
        return dst;
    }
    if lang == FlatLang::Swift
        && matches!(method_lower.as_str(), "setvalue" | "addvalue")
        && arg_texts
            .iter()
            .any(|a| a.to_ascii_lowercase().contains("forhttpheaderfield"))
    {
        // Header value MUST NOT pollute `req`'s `HAZ_SSRF` URL taint!
        // Check for cleartext `http://` request paired with `Authorization` header (`rule_id = 36`).
        let is_auth_hdr = arg_const_strs
            .get(1)
            .and_then(|o| o.as_deref())
            .or_else(|| arg_texts.get(1).map(String::as_str))
            .is_some_and(|h| {
                let hl = h.to_ascii_lowercase();
                hl.contains("authorization") || hl.contains("x-api-key") || hl.contains("cookie")
            });
        if is_auth_hdr && resolved_recv_var.is_some_and(|rv| fb.cleartext_http_vars.contains(&rv)) {
            fb.push_direct(
                36,
                span,
                "Sensitive `Authorization` header attached to cleartext `http://` URLRequest"
                    .to_string(),
                callee_raw,
            );
        }
        return fb.emit_unknown_clean(span);
    }
    if lang == FlatLang::Kotlin
        && matches!(method_lower.as_str(), "url")
        && let Some(Some(u)) = arg_const_strs.first()
        && is_non_local_cleartext_http(u)
    {
        let dst = if let Some(rv) = resolved_recv_var {
            fb.cleartext_http_vars.insert(rv);
            rv
        } else {
            fb.emit_unknown_clean(span)
        };
        fb.cleartext_http_vars.insert(dst);
        return dst;
    }
    if lang == FlatLang::Kotlin
        && matches!(method_lower.as_str(), "header" | "addheader")
        && arg_const_strs
            .first()
            .and_then(|o| o.as_deref())
            .is_some_and(|h| {
                let hl = h.to_ascii_lowercase();
                hl.contains("authorization") || hl.contains("x-api-key")
            })
        && resolved_recv_var.is_some_and(|rv| fb.cleartext_http_vars.contains(&rv))
    {
        fb.push_direct(
            36,
            span,
            "Sensitive `Authorization` header sent over cleartext `http://` URL".to_string(),
            callee_raw,
        );
    }

    // 1b-4. Kotlin/Swift ReDoS (`rule_id = 37`, CWE-1333) when matching a nested-quantifier regex against tainted input
    if matches!(
        method_lower.as_str(),
        "matches" | "containsmatchin" | "find" | "matchentire" | "firstmatch" | "numberofmatches"
    ) && let Some(rv) = resolved_recv_var
        && fb.redos_regex_vars.contains(&rv)
        && let Some(&tv) = arg_vars.first()
    {
        emit_sink_inst(fb, 37, ALL_INJECTION_HAZ, None, tv, span);
    }

    // 1b-5. Parameterized bind short-circuit (`stmt.setString`, `stmt.setInt`, `bindParam`, etc.)
    if matches!(
        method_lower.as_str(),
        "setstring"
            | "setint"
            | "setlong"
            | "setdouble"
            | "setfloat"
            | "setboolean"
            | "setbigdecimal"
            | "setobject"
            | "bindparam"
            | "bindvalue"
            | "addwithvalue"
    ) {
        return fb.emit_unknown_clean(span);
    }

    // 1b-6. Ruby queue `.shift` / `.pop` / `.push` / `.unshift` & `.call(args)` on closure vars
    if lang == FlatLang::Ruby
        && let Some(rv) = resolved_recv_var
    {
        if matches!(method.as_str(), "shift" | "pop") && arg_vars.is_empty() {
            let popped = fb.var_list_items.get_mut(&rv).and_then(|items| {
                if items.is_empty() {
                    None
                } else if method == "shift" {
                    Some(items.remove(0))
                } else {
                    items.pop()
                }
            });
            let src_v = popped.unwrap_or(rv);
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
            return dst;
        }
        if matches!(method.as_str(), "push" | "unshift") && !arg_vars.is_empty() {
            for &av in &arg_vars {
                if let Some(items) = fb.var_list_items.get_mut(&rv)
                    && items.len() < MAX_LIST_TRACKED_ITEMS
                {
                    if method == "unshift" {
                        items.insert(0, av);
                    } else {
                        items.push(av);
                    }
                }
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: 0,
                        dst: rv,
                        src1: rv,
                        src2: av,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(rv, rv, av);
            }
            return rv;
        }
        if method == "call" {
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
            for &av in &arg_vars {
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
    }

    // 1c. Kotlin collection constructors `arrayOf(...)`, `listOf(...)`, `mutableListOf(...)`, `setOf(...)`
    if lang == FlatLang::Kotlin
        && matches!(
            method_lower.as_str(),
            "arrayof"
                | "listof"
                | "mutablelistof"
                | "setof"
                | "mutablesetof"
                | "hashsetof"
                | "linkedsetof"
        )
    {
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
        fb.var_list_items.insert(
            dst,
            arg_vars
                .iter()
                .copied()
                .take(MAX_LIST_TRACKED_ITEMS)
                .collect(),
        );
        if let Some(lits) = all_const
            && let Some(cs) = charset::charset_for_literal_allowlist(&lits)
        {
            fb.var_allowlist_charset.insert(dst, cs);
        }
        return dst;
    }

    // 1d. Relational URL / Path parser projections (`URI.parse(data)`, `URL(string: s)`,
    //     `URL(fileURLWithPath: p)`, `url.appendingPathComponent(x)`, `.host`, `.canonicalFile`, etc.)
    if (matches!(callee_lower.as_str(), "uri.parse" | "uri" | "url")
        || matches!(method.as_str(), "URL" | "URI") && recv_str.is_none())
        && let Some(&src_v) = arg_vars.first()
    {
        let is_file_url = arg_texts
            .first()
            .is_some_and(|a| a.to_ascii_lowercase().starts_with("fileurlwithpath"));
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
        if is_file_url {
            fb.path_vars.insert(dst);
        } else {
            fb.url_derived_vars.insert(dst);
        }
        return dst;
    }
    if method_lower == "appendingpathcomponent"
        && let Some(&arg0) = arg_vars.first()
    {
        let dst = fb.alloc_tmp();
        if let Some(rv) = resolved_recv_var {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: 0,
                    dst,
                    src1: rv,
                    src2: arg0,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(dst, rv, arg0);
        } else {
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: arg0,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, arg0);
        }
        fb.path_vars.insert(dst);
        if !fb.var_const_str.contains_key(&arg0) {
            fb.record_derived_from(dst, arg0);
        } else if let Some(rv) = resolved_recv_var {
            fb.record_derived_from(dst, rv);
        }
        return dst;
    }
    if matches!(
        method_lower.as_str(),
        "hostname" | "host" | "scheme" | "gethost" | "getprotocol"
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
    if matches!(
        method_lower.as_str(),
        "canonicalfile"
            | "canonicalpath"
            | "getcanonicalfile"
            | "getcanonicalpath"
            | "absolutefile"
            | "absolutepath"
            | "normalize"
            | "torealpath"
            | "standardizedfileurl"
            | "standardized"
            | "lastpathcomponent"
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
        fb.path_vars.insert(dst);
        return dst;
    }

    // Kotlin `File` receiver I/O sinks (`candidate.readText()`, `candidate.readBytes()`, `candidate.delete()`)
    if lang == FlatLang::Kotlin
        && matches!(
            method.as_str(),
            "readText"
                | "readBytes"
                | "writeText"
                | "writeBytes"
                | "readLines"
                | "forEachLine"
                | "delete"
                | "inputStream"
                | "outputStream"
                | "bufferedReader"
        )
        && let Some(rv) = resolved_recv_var
        && fb.path_vars.contains(&rv)
    {
        emit_sink_inst(fb, 4, HAZ_PATH, None, rv, span);
        return fb.emit_unknown_clean(span);
    }
    let is_safe_sysprop = callee_lower == "system.getproperty"
        && arg_const_strs
            .first()
            .and_then(|o| o.as_deref())
            .is_some_and(catalog::is_safe_system_property);
    let is_safe_env_config = (callee_lower.contains("getenv")
        || callee_lower.contains("envor")
        || callee_lower.contains("lookupenv")
        || matches!(method_lower.as_str(), "getenv" | "envor" | "lookupenv"))
        && arg_const_strs
            .first()
            .and_then(|o| o.as_deref())
            .is_some_and(catalog::is_safe_server_config_env_var);
    if is_safe_sysprop || is_safe_env_config {
        return fb.emit_unknown_clean(span);
    }
    if let Some(mask) = catalog::classify_source_call_with_args(
        fb.language,
        callee_raw,
        recv_str,
        recv_type_opt.as_deref(),
        &method,
        &arg_const_strs,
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
        fb.var_source_mask.insert(dst, mask);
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
        let pre_encode = fb.encoded_vars.get(&inp).copied().unwrap_or(inp);
        if clear != ALL_INJECTION_HAZ {
            fb.encoded_vars.insert(san_var, pre_encode);
        }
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
            if clear != ALL_INJECTION_HAZ {
                fb.encoded_vars.insert(dst, pre_encode);
            }
            return dst;
        }
        return san_var;
    }
    // Substring-removal & chained HTML escape (`s.replace("<", "&lt;")`, `s.gsub(...)`)
    if let Some(cs_var) = try_lower_charset_strip_call(
        fb,
        &callee_lower,
        &method_lower,
        resolved_recv_var,
        &arg_vars,
        &arg_texts,
        &arg_const_strs,
        span,
    ) {
        return cs_var;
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
        // Typestate override 1: XML parser/transformer created in-function (`DocumentBuilderFactory`, `TransformerFactory`, `XMLParser`)
        if spec.rule_id == 7
            && matches!(method_lower.as_str(), "parse" | "transform")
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

        // Precision override 1b: Swift `Data(contentsOf: url)` / `String(contentsOf: url)` where
        // `url` derives from `URL(string: tainted)` (NOT `URL(fileURLWithPath: ...)`) -> SSRF (rule 5)!
        let spec = if lang == FlatLang::Swift
            && spec.rule_id == 4
            && matches!(method.as_str(), "Data" | "String")
            && arg_texts
                .first()
                .is_some_and(|a| a.trim_start().starts_with("contentsOf:"))
            && arg_vars
                .first()
                .is_some_and(|a0| fb.url_derived_vars.contains(a0))
        {
            catalog::SinkSpec {
                rule_id: 5,
                name: "Server-Side Request Forgery (SSRF)",
                cwe: "CWE-918",
                hazard_mask: HAZ_SSRF,
                secondary_lang: None,
                primary_arg: Some(0),
            }
        } else {
            spec
        };

        // Typestate override 2: SnakeYAML `Yaml(SafeConstructor(...))` -> `TS_DESER_SAFE`
        if spec.rule_id == 6
            && method_lower == "load"
            && let Some(rv) = resolved_recv_var
            && fb.safe_deser_vars.contains(&rv)
        {
            return fb.emit_unknown_clean(span);
        }

        // Precision override 3: Swift `Process()` with known non-shell `executableURL`
        if spec.rule_id == 2
            && lang == FlatLang::Swift
            && matches!(method.as_str(), "run" | "launch")
            && let Some(rv) = resolved_recv_var
            && let Some(bin) = fb.var_exec_bin.get(&rv)
            && !catalog::is_shell_binary(bin)
        {
            return fb.emit_unknown_clean(span);
        }

        // Precision override 4: Kotlin `Runtime.getRuntime().exec(arrayOf(...))` / `ProcessBuilder(...)`
        // with non-shell first element (still checking `arg 1` `envp` on `Runtime.exec`, ignoring `workingDir`).
        let is_flat_runtime_exec = spec.rule_id == 2
            && method == "exec"
            && (recv_str
                .unwrap_or("")
                .to_ascii_lowercase()
                .contains("runtime")
                || recv_type_opt
                    .as_deref()
                    .unwrap_or("")
                    .to_ascii_lowercase()
                    .contains("runtime"));
        if spec.rule_id == 2
            && matches!(method.as_str(), "ProcessBuilder" | "command")
            && let Some(&a0) = arg_vars.first()
            && is_safe_non_shell_argv(fb, a0)
        {
            return fb.emit_unknown_clean(span);
        }
        if is_flat_runtime_exec {
            if let Some(&a0) = arg_vars.first()
                && !is_safe_non_shell_argv(fb, a0)
            {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    a0,
                    span,
                );
            }
            if let Some(&a1) = arg_vars.get(1)
                && arg_texts.get(1).is_none_or(|t| t.trim() != "null")
            {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    a1,
                    span,
                );
            }
            return fb.emit_unknown_clean(span);
        }

        // Precision override 5: Suppress eager `OP_SINK` on Kotlin `File(base, user)` / `Paths.get(base, user)`
        // when immediately chained with `.canonicalFile` / `.canonicalPath` / `.normalize()` / `.toRealPath()`.
        let suppress_path_ctor_sink = spec.rule_id == 4
            && fb.suppress_eager_path_ctor_sink
            && matches!(
                callee_lower.as_str(),
                "file" | "java.io.file" | "paths.get" | "path.of"
            );

        if suppress_path_ctor_sink {
            // Skip eager sink emission; propagate taint + `derived_from` below!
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
            } else if arg_vars.is_empty()
                && let Some(rv) = resolved_recv_var
            {
                emit_sink_inst(
                    fb,
                    spec.rule_id,
                    spec.hazard_mask,
                    spec.secondary_lang,
                    rv,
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
        } else if let Some(rv) = resolved_recv_var {
            // 0-arg receiver sink (`proc.run()`, `proc.launch()`, `url.openConnection()`)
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
                if matches!(
                    callee_lower.as_str(),
                    "file" | "java.io.file" | "paths.get" | "path.of"
                ) {
                    fb.path_vars.insert(acc);
                    if let Some(&target_arg) = arg_vars
                        .iter()
                        .rev()
                        .find(|av| !fb.var_const_str.contains_key(av))
                        .or_else(|| arg_vars.first())
                    {
                        fb.record_derived_from(acc, target_arg);
                    }
                }
                return acc;
            }
        }
        return fb.emit_unknown_clean(span);
    }

    // Pure taint-preserving transformers & reversible de-sanitizing decoders in Kotlin/Swift/Ruby
    let is_flat_desan_decoder = catalog::is_desanitizing_decoder(&callee_lower, &method_lower)
        || (method_lower == "decode"
            && recv_type_opt
                .as_deref()
                .is_some_and(|t| t.to_ascii_lowercase().contains("base64")));
    if is_flat_desan_decoder {
        let arg_var = arg_vars.first().copied().or(resolved_recv_var);
        if let Some(av) = arg_var
            && let Some(&pre_encode_var) = fb.encoded_vars.get(&av)
        {
            let dst = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst,
                    src1: pre_encode_var,
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(dst, pre_encode_var);
            return dst;
        }
    }
    if is_flat_desan_decoder
        || catalog::is_taint_preserving_transformer(&callee_lower, &method_lower)
    {
        let mut res = lower_taint_preserving_transformer(
            fb,
            &method_lower,
            recv_str,
            recv_expr_var,
            &arg_vars,
            &arg_const_strs,
            span,
        );
        if let Some(cs) = charset::charset_for_builtin_sanitizer(&callee_lower) {
            let pre_encode = fb.encoded_vars.get(&res).copied().unwrap_or(res);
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
            fb.encoded_vars.insert(narrowed, pre_encode);
            res = narrowed;
        }
        return res;
    }

    if catalog::is_safe_xml_or_deser_call(fb.language, &callee_lower, &arg_texts) {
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
            if !fb.var_const_str.contains_key(&av) && !fb.var_const_int.contains_key(&av) {
                fb.record_derived_from(ret_var, av);
            }
        }
    }
    let mnet_role = if !is_ctor_call {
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
        )
    } else {
        None
    };
    let mnet_handled_ret = matches!(
        mnet_role,
        Some(
            mnet::InferredApiRole::Sanitize { .. }
                | mnet::InferredApiRole::GuardPredicate
                | mnet::InferredApiRole::SafeDeserXml
                | mnet::InferredApiRole::SourceHttp
                | mnet::InferredApiRole::SourceEnvFile
                | mnet::InferredApiRole::Propagator
        )
    );
    if !is_ctor_call
        && !mnet_handled_ret
        && !is_excluded_receiver_chain_method(&method, &method_lower)
        && let Some(rv) = recv_var
        && recv_str.is_none_or(|r| !is_static_namespace_receiver(r))
    {
        let (sblk, slocal) = fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: ret_var,
                src1: rv,
                src2: 0,
                imm: 0,
            },
            span,
        );
        if let Some(tpl) = fb.var_template_str.get(&rv).cloned() {
            fb.var_template_str.insert(ret_var, tpl);
        }
        fb.speculative_sink_locs.push((cs_idx, sblk, slocal));
    }
    let receiver_source_call = recv_var.and_then(|rv| fb.var_from_call.get(&rv).copied());
    fb.call_sites.push(PendingCallSite {
        inst_idx: 0,
        block_idx: blk as u16,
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
        resolved_targets: Vec::new(),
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

fn decompose_call<'t, 'g>(mut node: NodeRef<'t, 'g>) -> Option<CallParts<'t, 'g>> {
    // Unwrap Rust postfix `.await` (`[inner, ".", "await"]`) and `?` (`[inner, "?"]`)
    for _ in 0..8 {
        let k: Vec<_> = node
            .children()
            .filter(|c| !node_text(*c).trim().is_empty())
            .collect();
        if k.len() == 3
            && node_text(k[1]).trim() == "."
            && (k[2].kind() == "keyword_await" || node_text(k[2]).trim() == "await")
        {
            node = k[0];
            continue;
        }
        if k.len() == 2 && node_text(k[1]).trim() == "?" {
            node = k[0];
            continue;
        }
        break;
    }

    let kind = node.kind();
    let kids: Vec<_> = node.children().collect();
    if kids.len() < 2 {
        return None;
    }

    // Standard `call_expression` / `statement_call_expression` (TS, Go, C/C++)
    if matches!(kind, "call_expression" | "statement_call_expression") {
        let last = *kids.last().unwrap();
        let (callee_slice, args) = if kids.len() >= 3
            && node_text(last).trim() == ")"
            && let Some(open_idx) = kids.iter().rposition(|k| node_text(*k).trim() == "(")
            && open_idx > 0
        {
            // C++ `call_expression -> [postfix, "(", args?, ")"]`
            let mut a = Vec::new();
            for &mid in &kids[open_idx + 1..kids.len() - 1] {
                a.extend(collect_arg_nodes(mid));
            }
            (&kids[..open_idx], a)
        } else {
            (&kids[..1], collect_arg_nodes(last))
        };
        let callee_raw: String = callee_slice.iter().map(|k| node_text(*k)).collect();
        let callee_raw = callee_raw.trim().to_string();
        let receiver_node = extract_compound_receiver(callee_slice);
        let callee_expr_node = if receiver_node.is_none() {
            extract_direct_callee_expr(callee_slice)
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

    // Java/C#/TS/PHP `new Foo(a, b)` and C# object initializers `new Foo { Prop = val }`
    if matches!(
        kind,
        "object_creation_expression" | "new_expression" | "class_instance_creation_expression"
    ) || (matches!(kind, "primary_expression" | "statement_primary_expression")
        && node_text(kids[0]).trim() == "new")
    {
        let raw = node_text(node).trim();
        let open_opt = raw.find('(').or_else(|| raw.find('{'));
        let open = open_opt?;
        let callee_raw = raw[..open]
            .trim()
            .trim_start_matches("new ")
            .trim()
            .to_string();
        let mut args = Vec::new();
        if let Some(args_node) = kids
            .iter()
            .copied()
            .find(|k| matches!(k.kind(), "arguments" | "argument_list"))
        {
            args.extend(collect_arg_nodes(args_node));
        } else if raw.contains('(')
            && !kids
                .last()
                .is_some_and(|k| node_text(*k).trim().starts_with('{'))
        {
            args.extend(collect_arg_nodes(*kids.last().unwrap()));
        }
        // Collect RHS expressions from C# object initializer `{ Prop = val, ... }`
        if let Some(init_node) = kids
            .iter()
            .copied()
            .find(|k| k.kind().contains("initializer") || node_text(*k).trim().starts_with('{'))
        {
            let mut istack = vec![init_node];
            while let Some(cur) = istack.pop() {
                let ck: Vec<_> = cur
                    .children()
                    .filter(|c| !node_text(*c).trim().is_empty())
                    .collect();
                if ck.len() >= 3 && node_text(ck[1]).trim() == "=" {
                    args.push(ck[2]);
                    continue;
                }
                push_children_rev(&mut istack, cur);
            }
        }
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
            let mut callee_slice = &kids[..kids.len() - 1];
            // Strip Rust turbofish `["::", type_arguments]` (e.g. `.collect::<String>()`)
            if callee_slice.len() >= 5
                && node_text(callee_slice[callee_slice.len() - 2]).trim() == "::"
                && node_text(callee_slice[callee_slice.len() - 1])
                    .trim()
                    .starts_with('<')
            {
                callee_slice = &callee_slice[..callee_slice.len() - 2];
            }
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
        || matches!(
            u.kind(),
            "arrow_function"
                | "lambda_expression"
                | "lambda"
                | "closure_expression"
                | "condition_closure_expression"
                | "function_literal"
                | "func_literal"
        )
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
            | "closure_expression"
            | "condition_closure_expression"
            | "function_literal"
            | "func_literal"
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
                | "array_entry"
        ) {
            out.push(cur);
            continue;
        }
        if matches!(k, "tuple" | "tuple_expression") && cur.byte_range() == container.byte_range() {
            push_children_rev(&mut stack, cur);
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
                | "array_entries"
                | "tuple_expression_tail"
                | "tuple_expression_elements"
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

fn extract_braced_interpolations_parts(s: &str, open: &str, close: &str) -> Vec<RawInterpPart> {
    let mut parts = Vec::new();
    let mut cur_const = String::new();
    let mut rest = s;
    while let Some(start) = rest.find(open) {
        cur_const.push_str(&rest[..start]);
        let after = &rest[start + open.len()..];
        if let Some(end) = after.find(close) {
            let expr = after[..end].trim();
            let base = expr
                .split(['.', '[', '(', ' ', '!', ':'])
                .next()
                .unwrap_or("")
                .trim();
            if !base.is_empty() && is_simple_ident(base) {
                if !cur_const.is_empty() {
                    parts.push(RawInterpPart::Const(std::mem::take(&mut cur_const)));
                }
                parts.push(RawInterpPart::Expr(base.to_string()));
            } else {
                cur_const.push_str(TAINT_SENTINEL);
            }
            rest = &after[end + close.len()..];
        } else {
            cur_const.push_str(open);
            rest = after;
        }
    }
    cur_const.push_str(rest);
    if !cur_const.is_empty() {
        parts.push(RawInterpPart::Const(cur_const));
    }
    parts
}

fn extract_php_interpolations_parts(s: &str) -> Vec<RawInterpPart> {
    let mut parts = Vec::new();
    let mut cur_const = String::new();
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        // Handle `{$var}` / `{$_GET['x']}` / `{$arr[k]}` braced PHP interpolations cleanly
        if bytes[i] == b'{'
            && i + 1 < bytes.len()
            && bytes[i + 1] == b'$'
            && let Some(rel_close) = s[i + 2..].find('}')
        {
            let expr = s[i + 2..i + 2 + rel_close].trim();
            if !expr.is_empty() {
                if !cur_const.is_empty() {
                    parts.push(RawInterpPart::Const(std::mem::take(&mut cur_const)));
                }
                parts.push(RawInterpPart::Expr(expr.to_string()));
                i = i + 2 + rel_close + 1;
                continue;
            }
        }
        if bytes[i] == b'$'
            && i + 1 < bytes.len()
            && (bytes[i + 1].is_ascii_alphabetic() || bytes[i + 1] == b'_')
        {
            let start = i + 1;
            let mut j = start;
            while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                j += 1;
            }
            // Capture optional bracket index e.g. `$_GET['id']`
            if j < bytes.len()
                && bytes[j] == b'['
                && let Some(rel_rb) = s[j + 1..].find(']')
            {
                j = j + 1 + rel_rb + 1;
            }
            if !cur_const.is_empty() {
                parts.push(RawInterpPart::Const(std::mem::take(&mut cur_const)));
            }
            parts.push(RawInterpPart::Expr(s[start..j].to_string()));
            i = j;
        } else if let Some(ch) = s[i..].chars().next() {
            cur_const.push(ch);
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    if !cur_const.is_empty() {
        parts.push(RawInterpPart::Const(cur_const));
    }
    parts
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
            | "??"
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
    let bytes = trimmed.as_bytes();
    let mut depth = 0i32;
    let mut in_quote: Option<u8> = None;
    let mut best: Option<(usize, usize)> = None;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = in_quote {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == q {
                in_quote = None;
            }
            i += 1;
            continue;
        }
        if depth == 0
            && i + 1 < bytes.len()
            && matches!(
                (b, bytes[i + 1]),
                (b':', b':') | (b'-', b'>') | (b'?', b'.')
            )
        {
            best = Some((i, 2));
            i += 2;
            continue;
        }
        match b {
            b'"' | b'\'' | b'`' => in_quote = Some(b),
            b'(' | b'[' | b'<' => depth += 1,
            b')' | b']' | b'>' => depth = (depth - 1).max(0),
            b'.' if depth == 0 => best = Some((i, 1)),
            _ => {}
        }
        i += 1;
    }
    if let Some((pos, sep_len)) = best {
        let recv = trimmed[..pos].trim();
        let leaf = trimmed[pos + sep_len..].trim();
        if !leaf.is_empty() {
            return (
                (!recv.is_empty()).then(|| recv.to_string()),
                leaf.to_string(),
            );
        }
    }
    (None, trimmed.to_string())
}

fn normalize_var_name(language: &str, raw: &str) -> String {
    let t = raw.trim();
    if matches!(language, "php" | "php_only" | "bash") {
        t.trim_start_matches('$').to_string()
    } else if language == "rust" {
        t.strip_prefix("mut ")
            .map(str::trim)
            .unwrap_or(t)
            .to_string()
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
            | "dot_identifier"
            | "keyword_raw"
            | "keyword_default"
            | "keyword_union"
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
            | "matched_if_only"
            | "unmatched_if_statement"
            | "selection_statement"
    ) {
        return true;
    }
    matches!(
        kind,
        "open_statement"
            | "matched_statement"
            | "matched_if_statement"
            | "closed_statement"
            | "simple_statement"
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
    ) && matches!(
        first_non_empty_child_text(node),
        "while" | "for" | "do" | "foreach"
    )
}

fn is_try_node(node: NodeRef<'_, '_>) -> bool {
    let kind = node.kind();
    if matches!(kind, "try_statement" | "try_expression") {
        return true;
    }
    matches!(
        kind,
        "open_statement" | "matched_statement" | "closed_statement" | "simple_statement"
    ) && first_non_empty_child_text(node) == "try"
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
    if matches!(
        kind,
        "simple_statement"
            | "statement"
            | "statement_node"
            | "non_if_statement"
            | "matched_statement"
            | "closed_statement"
            | "open_statement"
    ) {
        return first_non_empty_child_text(node) == "return";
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
            | "unsafe_block_expression"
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
                | "matched_if_statement"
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

fn is_py_import_wrapper(node: NodeRef<'_, '_>) -> bool {
    if matches!(node.kind(), "import_statement" | "import_from_statement") {
        return true;
    }
    if node.kind() != "simple_statement" {
        return false;
    }
    let trimmed = node_text(node).trim();
    trimmed.starts_with("import ") || trimmed.starts_with("from ")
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
            && !is_try_node(cur)
            && !is_php_echo_node(cur)
            && !is_py_assignment_wrapper(cur)
            && !is_py_import_wrapper(cur)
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
    // C# verbatim raw string (`@"..."`, `$@"..."`, `@$"..."`)
    if let Some(after_at) = orig
        .strip_prefix("@\"")
        .or_else(|| orig.strip_prefix("$@\""))
        .or_else(|| orig.strip_prefix("@$\""))
        && let Some(inner) = after_at.strip_suffix('"')
    {
        return inner.to_string();
    }
    // Rust raw string (`r#"..."#`, `br#"..."#`, `r##"..."##`)
    if let Some(after_r) = orig.strip_prefix("br").or_else(|| orig.strip_prefix('r')) {
        let hashes = after_r.bytes().take_while(|&b| b == b'#').count();
        if hashes > 0 {
            let prefix = format!("{}\"", "#".repeat(hashes));
            let suffix = format!("\"{}", "#".repeat(hashes));
            if let Some(inner) = after_r
                .strip_prefix(&prefix)
                .and_then(|t| t.strip_suffix(&suffix))
            {
                return inner.to_string();
            }
        }
    }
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

/// Detects whether a quoted string or regex literal is raw (does not interpret `\X` escapes):
/// Python `r"..."`/`r'...'`/`rb"..."`, Rust `r"..."`/`r#"..."#`, Go backtick `` `...` ``,
/// C# `@"..."`, JS/TS/Ruby `/.../` regex literal.
fn is_raw_string_or_regex_literal(raw: &str) -> bool {
    let s = raw.trim();
    if s.starts_with('`') && s.ends_with('`') {
        return true;
    }
    if s.starts_with('/') && s.len() >= 2 && s[1..].contains('/') {
        return true;
    }
    if s.starts_with("@\"") || s.starts_with("$@\"") || s.starts_with("@$\"") {
        return true;
    }
    let prefix_end = s.find(|c: char| !c.is_ascii_alphabetic()).unwrap_or(0);
    if prefix_end > 0 {
        let prefix = &s[..prefix_end];
        let rest = &s[prefix_end..];
        if (prefix.contains('r') || prefix.contains('R'))
            && (rest.starts_with('"') || rest.starts_with('\'') || rest.starts_with('#'))
        {
            return true;
        }
    }
    false
}

/// Unquotes a string literal and unescapes non-raw string escapes via
/// `charset::unescape_string_literal` so regex compilation receives the true runtime pattern.
fn unquote_regex_literal(raw: &str) -> String {
    let is_raw = is_raw_string_or_regex_literal(raw);
    let inner = unquote_string(raw);
    charset::unescape_string_literal(&inner, is_raw)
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
    for _ in 0..64 {
        let kind = node.kind();
        if is_literal_kind(kind)
            || is_ident_kind(kind)
            || matches!(
                kind,
                "arrow_function"
                    | "lambda_expression"
                    | "closure_expression"
                    | "condition_closure_expression"
                    | "function_literal"
                    | "func_literal"
            )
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
        if kids.len() == 3
            && node_text(kids[1]).trim() == "."
            && (kids[2].kind() == "keyword_await" || node_text(kids[2]).trim() == "await")
        {
            node = kids[0];
            continue;
        }
        if kids.len() == 2 && node_text(kids[1]).trim() == "?" {
            node = kids[0];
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

#[inline]
fn is_sql_command_ctor(method_lower: &str) -> bool {
    matches!(
        method_lower,
        "sqlcommand"
            | "oledbcommand"
            | "odbccommand"
            | "npgsqlcommand"
            | "mysqlcommand"
            | "sqlitecommand"
    )
}

/// Strips balanced generic angle-bracket arguments (`ILogger<MyClass, Extra>` -> `ILogger`)
/// so whitespace inside generic parameter lists never splits the type token.
fn strip_generic_angle_brackets(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut depth = 0u32;
    for ch in raw.chars() {
        match ch {
            '<' => depth = depth.saturating_add(1),
            '>' => depth = depth.saturating_sub(1),
            _ if depth == 0 => out.push(ch),
            _ => {}
        }
    }
    out
}

/// Returns true if a parameter's declared type is a trusted infrastructure, DB handle,
/// HTTP response sink, logger, or cancellation/context object rather than user data.
fn is_trusted_infra_param_type(param_name: &str, raw_param_text: &str) -> bool {
    let t = raw_param_text.trim();
    if t.is_empty() {
        return false;
    }
    let before_default = t.split('=').next().unwrap_or(t).trim();
    let ty_raw: String = if let Some((_, after_colon)) = before_default.split_once(':') {
        strip_generic_angle_brackets(after_colon)
    } else {
        let stripped = strip_generic_angle_brackets(before_default);
        let parts: Vec<&str> = stripped
            .split_whitespace()
            .filter(|tok| !tok.starts_with('@') && !tok.starts_with('['))
            .collect();
        if parts.len() >= 2 {
            if parts[0] == param_name {
                parts[1].to_string()
            } else if *parts.last().unwrap() == param_name {
                parts[parts.len() - 2].to_string()
            } else {
                return false;
            }
        } else if parts.len() == 1 && parts[0] != param_name {
            parts[0].to_string()
        } else {
            return false;
        }
    };

    let mut s = ty_raw.trim();
    loop {
        let next = s
            .trim()
            .trim_start_matches('&')
            .trim_start_matches("mut ")
            .trim_start_matches('*')
            .trim_end_matches('?')
            .trim_end_matches('!')
            .trim_end_matches('*')
            .trim_end_matches('&')
            .trim_end_matches("[]")
            .trim();
        if next == s {
            break;
        }
        s = next;
    }
    if s.is_empty() {
        return false;
    }
    let full_lower = s.to_ascii_lowercase();
    if full_lower == "context.context" {
        return true;
    }
    // Preserve web framework HTTP request context handles (`gin.Context`, `echo.Context`, `fiber.Ctx`).
    if full_lower.contains("gin.context")
        || full_lower.contains("echo.context")
        || full_lower.contains("fiber.ctx")
    {
        return false;
    }
    let leaf = full_lower
        .rsplit(['.', ':', '\\', ' '])
        .find(|seg| !seg.is_empty())
        .unwrap_or(full_lower.as_str())
        .trim_matches(|c| matches!(c, '*' | '&' | '?' | '!'));
    matches!(
        leaf,
        "sqlconnection"
            | "oledbconnection"
            | "npgsqlconnection"
            | "mysqlconnection"
            | "sqliteconnection"
            | "idbconnection"
            | "dbconnection"
            | "dbcontext"
            | "connection"
            | "datasource"
            | "entitymanager"
            | "sessionfactory"
            | "sqlsession"
            | "transaction"
            | "idbtransaction"
            | "httpresponse"
            | "httpservletresponse"
            | "responsewriter"
            | "httpresponsemessage"
            | "logger"
            | "ilogger"
            | "cancellationtoken"
            | "context"
            | "printwriter"
            | "servletoutputstream"
            | "outputstream"
    )
}

fn record_typed_decl_into(node: NodeRef<'_, '_>, out: &mut HashMap<String, String>) {
    let ty_node = child_of_kind(node, "unann_type")
        .or_else(|| child_of_kind(node, "type"))
        .or_else(|| child_of_kind(node, "non_tuple_type"))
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

/// Records C/C++ local declaration metadata (pointer types, unsigned types, and uninitialized
/// scalar/pointer local variables for CWE-761, CWE-835, CWE-253, and CWE-457).
fn record_c_local_decl_metadata(fb: &mut FnBuilder<'_>, node: NodeRef<'_, '_>) {
    let full_txt = node_text(node).trim();
    // Skip `static`, `extern`, `typedef`, `struct`/`union`/`enum` aggregates, and function prototypes.
    if full_txt.starts_with("typedef ")
        || full_txt.starts_with("extern ")
        || full_txt.starts_with("static ")
        || full_txt.contains("struct ")
        || full_txt.contains("union ")
        || full_txt.contains("enum ")
    {
        return;
    }
    let is_unsigned = full_txt.starts_with("unsigned ")
        || full_txt.contains(" unsigned ")
        || full_txt.starts_with("size_t ")
        || full_txt.starts_with("uint8_t ")
        || full_txt.starts_with("uint16_t ")
        || full_txt.starts_with("uint32_t ")
        || full_txt.starts_with("uint64_t ")
        || full_txt.starts_with("uintptr_t ");
    let mut stack = vec![node];
    while let Some(cur) = stack.pop() {
        let ck = cur.kind();
        if matches!(ck, "init_declarator" | "unresolved_init_declarator") {
            let dtxt = node_text(cur).trim();
            // C++ `std::regex re("^[a-z]+$");` direct-initialization regex tracking
            if fb.language == "cpp"
                && !dtxt.contains('=')
                && (full_txt.contains("std::regex") || full_txt.starts_with("regex "))
                && let Some((lhs_name, paren_rest)) = dtxt.split_once('(')
            {
                let vname = lhs_name.trim();
                if is_simple_ident(vname)
                    && let Some(pat) = extract_inline_regex_arg(&format!("({paren_rest}"))
                {
                    let v = fb.get_or_alloc_var(vname);
                    if let Some(cs) = charset::compile_regex_charset(&pat) {
                        fb.var_regex_charset.insert(v, cs);
                    }
                    if is_redos_pattern(&pat) {
                        fb.redos_regex_vars.insert(v);
                    }
                }
                continue;
            }
            // Skip function prototype declarations like `int helper(int x);`
            if !dtxt.contains('=') && dtxt.contains('(') {
                continue;
            }
            let has_init = dtxt.contains('=');
            let is_array = dtxt.contains('[');
            let is_ptr = dtxt.starts_with('*')
                || dtxt.split('=').next().is_some_and(|lhs| lhs.contains('*'));
            let decl_part = if let Some((lhs, _)) = dtxt.split_once('=') {
                lhs
            } else {
                dtxt
            };
            let id_opt = cur
                .children()
                .next()
                .and_then(|c| find_first(c, is_ident_node))
                .or_else(|| find_first(cur, is_ident_node));
            if let Some(id_node) = id_opt {
                let vname = node_text(id_node).trim();
                if is_simple_ident(vname) && decl_part.contains(vname) {
                    let v = fb.get_or_alloc_var(vname);
                    if is_ptr {
                        fb.c_ptr_vars.insert(v);
                    }
                    if is_unsigned && !is_ptr && !is_array {
                        fb.c_unsigned_vars.insert(v);
                    }
                    if !has_init && !is_array {
                        fb.c_uninit_vars.insert(v);
                    }
                }
            }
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
    if (t.starts_with("@\"") || t.starts_with("$@\"") || t.starts_with("@$\"")) && t.ends_with('"')
    {
        return true;
    }
    if let Some(after_r) = t.strip_prefix("br").or_else(|| t.strip_prefix('r')) {
        let hashes = after_r.bytes().take_while(|&b| b == b'#').count();
        if hashes > 0 {
            let prefix = format!("{}\"", "#".repeat(hashes));
            let suffix = format!("\"{}", "#".repeat(hashes));
            if after_r.starts_with(&prefix) && after_r.ends_with(&suffix) {
                return true;
            }
        }
    }
    let t = t.trim_start_matches(['b', 'B', 'r', 'R', 'u', 'U']);
    t.len() >= 2
        && ((t.starts_with('"') && t.ends_with('"'))
            || (t.starts_with('\'') && t.ends_with('\''))
            || (t.starts_with('`') && t.ends_with('`') && !t.contains("${")))
}

/// Returns true if an unresolved method call returns a boolean predicate or numeric/size scalar
/// and therefore must NOT propagate receiver taint via sound-by-default receiver-chain copying.
fn is_excluded_receiver_chain_method(method_raw: &str, method_lower: &str) -> bool {
    if method_lower.is_empty() || method_lower.ends_with('?') {
        return true;
    }
    let camel_prefix = |p: &str| {
        method_raw.len() > p.len()
            && method_lower.starts_with(p)
            && method_raw.as_bytes()[p.len()].is_ascii_uppercase()
    };
    // Boolean predicates
    if method_lower.starts_with("is_")
        || method_lower.starts_with("has_")
        || method_lower.starts_with("can_")
        || method_lower.starts_with("should_")
        || camel_prefix("is")
        || camel_prefix("has")
        || camel_prefix("can")
        || camel_prefix("should")
        || method_lower.starts_with("starts")
        || method_lower.starts_with("ends")
        || method_lower.starts_with("contains")
        || method_lower.starts_with("equals")
        || method_lower.starts_with("matches")
        || method_lower.starts_with("valid")
        || method_lower.starts_with("check")
        || matches!(method_lower, "empty" | "exists" | "test" | "eq" | "ne")
    {
        return true;
    }
    // Numeric / size / index reducers
    method_lower.starts_with("index")
        || method_lower.starts_with("lastindex")
        || method_lower.starts_with("compare")
        || method_lower.starts_with("codepoint")
        || method_lower.ends_with("_len")
        || method_lower.ends_with("length")
        || method_lower.ends_with("_size")
        || method_lower.ends_with("_count")
        || matches!(
            method_lower,
            "len"
                | "length"
                | "size"
                | "count"
                | "hashcode"
                | "cmp"
                | "ord"
                | "charcodeat"
                | "pos"
                | "find"
                | "search"
                | "min"
                | "max"
                | "capacity"
        )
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
        .trim_start_matches('$')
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
    let has_select_from = upper.contains("SELECT ") && upper.contains(" FROM ") && {
        let has_sql_clause_or_op = upper.contains(" WHERE ")
            || upper.contains(" JOIN ")
            || upper.contains(" ORDER BY ")
            || upper.contains(" GROUP BY ")
            || upper.contains(" LIMIT ")
            || upper.contains(" UNION ")
            || tpl
                .as_bytes()
                .iter()
                .any(|b| matches!(b, b'*' | b'=' | b',' | b'\'' | b'"' | b'`' | b';'));
        has_sql_clause_or_op || (tpl.contains("SELECT ") && tpl.contains(" FROM "))
    };
    if has_select_from
        || upper.contains("INSERT INTO ")
        || (upper.contains("UPDATE ") && upper.contains(" SET ") && tpl.contains('='))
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
        block_idx: blk as u16,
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
        resolved_targets: Vec::new(),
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

/// Splits a printf/Go/Rust/Python format string into ordered `StrPart::Const` chunks and
/// `StrPart::Var(arg_var)` holes, returning `(parts, used_arg_prefix_len)`.
fn split_format_parts(fmt_str: &str, val_args: &[u16]) -> (Vec<StrPart>, usize) {
    let bytes = fmt_str.as_bytes();
    let mut parts: Vec<StrPart> = Vec::new();
    let mut cur_const = String::new();
    let mut i = 0usize;
    let mut arg_idx = 0usize;
    let mut used_max = 0usize;

    let push_arg =
        |parts: &mut Vec<StrPart>, cur_const: &mut String, used_max: &mut usize, idx: usize| {
            if let Some(&av) = val_args.get(idx) {
                if !cur_const.is_empty() {
                    parts.push(StrPart::Const(std::mem::take(cur_const)));
                }
                parts.push(StrPart::Var(av));
                *used_max = (*used_max).max(idx + 1);
            }
        };

    while i < bytes.len() {
        if bytes[i] == b'%' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'%' {
                cur_const.push('%');
                i += 2;
                continue;
            }
            let mut j = i + 1;
            while j < bytes.len() && matches!(bytes[j], b'-' | b'+' | b' ' | b'#' | b'0') {
                j += 1;
            }
            if j < bytes.len() && bytes[j] == b'*' {
                j += 1;
            } else {
                while j < bytes.len() && bytes[j].is_ascii_digit() {
                    j += 1;
                }
            }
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
                let cur = arg_idx;
                arg_idx += 1;
                push_arg(&mut parts, &mut cur_const, &mut used_max, cur);
                i = j + 1;
                continue;
            }
        }
        if bytes[i] == b'{' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'{' {
                cur_const.push('{');
                i += 2;
                continue;
            }
            if bytes[i + 1] == b'}' {
                let cur = arg_idx;
                arg_idx += 1;
                push_arg(&mut parts, &mut cur_const, &mut used_max, cur);
                i += 2;
                continue;
            }
            if let Some(close_off) = fmt_str[i + 1..].find('}') {
                let inner = &fmt_str[i + 1..i + 1 + close_off];
                let head = inner.split([':', '!']).next().unwrap_or(inner);
                if head.is_empty() && inner.starts_with([':', '!']) {
                    let cur = arg_idx;
                    arg_idx += 1;
                    push_arg(&mut parts, &mut cur_const, &mut used_max, cur);
                    i += close_off + 2;
                    continue;
                }
                if !head.is_empty()
                    && head.chars().all(|c| c.is_ascii_digit())
                    && let Ok(pos) = head.parse::<usize>()
                {
                    push_arg(&mut parts, &mut cur_const, &mut used_max, pos);
                    i += close_off + 2;
                    continue;
                }
            }
        }
        if bytes[i] == b'}' && i + 1 < bytes.len() && bytes[i + 1] == b'}' {
            cur_const.push('}');
            i += 2;
            continue;
        }
        if let Some(ch) = fmt_str[i..].chars().next() {
            cur_const.push(ch);
            i += ch.len_utf8();
        } else {
            break;
        }
    }
    if !cur_const.is_empty() {
        parts.push(StrPart::Const(cur_const));
    }
    (parts, used_max)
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
        let saved_stack = fb.stack_array_vars.contains(&buf_var);
        let saved_cap = fb.var_buf_cap.get(&buf_var).copied();
        let specs = arg_const_strs
            .get(2)
            .and_then(|o| o.as_deref())
            .map(parse_c_printf_specifiers);
        let num_cs = MapleCharSet128::hex().union(MapleCharSet128::from_bytes(b"xX+-."));
        let mut eff_args = Vec::with_capacity(arg_vars[3..].len());
        for (i, &av) in arg_vars[3..].iter().enumerate() {
            let eff_av = if specs
                .as_ref()
                .and_then(|sp| sp.get(i).copied())
                .unwrap_or(false)
            {
                let san = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: san,
                        src1: av,
                        src2: 0,
                        imm: ALL_INJECTION_HAZ,
                    },
                    span,
                );
                let mask_idx = fb.intern_charset_mask(num_cs);
                let narrowed = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_CHARSET_INTERSECT,
                        aux: 0,
                        dst: narrowed,
                        src1: san,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
                narrowed
            } else {
                av
            };
            eff_args.push(eff_av);
        }
        let acc = if let Some(Some(fs)) = arg_const_strs.get(2) {
            let (parts, used_count) = split_format_parts(fs, &eff_args);
            let (mut fmt_acc, _) = emit_interleaved_str_parts(fb, &parts, span);
            for &extra_v in eff_args.iter().skip(used_count) {
                let next = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: next,
                        src1: fmt_acc,
                        src2: extra_v,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(next, fmt_acc, extra_v);
                fmt_acc = next;
            }
            fmt_acc
        } else {
            let mut acc = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst: acc,
                    src1: arg_vars[2],
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(acc, arg_vars[2]);
            for &eff_av in &eff_args {
                let next = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: next,
                        src1: acc,
                        src2: eff_av,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(next, acc, eff_av);
                acc = next;
            }
            acc
        };
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: buf_var,
                src1: acc,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(buf_var, acc);
        if saved_stack {
            fb.stack_array_vars.insert(buf_var);
        }
        if let Some(c) = saved_cap {
            fb.var_buf_cap.insert(buf_var, c);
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
        let saved_stack = fb.stack_array_vars.contains(&buf_var);
        let saved_cap = fb.var_buf_cap.get(&buf_var).copied();
        let specs = arg_const_strs
            .get(1)
            .and_then(|o| o.as_deref())
            .map(parse_c_printf_specifiers);
        let num_cs = MapleCharSet128::hex().union(MapleCharSet128::from_bytes(b"xX+-."));
        let mut eff_args = Vec::with_capacity(arg_vars[2..].len());
        for (i, &av) in arg_vars[2..].iter().enumerate() {
            let eff_av = if specs
                .as_ref()
                .and_then(|sp| sp.get(i).copied())
                .unwrap_or(false)
            {
                let san = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_SANITIZE,
                        aux: 0,
                        dst: san,
                        src1: av,
                        src2: 0,
                        imm: ALL_INJECTION_HAZ,
                    },
                    span,
                );
                let mask_idx = fb.intern_charset_mask(num_cs);
                let narrowed = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_CHARSET_INTERSECT,
                        aux: 0,
                        dst: narrowed,
                        src1: san,
                        src2: 0,
                        imm: mask_idx,
                    },
                    span,
                );
                narrowed
            } else {
                av
            };
            eff_args.push(eff_av);
        }
        let acc = if let Some(Some(fs)) = arg_const_strs.get(1) {
            let (parts, used_count) = split_format_parts(fs, &eff_args);
            let (mut fmt_acc, _) = emit_interleaved_str_parts(fb, &parts, span);
            for &extra_v in eff_args.iter().skip(used_count) {
                let next = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: next,
                        src1: fmt_acc,
                        src2: extra_v,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(next, fmt_acc, extra_v);
                fmt_acc = next;
            }
            fmt_acc
        } else {
            let mut acc = fb.alloc_tmp();
            fb.emit(
                MapleInst {
                    op: OP_COPY,
                    aux: 0,
                    dst: acc,
                    src1: arg_vars[1],
                    src2: 0,
                    imm: 0,
                },
                span,
            );
            fb.emit_copy_metadata(acc, arg_vars[1]);
            for &eff_av in &eff_args {
                let next = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: next,
                        src1: acc,
                        src2: eff_av,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(next, acc, eff_av);
                acc = next;
            }
            acc
        };
        fb.emit(
            MapleInst {
                op: OP_COPY,
                aux: 0,
                dst: buf_var,
                src1: acc,
                src2: 0,
                imm: 0,
            },
            span,
        );
        fb.emit_copy_metadata(buf_var, acc);
        if saved_stack {
            fb.stack_array_vars.insert(buf_var);
        }
        if let Some(c) = saved_cap {
            fb.var_buf_cap.insert(buf_var, c);
        }
        if method_lower == "asprintf" {
            apply_c_addr_of_arg_clears(fb, arg_texts, span);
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
        if callee_lower == "fmt.fprintf"
            && let Some(Some(fs)) = arg_const_strs.get(1)
        {
            let (parts, used_count) = split_format_parts(fs, &arg_vars[2..]);
            let (mut fmt_acc, _) = emit_interleaved_str_parts(fb, &parts, span);
            for &extra_v in arg_vars[2..].iter().skip(used_count) {
                let tmp = fb.alloc_tmp();
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: tmp,
                        src1: fmt_acc,
                        src2: extra_v,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(tmp, fmt_acc, extra_v);
                fmt_acc = tmp;
            }
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: MERGE_STR_CONCAT,
                    dst: buf_var,
                    src1: buf_var,
                    src2: fmt_acc,
                    imm: 0,
                },
                span,
            );
            fb.emit_merge_metadata(buf_var, buf_var, fmt_acc);
            let piece = format_template_with_args(fs, &arg_vars[2..], fb);
            fb.var_const_str.remove(&buf_var);
            fb.var_template_str
                .insert(buf_var, format!("{prev_tpl}{piece}"));
        } else {
            for &av in &arg_vars[1..] {
                fb.emit(
                    MapleInst {
                        op: OP_MERGE,
                        aux: MERGE_STR_CONCAT,
                        dst: buf_var,
                        src1: buf_var,
                        src2: av,
                        imm: 0,
                    },
                    span,
                );
                fb.emit_merge_metadata(buf_var, buf_var, av);
            }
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
                    aux: MERGE_STR_CONCAT,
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
                    aux: MERGE_STR_CONCAT,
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
            let saved_stack = fb.stack_array_vars.contains(&buf_var);
            let saved_cap = fb.var_buf_cap.get(&buf_var).copied();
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
            if saved_stack {
                fb.stack_array_vars.insert(buf_var);
            }
            if let Some(c) = saved_cap {
                fb.var_buf_cap.insert(buf_var, c);
            }
        } else {
            fb.emit(
                MapleInst {
                    op: OP_MERGE,
                    aux: MERGE_STR_CONCAT,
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
) -> Option<mnet::InferredApiRole> {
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

    let role = mnet::infer_unseen_api(&feat_input)?;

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
            // Exclude cookie-setting APIs (`set_cookie`, `setcookie`, `addCookie`) from speculative
            // `header-injection` (`rule_id == 12`) — cookies are audited by `insecure-cookie` (20).
            if rule_id == 12
                && matches!(
                    method_name.to_ascii_lowercase().as_str(),
                    "set_cookie" | "setcookie" | "setrawcookie" | "addcookie" | "add_cookie"
                )
            {
                return Some(role);
            }
            // Respect parameterized-query safety: if arg 0 is a static SQL string literal
            // (e.g. `cursor.execute("SELECT * FROM users WHERE id = ?", (uid,))`) or a
            // non-shell argv list for CMDi, never emit a false speculative sink!
            if rule_id == 1 && arg_const_strs.first().and_then(|o| o.as_deref()).is_some() {
                return Some(role);
            }
            if rule_id == 2
                && let Some(&a0) = arg_vars.first()
                && is_safe_non_shell_argv(fb, a0)
            {
                return Some(role);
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
    Some(role)
}
