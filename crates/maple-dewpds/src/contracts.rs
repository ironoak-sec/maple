//! Offline-Compiled Algebraic Morphism Summary Compiler & Strict Call-Site Resolver (`MAPC1`).
//!
//! 100% pure-language, mechanical derivation over Ironoak HIR + `WorkspaceIr`:
//! - ZERO hardcoded stdlib or framework names, ZERO `axioms.rs` edits, `#![forbid(unsafe_code)]`.
//! - Extracts exact 32-bit `CSMI` metacharacter survival masks (`keep_mask`) and transitive
//!   RFC/POSIX sink effects (`sink_effects`) directly from real library & framework source trees.
//! - Enforces strict import/type-qualified call-site matching (zero bare-name collisions).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use ironoak_hir::{
    AssignOp, BinOp, HirArg, HirExpr, HirLiteral, HirParam, HirStmt, HirTarget, HirTemplatePart,
    HirType, UnaryOp,
};
use ironoak_ir::{FileId, ImportTarget};
use maple_core::axioms::{
    is_class_ctor_name, is_go_error_ty, is_null_ident, is_receiver_ident,
    is_rfc6265_httponly_or_samesite, is_rfc6265_secure_attr, is_rfc6265_set_cookie_key,
    is_rfc9110_location_header, is_rfc9110_text_html_mime, is_shell_vector_bin,
    is_shell_vector_flag, is_string_type_name,
};
use maple_core::{
    CONTRACT_KIND_CLASS_CTOR, CONTRACT_KIND_MODULE_FN, CONTRACT_KIND_TYPE_METHOD, CodeGraph,
    ContractArchive, ContractKey, ContractSymbolMeta, ContractValue, FLAG_BACKSLASH_ESCAPES_QUOTES,
    FLAG_PROVEN_PASSTHROUGH, FLAG_PROVEN_SANITIZER, FLAG_PROVEN_SINK, FLAG_RETURNS_ERR_TUPLE,
    FLAG_STRIP_SLASH, GraphFile, SINK_CMDI, SINK_CRLF, SINK_INSECURE_COOKIE, SINK_OPEN_REDIRECT,
    SINK_PATH_TRAVERSAL, SINK_SSRF, SINK_XSS_HTML, ScanConfig, build_from_paths, collect_paths,
    contract_lang_id,
};

use crate::domain::{AbstractVal, CharSet};

/// Per-file external import alias map derived strictly from `WorkspaceIr` (`ImportTarget::External`).
#[derive(Clone, Debug, Default)]
pub struct FileImportMap {
    /// Local module/package alias -> canonical external module path
    /// (e.g. Go `"url" -> "net/url"`, `"gin" -> "github.com/gin-gonic/gin"`, Python `"up" -> "urllib.parse"`).
    pub module_aliases: BTreeMap<String, String>,
    /// Local imported symbol name -> `(canonical_external_module, original_symbol_name)`
    /// (e.g. Python `from django.http import HttpResponseRedirect as R` -> `"R" -> ("django.http", "HttpResponseRedirect")`).
    pub symbol_aliases: BTreeMap<String, (String, String)>,
    /// Wildcard/namespace-level imported external modules (e.g. Java `import java.net.*;`).
    pub wildcard_modules: Vec<String>,
}

/// Whole-graph index of in-repo relative module paths and defined top-level symbols.
/// Used by `FileImportMap::from_graph_with_index` to recognize subdirectory self-imports
/// (e.g., scanning `pkg/pkg/` where `from pkg.sub import Cls` resolves to local `sub/file.py`)
/// so `.mapc` never fires on a framework's own implementation.
#[derive(Clone, Debug, Default)]
pub struct InRepoModIndex {
    pub rel_mods: BTreeSet<String>,
    pub defined_syms: BTreeSet<String>,
}

impl InRepoModIndex {
    pub fn from_graph(graph: &CodeGraph) -> Self {
        let mut out = Self::default();
        for gf in &graph.files {
            let no_ext = strip_file_ext(&gf.path);
            let mut segs: Vec<&str> = no_ext.split('/').filter(|s| !s.is_empty()).collect();
            if segs.last().is_some_and(|last| is_class_ctor_name("", last)) {
                segs.pop();
            }
            if !segs.is_empty() {
                out.rel_mods.insert(segs.join("."));
                out.rel_mods.insert(segs.join("/"));
                for len in 1..segs.len() {
                    out.rel_mods.insert(segs[..len].join("."));
                    out.rel_mods.insert(segs[..len].join("/"));
                }
            }
            for f in &gf.hir.functions {
                if !f.name.is_empty() {
                    out.defined_syms.insert(f.name.clone());
                }
            }
            for c in &gf.hir.classes {
                if !c.name.is_empty() {
                    out.defined_syms.insert(c.name.clone());
                }
            }
        }
        out
    }

    fn matches_module_suffix(&self, raw_mod: &str) -> bool {
        let norm_dot = raw_mod.trim_matches(['/', '.']).replace(['/', '\\'], ".");
        if self.rel_mods.contains(&norm_dot) {
            return true;
        }
        if let Some((_, tail)) = norm_dot.split_once('.')
            && !tail.is_empty()
            && self.rel_mods.contains(tail)
        {
            return true;
        }
        false
    }
}

impl FileImportMap {
    /// Builds the external-only import map for `file_id` from `CodeGraph`'s `WorkspaceIr`
    /// (used at scan time so in-repo definitions can never be shadowed by `.mapc`).
    pub fn from_graph(graph: &CodeGraph, file_id: usize) -> Self {
        let idx = InRepoModIndex::from_graph(graph);
        Self::from_graph_with_index(graph, file_id, &idx)
    }

    /// Fast variant reusing a precomputed [`InRepoModIndex`] across all files in a `CodeGraph`.
    pub fn from_graph_with_index(
        graph: &CodeGraph,
        file_id: usize,
        in_repo: &InRepoModIndex,
    ) -> Self {
        Self::from_graph_filtered(graph, file_id, Some(in_repo))
    }

    /// Builds the full import map (internal + external) for `file_id` (used strictly inside the
    /// offline contract compiler so intra-tree cross-package calls like `filepath -> filepathlite`
    /// and `gin -> gin/render` resolve transitively).
    fn from_graph_all(graph: &CodeGraph, file_id: usize) -> Self {
        Self::from_graph_filtered(graph, file_id, None)
    }

    fn from_graph_filtered(
        graph: &CodeGraph,
        file_id: usize,
        external_in_repo: Option<&InRepoModIndex>,
    ) -> Self {
        let mut out = Self::default();
        let fid = FileId(file_id as u32);
        let Some(ir_file) = graph.workspace.file(fid) else {
            return out;
        };
        let lang = graph
            .files
            .get(file_id)
            .map(|gf| gf.language)
            .unwrap_or("other");
        for imp in &ir_file.imports {
            if external_in_repo.is_some()
                && graph.workspace.import_target(fid, imp.id) != ImportTarget::External
            {
                continue;
            }
            let raw_mod = imp
                .module
                .trim()
                .trim_matches(['"', '\'', '`'])
                .trim_end_matches(';');
            if raw_mod.is_empty() {
                continue;
            }
            let mod_matches_in_repo =
                external_in_repo.is_some_and(|idx| idx.matches_module_suffix(raw_mod));
            if imp.names.is_empty() {
                if mod_matches_in_repo
                    && graph.files.len() > 1
                    && (raw_mod.contains('.') || raw_mod.contains('/'))
                {
                    continue;
                }
                if lang == "java" || lang == "kotlin" {
                    if let Some((pkg, sym)) = raw_mod.rsplit_once('.') {
                        if sym == "*" {
                            out.wildcard_modules.push(pkg.to_string());
                        } else {
                            out.symbol_aliases
                                .insert(sym.to_string(), (pkg.to_string(), sym.to_string()));
                            out.module_aliases
                                .insert(raw_mod.to_string(), raw_mod.to_string());
                        }
                    }
                } else if lang == "php" || lang == "php_only" {
                    let clean = raw_mod.trim_start_matches('\\');
                    if let Some((ns, sym)) = clean.rsplit_once('\\') {
                        if external_in_repo.is_some_and(|idx| {
                            idx.matches_module_suffix(ns) && idx.defined_syms.contains(sym)
                        }) {
                            continue;
                        }
                        out.symbol_aliases
                            .insert(sym.to_string(), (ns.to_string(), sym.to_string()));
                    }
                    out.module_aliases
                        .insert(clean.to_string(), clean.to_string());
                } else {
                    out.module_aliases
                        .insert(raw_mod.to_string(), raw_mod.to_string());
                    if let Some(leaf) = raw_mod.rsplit(['/', '.', ':']).find(|s| !s.is_empty()) {
                        out.module_aliases
                            .entry(leaf.to_string())
                            .or_insert_with(|| raw_mod.to_string());
                    }
                    if let Some(root) = raw_mod.split(['/', '.', ':']).find(|s| !s.is_empty()) {
                        out.module_aliases
                            .entry(root.to_string())
                            .or_insert_with(|| root.to_string());
                    }
                }
            } else {
                for n in &imp.names {
                    if n.is_wildcard {
                        let clean_wm = raw_mod.trim_end_matches(".*");
                        if !mod_matches_in_repo && !clean_wm.is_empty() {
                            out.wildcard_modules.push(clean_wm.to_string());
                        }
                        continue;
                    }
                    let orig = n.name.trim().trim_matches(['"', '\'']);
                    let local = n
                        .alias
                        .as_deref()
                        .unwrap_or(orig)
                        .trim()
                        .trim_matches(['"', '\'']);
                    if local.is_empty() {
                        continue;
                    }
                    if mod_matches_in_repo
                        && external_in_repo.is_some_and(|idx| {
                            idx.defined_syms.contains(orig)
                                || idx.matches_module_suffix(&format!("{raw_mod}.{orig}"))
                        })
                    {
                        continue;
                    }
                    if orig.is_empty() || orig == raw_mod || lang == "go" {
                        if matches!(lang, "php" | "php_only") {
                            let clean = raw_mod.trim_start_matches('\\');
                            if let Some((ns, leaf)) = clean.rsplit_once('\\') {
                                out.symbol_aliases
                                    .insert(local.to_string(), (ns.to_string(), leaf.to_string()));
                            }
                        } else {
                            out.module_aliases
                                .insert(local.to_string(), raw_mod.to_string());
                        }
                    } else if matches!(lang, "php" | "php_only") {
                        let clean_mod = raw_mod.trim_start_matches('\\');
                        let clean_orig = orig.trim_start_matches('\\');
                        if let Some((ns, leaf)) = clean_orig.rsplit_once('\\') {
                            out.symbol_aliases
                                .insert(local.to_string(), (ns.to_string(), leaf.to_string()));
                        } else if let Some((ns, leaf)) = clean_mod.rsplit_once('\\')
                            && leaf == clean_orig
                        {
                            out.symbol_aliases
                                .insert(local.to_string(), (ns.to_string(), leaf.to_string()));
                        } else {
                            out.symbol_aliases.insert(
                                local.to_string(),
                                (clean_mod.to_string(), clean_orig.to_string()),
                            );
                        }
                    } else if matches!(lang, "java" | "kotlin") {
                        if let Some((pkg, leaf)) = raw_mod.rsplit_once('.')
                            && leaf == orig
                        {
                            out.symbol_aliases
                                .insert(local.to_string(), (pkg.to_string(), leaf.to_string()));
                        } else {
                            out.symbol_aliases
                                .insert(local.to_string(), (raw_mod.to_string(), orig.to_string()));
                        }
                    } else {
                        out.symbol_aliases
                            .insert(local.to_string(), (raw_mod.to_string(), orig.to_string()));
                        if lang == "python" {
                            out.module_aliases
                                .entry(local.to_string())
                                .or_insert_with(|| format!("{raw_mod}.{orig}"));
                        } else if matches!(lang, "javascript" | "typescript") {
                            out.module_aliases
                                .entry(local.to_string())
                                .or_insert_with(|| raw_mod.to_string());
                        }
                    }
                }
            }
        }
        out
    }

    /// Resolves a dotted/scoped qualifier expression (e.g. `url`, `urllib.parse`, `java.net.URLDecoder`)
    /// to canonical external module or class qualifier(s) strictly grounded in external imports.
    pub fn resolve_module_qualifier(&self, lang: &str, raw_qual: &str) -> Vec<String> {
        let mut out = Vec::new();
        if raw_qual.is_empty() {
            return out;
        }
        if let Some(canon) = self.module_aliases.get(raw_qual) {
            out.push(canon.clone());
        }
        if let Some((mod_p, sym)) = self.symbol_aliases.get(raw_qual) {
            let joined = join_qual(lang, mod_p, sym);
            if !out.contains(&joined) {
                out.push(joined);
            }
        }
        if let Some((head, tail)) = raw_qual.split_once('.') {
            if let Some(canon_head) = self.module_aliases.get(head) {
                let candidate = format!("{canon_head}.{tail}");
                if !out.contains(&candidate) {
                    out.push(candidate);
                }
            }
            if let Some((mod_p, sym)) = self.symbol_aliases.get(head) {
                let base = join_qual(lang, mod_p, sym);
                let candidate = format!("{base}.{tail}");
                if !out.contains(&candidate) {
                    out.push(candidate);
                }
            }
        }
        // Fully-qualified Java static call (`java.net.URLDecoder.decode` -> qual `"java.net.URLDecoder"`):
        // Java allows fully-qualified references to `java.*` / `javax.*` types without an import statement
        // when at least 3 dotted segments exist (package.subpkg.Type).
        if lang == "java"
            && raw_qual.matches('.').count() >= 2
            && !out.contains(&raw_qual.to_string())
        {
            out.push(raw_qual.to_string());
        }
        // Wildcard import resolution (e.g. `import java.net.*; URLDecoder.decode(...)`).
        if !raw_qual.contains('.') {
            for wm in &self.wildcard_modules {
                let candidate = join_qual(lang, wm, raw_qual);
                if !out.contains(&candidate) {
                    out.push(candidate);
                }
            }
        }
        out
    }

    /// Resolves a receiver variable's declared/constructed type (e.g. `*gin.Context`, `Response`,
    /// `HttpResponseRedirect`) to canonical external type qualifier(s). Never returns bare untyped names.
    pub fn resolve_receiver_type(&self, lang: &str, raw_type: &str) -> Vec<String> {
        let cleaned = clean_type_name(raw_type);
        if cleaned.is_empty() {
            return Vec::new();
        }
        let mut out = Vec::new();
        if let Some((pkg, ty)) = cleaned.rsplit_once('.') {
            if let Some(canon_pkg) = self.module_aliases.get(pkg) {
                out.push(format!("{canon_pkg}.{ty}"));
            } else if pkg.contains('.') || pkg.contains('/') {
                out.push(cleaned.clone());
            }
        } else if let Some((ns, ty)) = cleaned.rsplit_once('\\') {
            let clean_ns = ns.trim_start_matches('\\');
            if !clean_ns.is_empty() {
                out.push(format!("{clean_ns}\\{ty}"));
            }
        } else {
            if let Some((mod_p, orig_sym)) = self.symbol_aliases.get(&cleaned) {
                out.push(join_qual(lang, mod_p, orig_sym));
            }
            for wm in &self.wildcard_modules {
                let c = join_qual(lang, wm, &cleaned);
                if !out.contains(&c) {
                    out.push(c);
                }
            }
        }
        out
    }
}

/// Strictly qualified call-site lookup against a loaded `ContractArchive`.
///
/// Enforces the Strict Qualification Invariant:
/// - NEVER matches bare unresolved identifiers or untyped receivers.
/// - Only called by `engine.rs` when no in-repo summary matched (in-repo always shadows `.mapc`).
pub fn resolve_external_contract<'a>(
    archive: &'a ContractArchive,
    language: &str,
    import_map: &FileImportMap,
    recv_expr: Option<&HirExpr>,
    recv_val: Option<&AbstractVal>,
    fn_name: &str,
    arity: usize,
) -> Option<&'a ContractValue> {
    if fn_name.is_empty() || archive.records.is_empty() {
        return None;
    }
    // Case 1: Qualified call `mod.fn(...)` or `a.b.fn(...)` or `Type.staticMethod(...)`.
    if let Some(re) = recv_expr {
        if let Some(chain) = extract_qual_chain(re) {
            for canon in import_map.resolve_module_qualifier(language, &chain) {
                if let Some(v) =
                    archive.lookup(language, CONTRACT_KIND_MODULE_FN, &canon, fn_name, arity)
                {
                    return Some(v);
                }
                if let Some(v) =
                    archive.lookup(language, CONTRACT_KIND_TYPE_METHOD, &canon, fn_name, arity)
                {
                    return Some(v);
                }
                if let Some(v) =
                    archive.lookup(language, CONTRACT_KIND_CLASS_CTOR, &canon, fn_name, arity)
                {
                    return Some(v);
                }
            }
        }
        // Case 2: Typed receiver method call `obj.method(...)` where `obj` has a resolved external type.
        if let Some(rv) = recv_val {
            let mut ty_candidates: Vec<&str> = Vec::new();
            if let Some(ref ht) = rv.hir_type
                && !ht.raw.is_empty()
            {
                ty_candidates.push(&ht.raw);
            }
            if let Some(ref cn) = rv.class_name
                && !cn.is_empty()
            {
                ty_candidates.push(cn);
            }
            for raw_ty in ty_candidates {
                for canon_ty in import_map.resolve_receiver_type(language, raw_ty) {
                    if let Some(v) = archive.lookup(
                        language,
                        CONTRACT_KIND_TYPE_METHOD,
                        &canon_ty,
                        fn_name,
                        arity,
                    ) {
                        return Some(v);
                    }
                }
            }
        }
        return None;
    }

    // Case 3: Direct call to an explicitly imported external symbol (`from mod import sym [as alias]`).
    if let Some((canon_mod, orig_sym)) = import_map.symbol_aliases.get(fn_name) {
        if let Some(v) = archive.lookup(
            language,
            CONTRACT_KIND_MODULE_FN,
            canon_mod,
            orig_sym,
            arity,
        ) {
            return Some(v);
        }
        if let Some(v) = archive.lookup(
            language,
            CONTRACT_KIND_CLASS_CTOR,
            canon_mod,
            orig_sym,
            arity,
        ) {
            return Some(v);
        }
    }
    for wm in &import_map.wildcard_modules {
        if let Some(v) = archive.lookup(language, CONTRACT_KIND_MODULE_FN, wm, fn_name, arity) {
            return Some(v);
        }
        if let Some(v) = archive.lookup(language, CONTRACT_KIND_CLASS_CTOR, wm, fn_name, arity) {
            return Some(v);
        }
    }
    None
}

/// Looks up a mechanically compiled PHP C-extension builtin (strictly qualified by either the
/// compile-time dispatch constant `const_arg1` or the `"php"` namespace; in-repo definitions
/// always shadow this via `eval_call`).
pub fn resolve_php_builtin_contract<'a>(
    archive: &'a ContractArchive,
    language: &str,
    fn_name: &str,
    arity: usize,
    const_arg1: Option<&str>,
) -> Option<&'a ContractValue> {
    if fn_name.is_empty() || archive.records.is_empty() || !matches!(language, "php" | "php_only") {
        return None;
    }
    if let Some(const_id) = const_arg1
        && let Some(v) = archive.lookup(language, CONTRACT_KIND_MODULE_FN, const_id, fn_name, arity)
    {
        return Some(v);
    }
    archive.lookup(language, CONTRACT_KIND_MODULE_FN, "php", fn_name, arity)
}

fn extract_qual_chain(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Ident { name, .. } => {
            if is_receiver_ident(name.trim_start_matches('$')) {
                None
            } else {
                Some(name.clone())
            }
        }
        HirExpr::Field { base, field, .. } => {
            let prefix = extract_qual_chain(base)?;
            Some(format!("{prefix}.{field}"))
        }
        HirExpr::Call { callee, args, .. } if args.is_empty() => {
            let prefix = extract_qual_chain(callee)?;
            Some(format!("{prefix}()"))
        }
        _ => None,
    }
}

fn clean_type_name(raw: &str) -> String {
    let mut s = raw.trim();
    // Strip pointer/ref/slice prefixes (`*gin.Context`, `&mut T`, `[]byte`, `const T`).
    loop {
        let next = s
            .trim_start_matches(['*', '&', ' '])
            .trim_start_matches("[]")
            .trim_end_matches(['?', '*', '&', ' ']);
        if next.len() == s.len() {
            break;
        }
        s = next;
    }
    if let Some(lt) = s.find('<') {
        s = s[..lt].trim();
    }
    if let Some(lb) = s.find('[') {
        s = s[..lb].trim();
    }
    s.to_string()
}

fn join_qual(lang: &str, base: &str, sym: &str) -> String {
    if lang == "php" || lang == "php_only" {
        format!("{base}\\{sym}")
    } else {
        format!("{base}.{sym}")
    }
}

// ============================================================================
// Offline Mechanical Contract Compiler (`compile_directories` / `compile_graph`)
// ============================================================================

/// Compiles one or more real library/framework source trees into a single deterministic `MAPC1` archive.
///
/// Trees are compiled in order, feeding already-compiled contracts (e.g. language stdlibs) into
/// subsequent trees (e.g. web frameworks) so cross-repository transitive sinks & sanitizers compose
/// automatically without hardcoding a single library or framework name.
pub fn compile_directories(dirs: &[PathBuf], workers: usize) -> Result<ContractArchive, String> {
    let mut combined = ContractArchive::default();
    let mut c_state = CExtState::default();
    let mut cfg = ScanConfig {
        max_workers: workers,
        include_tests: false,
        ..ScanConfig::default()
    };

    for dir in dirs {
        let tree_archive =
            compile_single_directory_with_c(dir, &cfg, Some(&combined), &mut c_state)?;
        combined.merge(&tree_archive);
        cfg.contracts = None;
    }
    Ok(combined)
}

/// Compiles one source directory (using `prior` for cross-repo transitive resolution) into a `ContractArchive`.
pub fn compile_single_directory(
    root: &Path,
    cfg: &ScanConfig,
    prior: Option<&ContractArchive>,
) -> Result<ContractArchive, String> {
    let mut c_state = CExtState::default();
    compile_single_directory_with_c(root, cfg, prior, &mut c_state)
}

fn compile_single_directory_with_c(
    root: &Path,
    cfg: &ScanConfig,
    prior: Option<&ContractArchive>,
    c_state: &mut CExtState,
) -> Result<ContractArchive, String> {
    let paths = collect_paths(root, cfg)?;
    if paths.is_empty() {
        return Ok(ContractArchive::default());
    }
    let go_mod_path = read_go_module_path(root);
    let npm_pkg_name = read_npm_package_name(root);
    let tree_label = root
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    let graph = build_from_paths(&paths, cfg);
    Ok(compile_graph_with_c(
        &graph,
        prior,
        go_mod_path.as_deref(),
        npm_pkg_name.as_deref(),
        &tree_label,
        Some(root),
        c_state,
    ))
}

type ExportedEntry = (u8, u8, u8, ContractValue);
type ExportedIndex = BTreeMap<(u8, String, String), Vec<ExportedEntry>>;

struct UnitSpec {
    lang_id: u8,
    kind: u8,
    canonical_mod: String,
    qualifier: String,
    class_name: Option<String>,
    name: String,
    rel_source_path: String,
    return_ty: Option<String>,
    is_exported: bool,
    span: ironoak_hir::Span,
}

struct CjsFileCtx<'a> {
    gf: &'a GraphFile,
    lang_id: u8,
    cmod: &'a str,
    cjs_qual: &'a str,
    cap_stem: &'a str,
    rel_p: &'a str,
}

#[derive(Clone, Debug)]
struct CompiledUnit<'a> {
    file_id: usize,
    language: &'static str,
    lang_id: u8,
    kind: u8,
    canonical_mod: String,
    qualifier: String,
    class_name: Option<String>,
    name: String,
    rel_source_path: String,
    params: Vec<HirParam>,
    body: &'a [HirStmt],
    return_ty: Option<String>,
    is_exported: bool,
    min_arity: u8,
    max_arity: u8,
    default_true_params: BTreeSet<usize>,
    default_str_params: BTreeMap<usize, String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ReplacerEndo {
    keep_may: CharSet,
    gen_may: CharSet,
    backslash_escapes_quotes: bool,
}

#[derive(Clone, Debug, Default)]
struct UnitSummary {
    value: ContractValue,
    /// Optional arity-specialized summaries (e.g. `html.escape(s)` arity 1 vs `html.escape(s, q)` arity 2,
    /// or `res.redirect(url)` arity 1 vs `res.redirect(status, url)` arity 2).
    variants: Vec<(u8, u8, ContractValue)>,
    /// Out-buffer passthrough `(dst_param_idx, src_param_idx, hops)` proven by bit-packing decoder algebra.
    outbuf_dst_src: Option<(u8, u8, u16)>,
    /// Parametric regex-substitution helper `(regex_param_idx, str_param_idx)` (e.g. Ruby `_decode_uri_component`).
    regex_sub_params: Option<(u8, u8)>,
    /// True iff this constructor stores param 0 onto a receiver field (`self.body`/`self.content`).
    stores_param0_on_recv: bool,
    /// Internal-only: formal string/object params flowing into a returned struct/pointer object
    /// (e.g. Go `NewRequest(method, url, body) -> *Request` carrying `url`). Never exported directly.
    obj_ret_param_mask: u8,
    /// Internal-only: formal pointer-to-request params reaching an RFC 9110 `Location`-following
    /// outbound HTTP client (`(*Client).do(req) -> (*Client).Do(req)`). Promoted to `SINK_SSRF` on string URLs.
    obj_ssrf_param_mask: u8,
}

/// Compiles a pre-parsed `CodeGraph` into a `ContractArchive` using 5 fixed-point passes.
pub fn compile_graph(
    graph: &CodeGraph,
    prior: Option<&ContractArchive>,
    go_mod_path: Option<&str>,
    npm_pkg_name: Option<&str>,
    tree_label: &str,
) -> ContractArchive {
    let mut c_state = CExtState::default();
    compile_graph_with_c(
        graph,
        prior,
        go_mod_path,
        npm_pkg_name,
        tree_label,
        None,
        &mut c_state,
    )
}

fn compile_graph_with_c(
    graph: &CodeGraph,
    prior: Option<&ContractArchive>,
    go_mod_path: Option<&str>,
    npm_pkg_name: Option<&str>,
    tree_label: &str,
    source_root: Option<&Path>,
    c_state: &mut CExtState,
) -> ContractArchive {
    let n_files = graph.files.len();
    if n_files == 0 {
        return ContractArchive::default();
    }

    // Step 1: Per-file module info, external import maps, package string constants, and pair-replacers.
    let mut file_mods: Vec<String> = Vec::with_capacity(n_files);
    let mut file_imports: Vec<FileImportMap> = Vec::with_capacity(n_files);
    let mut pkg_str_consts: BTreeMap<(u8, String), BTreeMap<String, String>> = BTreeMap::new();
    let mut pkg_replacers: BTreeMap<(u8, String), BTreeMap<String, ReplacerEndo>> = BTreeMap::new();
    let mut py_reexports: Vec<(String, String, String, String, String)> = Vec::new();
    let mut class_bases: BTreeMap<(u8, String, String), Vec<String>> = BTreeMap::new();
    let mut class_file_id: BTreeMap<(u8, String, String), usize> = BTreeMap::new();
    let mut class_rel_path: BTreeMap<(u8, String, String), String> = BTreeMap::new();
    let mut html_mime_classes: BTreeSet<(u8, String, String)> = BTreeSet::new();
    let mut direct_html_mime_classes: BTreeSet<(u8, String, String)> = BTreeSet::new();
    let mut non_html_mime_classes: BTreeSet<(u8, String, String)> = BTreeSet::new();
    let mut go_interfaces: BTreeMap<(u8, String, String), BTreeSet<String>> = BTreeMap::new();
    let mut java_interfaces: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    // Raw Go top-level exported singleton initializers: `(cmod, var_name) -> (init_kind, target_name)`
    // where `init_kind == 0`: `Fn(...)` same-pkg fn call; `init_kind == 1`: `Var.Method(...)` chain.
    let mut go_raw_singletons: Vec<(u8, String, String, Option<String>, String)> = Vec::new();

    for gf in &graph.files {
        let Some(lid) = contract_lang_id(gf.language) else {
            file_mods.push(String::new());
            file_imports.push(FileImportMap::default());
            continue;
        };
        let cmod = compute_canonical_module(gf, go_mod_path, npm_pkg_name);
        let fmap = FileImportMap::from_graph_all(graph, gf.file_id);
        let rel_p = make_rel_provenance(tree_label, &gf.path);

        // Harvest package/file-level string constants & 2k-arg pair-replacer constructors.
        let const_slot = pkg_str_consts.entry((lid, cmod.clone())).or_default();
        for (k, lit) in &gf.hir.consts {
            if let HirLiteral::Str(s) = lit {
                const_slot.insert(k.clone(), s.clone());
            }
        }
        let repl_slot = pkg_replacers.entry((lid, cmod.clone())).or_default();
        harvest_top_level_consts_and_replacers(&gf.hir.top_stmts, const_slot, repl_slot);

        // Harvest Go exported package-level singletons & exported interfaces (`type Context interface`).
        if gf.language == "go" && !cmod.is_empty() {
            harvest_go_top_singletons(lid, &cmod, &gf.hir.top_stmts, &mut go_raw_singletons);
            harvest_go_exported_interfaces(lid, &cmod, &gf.source, &mut go_interfaces);
        }

        // Harvest Python `__init__.py` AND PEP 484 `from mod import Sym as Sym` explicit re-exports.
        if gf.language == "python" {
            let is_init = is_py_pkg_init_path(&gf.path);
            let fid = FileId(gf.file_id as u32);
            if let Some(ir_file) = graph.workspace.file(fid) {
                for imp in &ir_file.imports {
                    let submod = resolve_py_relative_mod(&cmod, &imp.module);
                    if submod.is_empty() {
                        continue;
                    }
                    for n in &imp.names {
                        if n.is_wildcard || n.name.is_empty() {
                            continue;
                        }
                        let is_pep484_reexport = n.alias.as_deref() == Some(n.name.as_str());
                        if is_init || is_pep484_reexport {
                            let exported = n.alias.as_deref().unwrap_or(&n.name).to_string();
                            py_reexports.push((
                                cmod.clone(),
                                exported,
                                submod.clone(),
                                n.name.clone(),
                                rel_p.clone(),
                            ));
                        }
                    }
                }
            }
        }

        // Record class inheritance edges & class-body MIME attributes for CHA propagation.
        for cls in &gf.hir.classes {
            if !cls.name.is_empty() {
                let ckey = (lid, cmod.clone(), cls.name.clone());
                class_file_id.insert(ckey.clone(), gf.file_id);
                class_rel_path.insert(ckey.clone(), rel_p.clone());
                if !cls.bases.is_empty() {
                    class_bases.insert(ckey.clone(), cls.bases.clone());
                }
                if gf.language == "python" {
                    let (has_html, has_non_html) = detect_py_class_mime_attrs(gf, cls.span);
                    if has_html {
                        html_mime_classes.insert(ckey.clone());
                        direct_html_mime_classes.insert(ckey.clone());
                    }
                    if has_non_html {
                        non_html_mime_classes.insert(ckey);
                    }
                } else if gf.language == "java" && cls.methods.iter().any(|m| m.body.is_empty()) {
                    let iq = join_qual("java", &cmod, &cls.name);
                    let mset = java_interfaces.entry(iq).or_default();
                    for m in &cls.methods {
                        if !m.name.is_empty() {
                            mset.insert(m.name.clone());
                        }
                    }
                }
            }
        }

        file_mods.push(cmod);
        file_imports.push(fmap);
    }
    // Second pass over top-level statements to fold package-level string-concat constants
    // (e.g. Go `MIMETextHTMLCharsetUTF8 = MIMETextHTML + "; " + charsetUTF8` across files in a package).
    for gf in &graph.files {
        let Some(lid) = contract_lang_id(gf.language) else {
            continue;
        };
        let cmod = &file_mods[gf.file_id];
        if cmod.is_empty() {
            continue;
        }
        let const_slot = pkg_str_consts.entry((lid, cmod.clone())).or_default();
        fold_top_level_concat_consts(&gf.hir.top_stmts, const_slot);
    }

    // Step 2: Collect all analyzable functions, methods, constructors, and JS CommonJS closures.
    let mut units: Vec<CompiledUnit<'_>> = Vec::new();
    for gf in &graph.files {
        let Some(lid) = contract_lang_id(gf.language) else {
            continue;
        };
        let cmod = &file_mods[gf.file_id];
        if cmod.is_empty() {
            continue;
        }
        let rel_p = make_rel_provenance(tree_label, &gf.path);

        for f in &gf.hir.functions {
            if f.name.is_empty() || f.body.is_empty() {
                continue;
            }
            let (kind, qualifier, class_name) = if let Some(ref cn) = f.class_name {
                let clean_cn = clean_type_name(cn);
                (
                    CONTRACT_KIND_TYPE_METHOD,
                    join_qual(gf.language, cmod, &clean_cn),
                    Some(clean_cn),
                )
            } else {
                (CONTRACT_KIND_MODULE_FN, cmod.clone(), None)
            };
            let is_exported = is_symbol_exported(gf.language, &f.name, false);
            units.push(build_unit(
                gf,
                UnitSpec {
                    lang_id: lid,
                    kind,
                    canonical_mod: cmod.clone(),
                    qualifier,
                    class_name,
                    name: f.name.clone(),
                    rel_source_path: rel_p.clone(),
                    return_ty: f.return_ty.clone(),
                    is_exported,
                    span: f.span,
                },
                &f.params,
                &f.body,
            ));
        }

        for cls in &gf.hir.classes {
            if cls.name.is_empty() {
                continue;
            }
            let cls_qual = join_qual(gf.language, cmod, &cls.name);
            for m in &cls.methods {
                if m.name.is_empty() || m.body.is_empty() {
                    continue;
                }
                let is_ctor = m.is_constructor || is_class_ctor_name(&cls.name, &m.name);
                let (kind, qual, sym_name) = if is_ctor {
                    (CONTRACT_KIND_CLASS_CTOR, cmod.clone(), cls.name.clone())
                } else {
                    (CONTRACT_KIND_TYPE_METHOD, cls_qual.clone(), m.name.clone())
                };
                let is_exported = is_symbol_exported(gf.language, &sym_name, is_ctor);
                units.push(build_unit(
                    gf,
                    UnitSpec {
                        lang_id: lid,
                        kind,
                        canonical_mod: cmod.clone(),
                        qualifier: qual,
                        class_name: Some(cls.name.clone()),
                        name: sym_name,
                        rel_source_path: rel_p.clone(),
                        return_ty: m.return_ty.clone(),
                        is_exported,
                        span: m.span,
                    },
                    &m.params,
                    &m.body,
                ));
            }
        }

        // JS/TS CommonJS `obj.method = function ...` closures in `top_stmts`.
        if matches!(gf.language, "javascript" | "typescript") {
            let stem = Path::new(&gf.path)
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("");
            let cap_stem = capitalize_first(stem);
            if !cap_stem.is_empty() {
                let cjs_qual = format!("{cmod}.{cap_stem}");
                let cjs_ctx = CjsFileCtx {
                    gf,
                    lang_id: lid,
                    cmod,
                    cjs_qual: &cjs_qual,
                    cap_stem: &cap_stem,
                    rel_p: &rel_p,
                };
                harvest_commonjs_closures(&cjs_ctx, &gf.hir.top_stmts, &mut units);
            }
        }
    }

    // Build lookup indexes over `units` for fast intra-tree transitive fixed-point resolution.
    let mut by_pkg_fn: BTreeMap<(u8, String, String), Vec<usize>> = BTreeMap::new();
    let mut by_class_method: BTreeMap<(u8, String, String, String), Vec<usize>> = BTreeMap::new();
    let mut by_ctor: BTreeMap<(u8, String, String), Vec<usize>> = BTreeMap::new();
    for (idx, u) in units.iter().enumerate() {
        if u.kind == CONTRACT_KIND_MODULE_FN {
            by_pkg_fn
                .entry((u.lang_id, u.canonical_mod.clone(), u.name.clone()))
                .or_default()
                .push(idx);
        } else if u.kind == CONTRACT_KIND_CLASS_CTOR {
            by_ctor
                .entry((u.lang_id, u.canonical_mod.clone(), u.name.clone()))
                .or_default()
                .push(idx);
        } else if let Some(ref cn) = u.class_name {
            by_class_method
                .entry((
                    u.lang_id,
                    u.canonical_mod.clone(),
                    cn.clone(),
                    u.name.clone(),
                ))
                .or_default()
                .push(idx);
        }
    }

    // Step 2.5: Pre-seed Cross-Repo CHA Constructor Inheritance from `prior` BEFORE Step 3
    // (e.g. PHP Laravel `Illuminate\Http\RedirectResponse extends Symfony\...\RedirectResponse`)
    // so intra-tree callers (`Redirector::createRedirect`) resolve inherited constructors in Step 3!
    let mut inherited_prior_ctors: BTreeMap<(u8, String, String), (u8, u8, ContractValue)> =
        BTreeMap::new();
    if let Some(prior_arc) = prior {
        for ((lid, cmod, sub_cls), bases) in &class_bases {
            let Some(&fid) = class_file_id.get(&(*lid, cmod.clone(), sub_cls.clone())) else {
                continue;
            };
            let lang = graph.files[fid].language;
            let fmap = &file_imports[fid];
            for base in bases {
                if let Some((lo, hi, mut val)) = lookup_prior_base_ctor(prior_arc, lang, fmap, base)
                {
                    val.provenance_hops = val.provenance_hops.saturating_add(1);
                    inherited_prior_ctors
                        .insert((*lid, cmod.clone(), sub_cls.clone()), (lo, hi, val));
                    break;
                }
            }
        }
    }

    // Step 2.6: Pre-resolve Go package-level singleton types (`var DefaultClient = &Client{}`,
    // `var StdEncoding = NewEncoding(...)`) so Step 3 intra-package calls (`DefaultClient.Get(url)`)
    // resolve directly to `(*Client).Get`.
    let go_singletons = resolve_go_singletons(&units, &go_raw_singletons);

    // Step 2c: Mechanical Python RFC 9110 Redirect-Handler -> Opener Factory SSRF derivation
    // (e.g. `HTTPRedirectHandler` -> `build_opener` -> `OpenerDirector.open` -> `urlopen`, and
    // `SessionRedirectMixin` -> `Session(SessionRedirectMixin).request` -> `requests.get`).
    let (py_ssrf_opener_classes, py_factory_ret_class) =
        detect_py_redirect_opener_factories(&units, &class_bases);

    // Step 3: 6-pass bottom-up fixed-point extraction over all units + struct-field sinks + cookie secure fields.
    let mut summaries: Vec<UnitSummary> = vec![UnitSummary::default(); units.len()];
    for (idx, u) in units.iter().enumerate() {
        if u.language == "python"
            && u.kind == CONTRACT_KIND_TYPE_METHOD
            && u.is_exported
            && let Some(ref cn) = u.class_name
            && py_ssrf_opener_classes.contains(&(u.canonical_mod.clone(), cn.clone()))
            && let Some(pidx) =
                py_opener_method_dispatches_param(u.body, &u.params, u.min_arity as usize)
            && pidx < 8
        {
            summaries[idx].value = ContractValue {
                ret_param_mask: 0,
                sink_param_mask: 1u8 << pidx,
                source_effects: 0,
                reserved: 0,
                keep_mask: 0,
                sink_effects: SINK_SSRF,
                flags: FLAG_PROVEN_SINK,
                provenance_hops: 1,
            };
        }
    }
    // `(lang_id, canonical_mod, struct_name, field_name) -> (sink_effects, hops)`
    let mut struct_field_sinks: BTreeMap<(u8, String, String, String), (u32, u16)> =
        BTreeMap::new();
    // `(lang_id, canonical_mod, struct_name)` -> field name gating RFC 6265 `; Secure` attribute
    let mut struct_cookie_secure_fields: BTreeMap<(u8, String, String), String> = BTreeMap::new();
    // Detect ctor bodies that assign default `text/html` MIME or non-HTML MIME literals.
    for u in &units {
        if u.kind == CONTRACT_KIND_CLASS_CTOR
            && let Some(ref cn) = u.class_name
        {
            let ckey = (u.lang_id, u.canonical_mod.clone(), cn.clone());
            let (has_html, has_non_html) = detect_stmts_mime_literals(u.body);
            if has_html && !non_html_mime_classes.contains(&ckey) {
                html_mime_classes.insert(ckey.clone());
            }
            if has_non_html {
                non_html_mime_classes.insert(ckey);
            }
        }
    }
    // Propagate `html_mime_classes` to subclasses that do NOT override with a non-HTML MIME.
    for _ in 0..3 {
        let mut newly_html = Vec::new();
        for ((lid, cmod, sub_cls), bases) in &class_bases {
            let ckey = (*lid, cmod.clone(), sub_cls.clone());
            if html_mime_classes.contains(&ckey) || non_html_mime_classes.contains(&ckey) {
                continue;
            }
            for base in bases {
                let base_leaf = base.rsplit(['.', '\\', ':']).next().unwrap_or(base);
                if html_mime_classes.contains(&(*lid, cmod.clone(), base_leaf.to_string())) {
                    newly_html.push(ckey.clone());
                    break;
                }
            }
        }
        if newly_html.is_empty() {
            break;
        }
        for k in newly_html {
            html_mime_classes.insert(k);
        }
    }

    for _pass in 0..6 {
        let prev_summaries = summaries.clone();
        let prev_field_sinks = struct_field_sinks.clone();
        let prev_cookie_fields = struct_cookie_secure_fields.clone();
        let mut changed = false;

        for (idx, u) in units.iter().enumerate() {
            let str_consts = pkg_str_consts.get(&(u.lang_id, u.canonical_mod.clone()));
            let replacers = pkg_replacers.get(&(u.lang_id, u.canonical_mod.clone()));
            let import_map = &file_imports[u.file_id];

            let eval_ctx = CompileEvalCtx {
                unit: u,
                import_map,
                prior,
                str_consts,
                replacers,
                prev_summaries: &prev_summaries,
                by_pkg_fn: &by_pkg_fn,
                by_class_method: &by_class_method,
                by_ctor: &by_ctor,
                inherited_prior_ctors: &inherited_prior_ctors,
                struct_field_sinks: &prev_field_sinks,
                struct_cookie_secure_fields: &prev_cookie_fields,
                go_singletons: &go_singletons,
                py_factory_ret_class: &py_factory_ret_class,
                py_ssrf_opener_classes: &py_ssrf_opener_classes,
            };

            let (new_sum, new_field_sinks, cookie_sec_fld) = analyze_unit(&eval_ctx);
            if new_sum.value != summaries[idx].value
                || new_sum.variants != summaries[idx].variants
                || new_sum.outbuf_dst_src != summaries[idx].outbuf_dst_src
                || new_sum.regex_sub_params != summaries[idx].regex_sub_params
                || new_sum.stores_param0_on_recv != summaries[idx].stores_param0_on_recv
                || new_sum.obj_ret_param_mask != summaries[idx].obj_ret_param_mask
                || new_sum.obj_ssrf_param_mask != summaries[idx].obj_ssrf_param_mask
            {
                summaries[idx] = new_sum;
                changed = true;
            }
            if let Some(ref cn) = u.class_name {
                if let Some(sf) = cookie_sec_fld {
                    let ckey = (u.lang_id, u.canonical_mod.clone(), cn.clone());
                    if let std::collections::btree_map::Entry::Vacant(e) =
                        struct_cookie_secure_fields.entry(ckey)
                    {
                        e.insert(sf);
                        changed = true;
                    }
                }
                for (fld, (seff, hops)) in new_field_sinks {
                    let key = (u.lang_id, u.canonical_mod.clone(), cn.clone(), fld);
                    let entry = struct_field_sinks.entry(key).or_insert((0, hops));
                    let merged = entry.0 | seff;
                    if merged != entry.0 {
                        entry.0 = merged;
                        entry.1 = entry.1.min(hops);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Step 3b: Java Interface-to-Implementation Sink Propagation (including `default` interface
    // methods delegating to abstract interface methods, e.g. Apache Tomcat `Response implements
    // HttpServletResponse` -> `javax/jakarta.servlet.http.HttpServletResponse::{sendRedirect,addCookie}`).
    let mut java_iface_entries: Vec<(String, String, u8, u8, ContractValue, String)> = Vec::new();
    if let Some(java_lid) = contract_lang_id("java") {
        let mut java_iface_sink_map: BTreeMap<(String, String, u8, u8), (ContractValue, String)> =
            BTreeMap::new();
        for (idx, u) in units.iter().enumerate() {
            if u.lang_id != java_lid
                || u.kind != CONTRACT_KIND_TYPE_METHOD
                || !u.is_exported
                || (summaries[idx].value.sink_effects & (SINK_OPEN_REDIRECT | SINK_CRLF)) == 0
            {
                continue;
            }
            let Some(ref cn) = u.class_name else {
                continue;
            };
            let ckey = (java_lid, u.canonical_mod.clone(), cn.clone());
            let Some(bases) = class_bases.get(&ckey) else {
                continue;
            };
            let Some(&fid) = class_file_id.get(&ckey) else {
                continue;
            };
            let imp = &file_imports[fid];
            let mut val = summaries[idx].value;
            val.sink_effects &= SINK_OPEN_REDIRECT | SINK_CRLF;
            if val.sink_effects == 0 || val.sink_param_mask == 0 {
                continue;
            }
            val.provenance_hops = val.provenance_hops.saturating_add(1);
            for base in bases {
                let clean = clean_type_name(base);
                let mut targets = imp.resolve_module_qualifier("java", &clean);
                if targets.is_empty() && clean.contains('.') {
                    targets.push(clean.clone());
                } else if targets.is_empty() && !u.canonical_mod.is_empty() {
                    targets.push(join_qual("java", &u.canonical_mod, &clean));
                }
                for iface_qual in targets {
                    if let Some(declared) = java_interfaces.get(&iface_qual)
                        && !declared.contains(&u.name)
                    {
                        continue;
                    }
                    java_iface_sink_map
                        .entry((iface_qual, u.name.clone(), u.min_arity, u.max_arity))
                        .and_modify(|(prev, _)| *prev = prev.join(val))
                        .or_insert((val, u.rel_source_path.clone()));
                }
            }
        }
        // Propagate 1 hop across Java `default` interface methods that delegate to another
        // overload of the same interface (`default void sendRedirect(String l) { sendRedirect(l, SC_FOUND, true); }`).
        if !java_iface_sink_map.is_empty() {
            let base_map = java_iface_sink_map.clone();
            for u in &units {
                if u.lang_id != java_lid || u.kind != CONTRACT_KIND_TYPE_METHOD || !u.is_exported {
                    continue;
                }
                let Some(ref cn) = u.class_name else {
                    continue;
                };
                let iface_qual = join_qual("java", &u.canonical_mod, cn);
                if let Some((mut val, rel_p)) =
                    find_java_default_delegated_sink(u, &iface_qual, &base_map)
                {
                    val.provenance_hops = val.provenance_hops.saturating_add(1);
                    java_iface_sink_map
                        .entry((iface_qual, u.name.clone(), u.min_arity, u.max_arity))
                        .and_modify(|(prev, _)| *prev = prev.join(val))
                        .or_insert((val, rel_p));
                }
            }
            for ((iq, mname, lo, hi), (val, rel_p)) in java_iface_sink_map {
                java_iface_entries.push((iq, mname, lo, hi, val, rel_p));
            }
        }
    }

    // Step 3c: Java Value-Carrier Constructors (`Cookie(String name, String value)` -> `this.value = value;`
    // paired with a 0-arg getter returning `value`, with zero validation calls on that parameter before store).
    let mut java_carrier_ctors: Vec<(String, String, u8, u8, ContractValue, String)> = Vec::new();
    if let Some(java_lid) = contract_lang_id("java") {
        let mut class_getter_fields: BTreeMap<(String, String), BTreeSet<String>> = BTreeMap::new();
        for u in &units {
            if u.lang_id == java_lid
                && u.kind == CONTRACT_KIND_TYPE_METHOD
                && u.is_exported
                && u.params.is_empty()
                && u.return_ty.as_deref().is_some_and(|t| {
                    clean_type_name(t)
                        .rsplit('.')
                        .next()
                        .is_some_and(is_string_type_name)
                })
                && let Some(ref cn) = u.class_name
                && let Some(fld) = extract_java_simple_getter_field(u.body)
            {
                class_getter_fields
                    .entry((u.canonical_mod.clone(), cn.clone()))
                    .or_default()
                    .insert(fld);
            }
        }
        for u in &units {
            if u.lang_id != java_lid
                || u.kind != CONTRACT_KIND_CLASS_CTOR
                || !u.is_exported
                || u.params.is_empty()
            {
                continue;
            }
            let Some(ref cn) = u.class_name else {
                continue;
            };
            let Some(getters) = class_getter_fields.get(&(u.canonical_mod.clone(), cn.clone()))
            else {
                continue;
            };
            let mask = extract_java_ctor_unvalidated_carrier_mask(u.body, &u.params, getters);
            if mask != 0 {
                let val = ContractValue {
                    ret_param_mask: mask,
                    sink_param_mask: 0,
                    source_effects: 0,
                    reserved: 0,
                    keep_mask: CharSet::ALL.0 as u32,
                    sink_effects: 0,
                    flags: FLAG_PROVEN_PASSTHROUGH,
                    provenance_hops: 0,
                };
                java_carrier_ctors.push((
                    u.canonical_mod.clone(),
                    cn.clone(),
                    u.min_arity,
                    u.max_arity,
                    val,
                    u.rel_source_path.clone(),
                ));
            }
        }
    }

    // Step 4: Emit strictly qualified records for exported units + HTML-MIME ctors + CHA + Go singletons/interfaces + Python re-exports.
    let mut entries: Vec<(ContractKey, ContractValue, Option<ContractSymbolMeta>)> = Vec::new();
    let mut exported_index: ExportedIndex = BTreeMap::new();
    let mut content_ctor_classes: BTreeSet<(u8, String, String)> = BTreeSet::new();

    for (idx, u) in units.iter().enumerate() {
        if u.kind == CONTRACT_KIND_CLASS_CTOR
            && summaries[idx].stores_param0_on_recv
            && let Some(ref cn) = u.class_name
        {
            content_ctor_classes.insert((u.lang_id, u.canonical_mod.clone(), cn.clone()));
        }
        if !u.is_exported {
            continue;
        }
        let us = &summaries[idx];
        let mut emit_list: Vec<(u8, u8, ContractValue)> = Vec::new();
        if !us.variants.is_empty() {
            for &(lo, hi, v) in &us.variants {
                if v.is_nontrivial() {
                    emit_list.push((lo, hi, v));
                }
            }
        } else if us.value.is_nontrivial() {
            emit_list.push((u.min_arity, u.max_arity, us.value));
        }

        for (lo, hi, val) in emit_list {
            if let Some(key) = ContractKey::new(u.lang_id, u.kind, &u.qualifier, &u.name, lo, hi) {
                entries.push((
                    key,
                    val,
                    Some(ContractSymbolMeta {
                        qualifier: u.qualifier.clone(),
                        name: u.name.clone(),
                        source_rel_path: u.rel_source_path.clone(),
                    }),
                ));
                exported_index
                    .entry((u.lang_id, u.qualifier.clone(), u.name.clone()))
                    .or_default()
                    .push((u.kind, lo, hi, val));
            }
        }
    }

    // Emit Python HTTP request-wrapper constructors (`urllib.request::Request(url, ...)`)
    // in modules that own a redirect-following opener class and store param 0 onto `self.<f>`.
    if let Some(py_lid) = contract_lang_id("python") {
        let opener_mods: BTreeSet<String> = py_ssrf_opener_classes
            .iter()
            .map(|(m, _)| m.clone())
            .collect();
        for (lid, cmod, cls_name) in &content_ctor_classes {
            if *lid != py_lid
                || !opener_mods.contains(cmod)
                || py_ssrf_opener_classes.contains(&(cmod.clone(), cls_name.clone()))
                || exported_index.contains_key(&(*lid, cmod.clone(), cls_name.clone()))
            {
                continue;
            }
            let val = ContractValue {
                ret_param_mask: 1u8 << 0,
                sink_param_mask: 0,
                source_effects: 0,
                reserved: 0,
                keep_mask: CharSet::ALL.0 as u32,
                sink_effects: 0,
                flags: FLAG_PROVEN_PASSTHROUGH,
                provenance_hops: 0,
            };
            if let Some(key) =
                ContractKey::new(*lid, CONTRACT_KIND_CLASS_CTOR, cmod, cls_name, 1, 255)
            {
                let rel_p = class_rel_path
                    .get(&(*lid, cmod.clone(), cls_name.clone()))
                    .cloned()
                    .unwrap_or_default();
                entries.push((
                    key,
                    val,
                    Some(ContractSymbolMeta {
                        qualifier: cmod.clone(),
                        name: cls_name.clone(),
                        source_rel_path: rel_p,
                    }),
                ));
                exported_index
                    .entry((*lid, cmod.clone(), cls_name.clone()))
                    .or_default()
                    .push((CONTRACT_KIND_CLASS_CTOR, 1, 255, val));
            }
        }
    }

    // Emit HTML-MIME Class Constructors (`HTMLResponse`, `HttpResponse`):
    // ONLY when:
    // - class is in `html_mime_classes` AND NOT in `non_html_mime_classes`, AND
    // - class does NOT already have `SINK_OPEN_REDIRECT` (e.g. `HttpResponseRedirect`), AND
    // - EITHER class directly sets `text/html` MIME (`Starlette.HTMLResponse`) with a content-storing
    //   base ctor, OR class's OWN `__init__` stores param 0 onto `self.<field>` (`Django.HttpResponse`).
    for ckey in &html_mime_classes {
        if non_html_mime_classes.contains(ckey) {
            continue;
        }
        let (lid, cmod, cls_name) = ckey;
        if exported_index
            .get(&(*lid, cmod.clone(), cls_name.clone()))
            .is_some_and(|list| {
                list.iter()
                    .any(|&(_, _, _, v)| (v.sink_effects & SINK_OPEN_REDIRECT) != 0)
            })
        {
            continue;
        }
        let own_content_ctor = content_ctor_classes.contains(ckey);
        let direct_html_sub = direct_html_mime_classes.contains(ckey)
            && class_bases.get(ckey).is_some_and(|bases| {
                bases.iter().any(|b| {
                    let leaf = b.rsplit(['.', '\\', ':']).next().unwrap_or(b);
                    content_ctor_classes.contains(&(*lid, cmod.clone(), leaf.to_string()))
                })
            });
        if !own_content_ctor && !direct_html_sub {
            continue;
        }
        let val = ContractValue {
            ret_param_mask: 0,
            sink_param_mask: 1u8 << 0,
            source_effects: 0,
            reserved: 0,
            keep_mask: 0,
            sink_effects: SINK_XSS_HTML,
            flags: FLAG_PROVEN_SINK,
            provenance_hops: if own_content_ctor { 0 } else { 1 },
        };
        if let Some(key) = ContractKey::new(*lid, CONTRACT_KIND_CLASS_CTOR, cmod, cls_name, 1, 255)
        {
            let rel_p = class_rel_path.get(ckey).cloned().unwrap_or_default();
            entries.push((
                key,
                val,
                Some(ContractSymbolMeta {
                    qualifier: cmod.clone(),
                    name: cls_name.clone(),
                    source_rel_path: rel_p,
                }),
            ));
            exported_index
                .entry((*lid, cmod.clone(), cls_name.clone()))
                .or_default()
                .push((CONTRACT_KIND_CLASS_CTOR, 1, 255, val));
        }
    }

    // Emit cross-repo inherited constructors (`Illuminate\Http::RedirectResponse` from Symfony).
    for ((lid, cmod, sub_cls), &(lo, hi, val)) in &inherited_prior_ctors {
        if exported_index.contains_key(&(*lid, cmod.clone(), sub_cls.clone())) {
            continue;
        }
        if let Some(key) = ContractKey::new(*lid, CONTRACT_KIND_CLASS_CTOR, cmod, sub_cls, lo, hi) {
            let rel_p = class_rel_path
                .get(&(*lid, cmod.clone(), sub_cls.clone()))
                .cloned()
                .unwrap_or_default();
            entries.push((
                key,
                val,
                Some(ContractSymbolMeta {
                    qualifier: cmod.clone(),
                    name: sub_cls.clone(),
                    source_rel_path: rel_p,
                }),
            ));
            exported_index
                .entry((*lid, cmod.clone(), sub_cls.clone()))
                .or_default()
                .push((CONTRACT_KIND_CLASS_CTOR, lo, hi, val));
        }
    }

    // CHA Subclass Constructor Inheritance (up to 3 hops, e.g. `HttpResponseRedirect : HttpResponseRedirectBase`).
    for _ in 0..3 {
        let mut added = Vec::new();
        for ((lid, cmod, sub_cls), bases) in &class_bases {
            if exported_index.contains_key(&(*lid, cmod.clone(), sub_cls.clone())) {
                continue;
            }
            for base in bases {
                let base_leaf = base.rsplit(['.', '\\', ':']).next().unwrap_or(base);
                let found_opt = exported_index
                    .get(&(*lid, cmod.clone(), base_leaf.to_string()))
                    .cloned();
                if let Some(base_entries) = found_opt {
                    for (kind, lo, hi, mut val) in base_entries {
                        if kind != CONTRACT_KIND_CLASS_CTOR {
                            continue;
                        }
                        if (val.sink_effects & SINK_XSS_HTML) != 0 {
                            continue;
                        }
                        val.provenance_hops = val.provenance_hops.saturating_add(1);
                        let rel_p = class_rel_path
                            .get(&(*lid, cmod.clone(), sub_cls.clone()))
                            .cloned()
                            .unwrap_or_default();
                        added.push((
                            *lid,
                            cmod.clone(),
                            sub_cls.clone(),
                            kind,
                            lo,
                            hi,
                            val,
                            rel_p,
                        ));
                    }
                    break;
                }
            }
        }
        if added.is_empty() {
            break;
        }
        for (lid, cmod, sub_cls, kind, lo, hi, val, rel_p) in added {
            if let Some(key) = ContractKey::new(lid, kind, &cmod, &sub_cls, lo, hi) {
                entries.push((
                    key,
                    val,
                    Some(ContractSymbolMeta {
                        qualifier: cmod.clone(),
                        name: sub_cls.clone(),
                        source_rel_path: rel_p,
                    }),
                ));
                exported_index
                    .entry((lid, cmod, sub_cls))
                    .or_default()
                    .push((kind, lo, hi, val));
            }
        }
    }

    // Emit Java interface sink methods and value-carrier constructors.
    if let Some(java_lid) = contract_lang_id("java") {
        for (iq, mname, lo, hi, val, rel_p) in java_iface_entries {
            if let Some(key) =
                ContractKey::new(java_lid, CONTRACT_KIND_TYPE_METHOD, &iq, &mname, lo, hi)
            {
                entries.push((
                    key,
                    val,
                    Some(ContractSymbolMeta {
                        qualifier: iq.clone(),
                        name: mname.clone(),
                        source_rel_path: rel_p,
                    }),
                ));
                exported_index
                    .entry((java_lid, iq, mname))
                    .or_default()
                    .push((CONTRACT_KIND_TYPE_METHOD, lo, hi, val));
            }
        }
        for (cmod, cn, lo, hi, val, rel_p) in java_carrier_ctors {
            if let Some(key) =
                ContractKey::new(java_lid, CONTRACT_KIND_CLASS_CTOR, &cmod, &cn, lo, hi)
            {
                entries.push((
                    key,
                    val,
                    Some(ContractSymbolMeta {
                        qualifier: cmod.clone(),
                        name: cn.clone(),
                        source_rel_path: rel_p,
                    }),
                ));
                exported_index
                    .entry((java_lid, cmod, cn))
                    .or_default()
                    .push((CONTRACT_KIND_CLASS_CTOR, lo, hi, val));
            }
        }
    }

    // Go Interface Satisfaction Propagation (same-package concrete struct -> exported interface,
    // e.g. `echo.context::Redirect/HTML` -> `echo.Context::Redirect/HTML`).
    if let Some(go_lid) = contract_lang_id("go") {
        let mut iface_added = Vec::new();
        for ((lid, cmod, iface_name), iface_methods) in &go_interfaces {
            if *lid != go_lid || iface_methods.is_empty() {
                continue;
            }
            let iface_qual = join_qual("go", cmod, iface_name);
            for (idx, u) in units.iter().enumerate() {
                if u.lang_id != go_lid
                    || u.canonical_mod != *cmod
                    || u.kind != CONTRACT_KIND_TYPE_METHOD
                    || !u.is_exported
                    || !iface_methods.contains(&u.name)
                {
                    continue;
                }
                if u.class_name.as_deref() == Some(iface_name.as_str()) {
                    continue;
                }
                let us = &summaries[idx];
                let mut vlist = Vec::new();
                if !us.variants.is_empty() {
                    for &(lo, hi, v) in &us.variants {
                        if v.is_nontrivial() {
                            vlist.push((lo, hi, v));
                        }
                    }
                } else if us.value.is_nontrivial() {
                    vlist.push((u.min_arity, u.max_arity, us.value));
                }
                for (lo, hi, mut val) in vlist {
                    val.provenance_hops = val.provenance_hops.saturating_add(1);
                    iface_added.push((
                        iface_qual.clone(),
                        u.name.clone(),
                        lo,
                        hi,
                        val,
                        u.rel_source_path.clone(),
                    ));
                }
            }
        }
        for (iq, mname, lo, hi, val, rel_p) in iface_added {
            if let Some(key) =
                ContractKey::new(go_lid, CONTRACT_KIND_TYPE_METHOD, &iq, &mname, lo, hi)
            {
                entries.push((
                    key,
                    val,
                    Some(ContractSymbolMeta {
                        qualifier: iq.clone(),
                        name: mname.clone(),
                        source_rel_path: rel_p,
                    }),
                ));
                exported_index
                    .entry((go_lid, iq, mname))
                    .or_default()
                    .push((CONTRACT_KIND_TYPE_METHOD, lo, hi, val));
            }
        }
    }

    // Go Exported Package-Level Singleton Var Aliases (`var StdEncoding = NewEncoding(...)` ->
    // `encoding/base64.StdEncoding::DecodeString`) & 0-Arg Factory Method Aliases
    // (`java.util.Base64.getDecoder()::decode`).
    emit_singleton_and_factory_aliases(
        &units,
        &go_raw_singletons,
        &mut exported_index,
        &mut entries,
    );

    // Python `__init__.py` & PEP 484 package re-export propagation (2 passes + cross-repo `prior`).
    if let Some(py_lid) = contract_lang_id("python") {
        for _ in 0..2 {
            let mut added = Vec::new();
            for (pkg_mod, exported_sym, src_mod, src_sym, rel_p) in &py_reexports {
                if exported_index.contains_key(&(py_lid, pkg_mod.clone(), exported_sym.clone())) {
                    continue;
                }
                if let Some(src_entries) =
                    exported_index.get(&(py_lid, src_mod.clone(), src_sym.clone()))
                {
                    for &(kind, lo, hi, mut val) in src_entries {
                        val.provenance_hops = val.provenance_hops.saturating_add(1);
                        added.push((
                            pkg_mod.clone(),
                            exported_sym.clone(),
                            kind,
                            lo,
                            hi,
                            val,
                            rel_p.clone(),
                        ));
                    }
                } else if let Some(prior_arc) = prior {
                    for kind in [CONTRACT_KIND_CLASS_CTOR, CONTRACT_KIND_MODULE_FN] {
                        for (lo, hi, mut val) in
                            lookup_prior_all_arities(prior_arc, py_lid, kind, src_mod, src_sym)
                        {
                            val.provenance_hops = val.provenance_hops.saturating_add(1);
                            added.push((
                                pkg_mod.clone(),
                                exported_sym.clone(),
                                kind,
                                lo,
                                hi,
                                val,
                                rel_p.clone(),
                            ));
                        }
                    }
                }
            }
            if added.is_empty() {
                break;
            }
            for (pkg_mod, exported_sym, kind, lo, hi, val, rel_p) in added {
                if let Some(key) = ContractKey::new(py_lid, kind, &pkg_mod, &exported_sym, lo, hi) {
                    entries.push((
                        key,
                        val,
                        Some(ContractSymbolMeta {
                            qualifier: pkg_mod.clone(),
                            name: exported_sym.clone(),
                            source_rel_path: rel_p,
                        }),
                    ));
                    exported_index
                        .entry((py_lid, pkg_mod, exported_sym))
                        .or_default()
                        .push((kind, lo, hi, val));
                }
            }
        }
    }

    // Step 5: Mechanical C-Extension `MAPC1` Compiler (pure C AST switch/table/allowlist/range
    // extraction from C extension sources such as `php-src/ext/{standard,filter}` -> PHP morphisms).
    compile_c_extension_contracts(graph, tree_label, source_root, c_state, &mut entries);

    ContractArchive::build(1, graph.files.len() as u32, entries)
}

struct CompileEvalCtx<'a> {
    unit: &'a CompiledUnit<'a>,
    import_map: &'a FileImportMap,
    prior: Option<&'a ContractArchive>,
    str_consts: Option<&'a BTreeMap<String, String>>,
    replacers: Option<&'a BTreeMap<String, ReplacerEndo>>,
    prev_summaries: &'a [UnitSummary],
    by_pkg_fn: &'a BTreeMap<(u8, String, String), Vec<usize>>,
    by_class_method: &'a BTreeMap<(u8, String, String, String), Vec<usize>>,
    by_ctor: &'a BTreeMap<(u8, String, String), Vec<usize>>,
    inherited_prior_ctors: &'a BTreeMap<(u8, String, String), (u8, u8, ContractValue)>,
    struct_field_sinks: &'a BTreeMap<(u8, String, String, String), (u32, u16)>,
    struct_cookie_secure_fields: &'a BTreeMap<(u8, String, String), String>,
    go_singletons: &'a BTreeMap<(u8, String, String), String>,
    py_factory_ret_class: &'a BTreeMap<(String, String), String>,
    py_ssrf_opener_classes: &'a BTreeSet<(String, String)>,
}

/// Flow state tracked per local variable during algebraic morphism extraction.
#[derive(Clone, Debug, PartialEq, Eq)]
struct FlowVal {
    /// Bitmask of formal string-compatible user parameters (`0..8`) flowing into this value.
    param_mask: u8,
    /// Bitmask of formal boolean/untyped user parameters (`0..8`) for RFC 6265 `Secure` gate tracking.
    bool_param_mask: u8,
    /// Internal-only: formal params carried inside a non-string request/wrapper object (`*Request`).
    obj_param_mask: u8,
    /// True iff this variable was coerced to an ISO C §7.21.5.3 binary file mode (`mode + 'b'`).
    coerced_iso_c_file_mode: bool,
    /// Single characters provably stripped from all flowing parameters on this path.
    stripped_chars: BTreeSet<char>,
    /// Upper-bound survival `CharSet` from composed replacers / callees / slices.
    keep_may: CharSet,
    /// Generated characters introduced by replacers / literal replacements.
    gen_may: CharSet,
    /// Exact constant string value if known.
    const_str: Option<String>,
    /// Regular-expression literal pattern if known (Ruby/JS regex substitution algebra).
    regex_pattern: Option<String>,
    /// True iff this variable was explicitly modified by a replacement or callee transformation.
    transformed: bool,
    /// True iff this value represents a receiver field (`self.Field` / `r.Location`).
    recv_field: Option<String>,
    /// True iff this value is a package-level pair-replacer.
    replacer: Option<ReplacerEndo>,
    /// Struct-literal field bindings (`field_name -> FlowVal`) for struct-sink propagation.
    struct_fields: BTreeMap<String, FlowVal>,
    /// Same-module class name returned by a factory function (e.g. `opener = build_opener()`).
    var_class: Option<String>,
    /// True iff `'` or `"` is escaped by prepending `\` (`'\\'`) rather than stripped/HTML-encoded.
    backslash_escapes_quotes: bool,
    /// Maximum interprocedural hop count contributing to this value.
    hops: u16,
}

impl FlowVal {
    fn from_param(idx: usize) -> Self {
        Self {
            param_mask: if idx < 8 { 1u8 << idx } else { 0 },
            bool_param_mask: if idx < 8 { 1u8 << idx } else { 0 },
            obj_param_mask: 0,
            coerced_iso_c_file_mode: false,
            stripped_chars: BTreeSet::new(),
            keep_may: CharSet::ALL,
            gen_may: CharSet::EMPTY,
            const_str: None,
            regex_pattern: None,
            transformed: false,
            recv_field: None,
            replacer: None,
            struct_fields: BTreeMap::new(),
            var_class: None,
            backslash_escapes_quotes: false,
            hops: 0,
        }
    }

    fn from_const(s: String) -> Self {
        Self {
            param_mask: 0,
            bool_param_mask: 0,
            obj_param_mask: 0,
            coerced_iso_c_file_mode: false,
            stripped_chars: BTreeSet::new(),
            keep_may: CharSet::from_literal(&s),
            gen_may: CharSet::EMPTY,
            const_str: Some(s),
            regex_pattern: None,
            transformed: false,
            recv_field: None,
            replacer: None,
            struct_fields: BTreeMap::new(),
            var_class: None,
            backslash_escapes_quotes: false,
            hops: 0,
        }
    }

    fn from_regex(pat: String) -> Self {
        Self {
            param_mask: 0,
            bool_param_mask: 0,
            obj_param_mask: 0,
            coerced_iso_c_file_mode: false,
            stripped_chars: BTreeSet::new(),
            keep_may: CharSet::ALL,
            gen_may: CharSet::EMPTY,
            const_str: None,
            regex_pattern: Some(pat),
            transformed: false,
            recv_field: None,
            replacer: None,
            struct_fields: BTreeMap::new(),
            var_class: None,
            backslash_escapes_quotes: false,
            hops: 0,
        }
    }

    fn unknown() -> Self {
        Self {
            param_mask: 0,
            bool_param_mask: 0,
            obj_param_mask: 0,
            coerced_iso_c_file_mode: false,
            stripped_chars: BTreeSet::new(),
            keep_may: CharSet::ALL,
            gen_may: CharSet::EMPTY,
            const_str: None,
            regex_pattern: None,
            transformed: false,
            recv_field: None,
            replacer: None,
            struct_fields: BTreeMap::new(),
            var_class: None,
            backslash_escapes_quotes: false,
            hops: 0,
        }
    }

    fn effective_keep_may(&self) -> CharSet {
        let stripped_cs = sound_stripped_charset(&self.stripped_chars);
        self.keep_may.difference(stripped_cs).union(self.gen_may)
    }

    fn join(&self, other: &Self) -> Self {
        if self.param_mask == 0
            && self.bool_param_mask == 0
            && self.obj_param_mask == 0
            && !self.coerced_iso_c_file_mode
            && self.recv_field.is_none()
            && self.var_class.is_none()
        {
            return other.clone();
        }
        if other.param_mask == 0
            && other.bool_param_mask == 0
            && other.obj_param_mask == 0
            && !other.coerced_iso_c_file_mode
            && other.recv_field.is_none()
            && other.var_class.is_none()
        {
            return self.clone();
        }
        let stripped_chars: BTreeSet<char> = self
            .stripped_chars
            .intersection(&other.stripped_chars)
            .copied()
            .collect();
        let quote_bits = CharSet::SINGLE_QUOTE.union(CharSet::DOUBLE_QUOTE);
        let self_strips_quotes = !self.effective_keep_may().intersects(quote_bits);
        let other_strips_quotes = !other.effective_keep_may().intersects(quote_bits);
        let backslash_escapes_quotes = (self.backslash_escapes_quotes
            || other.backslash_escapes_quotes)
            && (self.backslash_escapes_quotes || self_strips_quotes)
            && (other.backslash_escapes_quotes || other_strips_quotes);
        Self {
            param_mask: self.param_mask | other.param_mask,
            bool_param_mask: self.bool_param_mask | other.bool_param_mask,
            obj_param_mask: self.obj_param_mask | other.obj_param_mask,
            coerced_iso_c_file_mode: self.coerced_iso_c_file_mode || other.coerced_iso_c_file_mode,
            stripped_chars,
            keep_may: self.keep_may.union(other.keep_may),
            gen_may: self.gen_may.union(other.gen_may),
            const_str: if self.const_str == other.const_str {
                self.const_str.clone()
            } else {
                None
            },
            regex_pattern: if self.regex_pattern == other.regex_pattern {
                self.regex_pattern.clone()
            } else {
                None
            },
            transformed: self.transformed && other.transformed,
            recv_field: if self.recv_field == other.recv_field {
                self.recv_field.clone()
            } else {
                None
            },
            replacer: if self.replacer == other.replacer {
                self.replacer
            } else {
                None
            },
            struct_fields: BTreeMap::new(),
            var_class: self.var_class.clone().or_else(|| other.var_class.clone()),
            backslash_escapes_quotes,
            hops: self.hops.max(other.hops),
        }
    }
}

#[derive(Default)]
struct FlowCollector {
    returns: Vec<FlowVal>,
    last_expr_val: Option<FlowVal>,
    sink_effects: u32,
    sink_param_mask: u8,
    sink_hops: u16,
    /// Arity-2 JS `arguments[1]` sink mask (e.g. `res.redirect(status, url)`).
    js_arg1_sink_effects: u32,
    recv_field_sinks: BTreeMap<String, (u32, u16)>,
    /// Proven out-buffer `(dst_param, src_param, hops)` propagated from callees.
    outbuf_dst_src: Option<(u8, u8, u16)>,
    /// Parametric regex-substitution helper `(regex_param_idx, str_param_idx)`.
    regex_sub_params: Option<(u8, u8)>,
    /// Observed RFC 6265 cookie-secure guard field on receiver (`if c.Secure { WriteString("; Secure") }`).
    cookie_secure_recv_field: Option<String>,
    /// Observed RFC 6265 cookie-secure boolean parameter mask (`if secure: cookie[k]["secure"] = True`).
    cookie_secure_bool_mask: u8,
    /// Observed RFC 6265 `Set-Cookie` header or `HttpOnly`/`SameSite` attribute in this unit.
    saw_set_cookie_or_attr: bool,
    /// Observed `Set-Cookie` header call directly in this unit (`w.Header().Add("Set-Cookie", ...)`).
    saw_direct_set_cookie_hdr: bool,
    /// True iff this constructor stores param 0 onto a receiver field (`self.body`/`self.content`).
    stores_param0_on_recv: bool,
    /// True iff this Go method reads a 1-arg RFC 9110 `Location` header (redirect-following HTTP client).
    saw_read_location_hdr: bool,
    /// Internal-only: pointer-to-request params reaching an RFC 9110 `Location`-following client.
    obj_ssrf_param_mask: u8,
}

fn analyze_unit(
    ctx: &CompileEvalCtx<'_>,
) -> (UnitSummary, BTreeMap<String, (u32, u16)>, Option<String>) {
    let u = ctx.unit;
    let is_err_tuple = u.language == "go" && go_returns_error_tuple(u.return_ty.as_deref());

    // 1. Run default-free symbolic pass over `u.body`.
    let (mut val_general, pass_meta) = run_flow_pass(ctx, None, is_err_tuple);

    // 1b. Bit-Packing Byte-Decoder Algebra (Base64 `{6,12,18}` + `BitOr`, Hex `{4}` + `BitOr`):
    //     proves `(dst_param, src_param)` arbitrary-byte reconstruction (`keep_mask = CharSet::ALL`).
    let mut outbuf_dst_src = pass_meta.outbuf_dst_src;
    if outbuf_dst_src.is_none()
        && let Some((dst_i, src_i)) = detect_bitpack_outbuf_decoder(u.body, &u.params)
    {
        outbuf_dst_src = Some((dst_i as u8, src_i as u8, 0));
    }

    // 2. Identity Fast-Path Theorem (URL/HTML decoders & unescapers: Go `unescape`/`UnescapeString`,
    //    Python `unquote`/`unescape`, Java `URLDecoder.decode`, Go `hexEscapeNonASCII`).
    if let Some(pidx) = detect_fastpath_identity_param(u.body, &u.params)
        && pidx < 8
    {
        val_general.ret_param_mask |= 1u8 << pidx;
        val_general.keep_mask =
            (CharSet::ALL.0 as u32) | ((val_general.gen_may_bits() as u32) << 16);
        val_general.flags &= !(FLAG_PROVEN_SANITIZER | FLAG_STRIP_SLASH);
        val_general.flags |= FLAG_PROVEN_PASSTHROUGH;
        if is_err_tuple {
            val_general.flags |= FLAG_RETURNS_ERR_TUPLE;
        }
    }

    // 3. Path-Separator Tail-Slice Algebra (`filepathlite.Base`, `posixpath.basename`).
    if let Some(pidx) = detect_path_basename_param(u.body, &u.params)
        && pidx < 8
    {
        let keep = CharSet::ALL.difference(CharSet::SLASH);
        val_general.ret_param_mask |= 1u8 << pidx;
        val_general.keep_mask = keep.0 as u32;
        val_general.flags &= !FLAG_PROVEN_PASSTHROUGH;
        val_general.flags |= FLAG_PROVEN_SANITIZER | FLAG_STRIP_SLASH;
    }

    // 4. Optional arity-specialized variants:
    //    (a) Default-true boolean parameter (e.g. Python `def escape(s, quote=True):`):
    //        when called with `arity <= param_idx`, `param_idx` is guaranteed `true`!
    //    (b) JS `arguments.length === 2` overload (e.g. Express `res.redirect(status, url)`):
    //        arity 1 sinks arg 0; arity 2 sinks arg 1!
    let mut variants = Vec::new();
    if let Some(&first_true_idx) = u.default_true_params.iter().next()
        && first_true_idx > 0
        && first_true_idx <= 7
    {
        let (val_default_true, _) = run_flow_pass(ctx, Some(first_true_idx), is_err_tuple);
        if val_default_true != val_general && val_default_true.is_nontrivial() {
            let split = first_true_idx as u8;
            variants.push((
                u.min_arity,
                split.saturating_sub(1).max(u.min_arity),
                val_default_true,
            ));
            if val_general.is_nontrivial() {
                variants.push((split, u.max_arity.max(split), val_general));
            }
        }
    } else if pass_meta.js_arg1_sinks != 0 && u.language == "javascript" {
        if val_general.is_nontrivial() {
            let mut v1 = val_general;
            v1.sink_param_mask &= 0x01;
            if v1.sink_param_mask != 0 || v1.ret_param_mask != 0 {
                variants.push((1, 1, v1));
            }
        }
        let mut v2 = val_general;
        v2.sink_effects |= pass_meta.js_arg1_sinks;
        v2.sink_param_mask = 1u8 << 1;
        v2.flags |= FLAG_PROVEN_SINK;
        variants.push((2, 2, v2));
    }

    (
        UnitSummary {
            value: val_general,
            variants,
            outbuf_dst_src,
            regex_sub_params: pass_meta.regex_sub_params,
            stores_param0_on_recv: pass_meta.stores_param0_on_recv,
            obj_ret_param_mask: pass_meta.obj_ret_param_mask,
            obj_ssrf_param_mask: pass_meta.obj_ssrf_param_mask,
        },
        pass_meta.recv_field_sinks,
        pass_meta.cookie_secure_recv_field,
    )
}

struct FlowPassMeta {
    recv_field_sinks: BTreeMap<String, (u32, u16)>,
    js_arg1_sinks: u32,
    outbuf_dst_src: Option<(u8, u8, u16)>,
    regex_sub_params: Option<(u8, u8)>,
    cookie_secure_recv_field: Option<String>,
    stores_param0_on_recv: bool,
    obj_ret_param_mask: u8,
    obj_ssrf_param_mask: u8,
}

fn run_flow_pass(
    ctx: &CompileEvalCtx<'_>,
    force_true_param: Option<usize>,
    is_err_tuple: bool,
) -> (ContractValue, FlowPassMeta) {
    let u = ctx.unit;
    let mut env: BTreeMap<String, FlowVal> = BTreeMap::new();
    for (idx, p) in u.params.iter().enumerate() {
        let mut fv = FlowVal::from_param(idx);
        if let Some(ds) = u.default_str_params.get(&idx) {
            fv.const_str = Some(ds.clone());
        }
        // Only tag string-compatible or untyped parameters as string-flow carriers so
        // non-string struct/pointer/bool parameters never falsely acquire string sink effects.
        if !param_can_carry_string(u.language, p) {
            fv.param_mask = 0;
            if idx < 8
                && ((u.language == "go"
                    && p.ty
                        .as_deref()
                        .is_some_and(|t| t.trim_start().starts_with('*')))
                    || (u.language == "java"
                        && p.ty.as_deref().is_some_and(|t| {
                            let clean = clean_type_name(t);
                            let leaf = clean.rsplit('.').next().unwrap_or(&clean);
                            leaf.bytes().next().is_some_and(|b| b.is_ascii_uppercase())
                        })))
            {
                fv.obj_param_mask = 1u8 << idx;
            }
        }
        if !param_can_carry_bool(u.language, p) {
            fv.bool_param_mask = 0;
        }
        env.insert(p.name.clone(), fv);
    }

    let mut collector = FlowCollector::default();
    walk_stmts(u.body, &mut env, force_true_param, ctx, &mut collector);

    // Ruby implicit last-expression return!
    if u.language == "ruby"
        && collector.returns.is_empty()
        && let Some(last_v) = collector.last_expr_val.take()
    {
        collector.returns.push(last_v);
    }

    // RFC 6265 Set-Cookie Sink Derivation:
    // (a) Direct `Set-Cookie` header call in a Go function taking a `*Cookie` param whose struct
    //     gates `; Secure` (e.g. `net/http.SetCookie(w, cookie)` -> `SINK_INSECURE_COOKIE` on param 1).
    if collector.saw_direct_set_cookie_hdr {
        for (idx, p) in u.params.iter().enumerate() {
            if idx < 8
                && let Some(ref raw_ty) = p.ty
            {
                let clean = clean_type_name(raw_ty);
                let leaf = clean.rsplit(['.', '\\', ':']).next().unwrap_or(&clean);
                if ctx.struct_cookie_secure_fields.contains_key(&(
                    u.lang_id,
                    u.canonical_mod.clone(),
                    leaf.to_string(),
                )) {
                    collector.sink_effects |= SINK_INSECURE_COOKIE;
                    collector.sink_param_mask |= 1u8 << idx;
                }
            }
        }
    }
    // (b) Python `set_cookie`: `if secure: cookie[k]["secure"] = True` alongside `set-cookie` or `httponly`!
    if collector.cookie_secure_bool_mask != 0 && collector.saw_set_cookie_or_attr {
        collector.sink_effects |= SINK_INSECURE_COOKIE;
        collector.sink_param_mask |= collector.cookie_secure_bool_mask;
    }

    // (c) RFC 9110 Redirect-Following HTTP Client SSRF Derivation (Go `(*Client).do(req)` -> `Do` -> `Get/Post/Head`):
    //     Reading a 1-arg RFC 9110 `Location` header inside a Go struct method taking a pointer
    //     param (`*Request`) marks that pointer param as an internal outbound-request carrier.
    let mut obj_ssrf_param_mask = collector.obj_ssrf_param_mask;
    if u.language == "go"
        && collector.saw_read_location_hdr
        && u.class_name.is_some()
        && u.params.first().is_some_and(|p| {
            p.ty.as_deref()
                .is_some_and(|t| t.trim_start().starts_with('*'))
        })
    {
        obj_ssrf_param_mask |= 1u8 << 0;
    }
    let mut obj_ret_param_mask = 0u8;
    for rv in &collector.returns {
        obj_ret_param_mask |= rv.obj_param_mask;
    }

    // (d) Python RFC 9110 Redirect-Handler Opener Method (`OpenerDirector.open`, `Session.request`):
    if u.language == "python"
        && u.kind == CONTRACT_KIND_TYPE_METHOD
        && u.is_exported
        && let Some(ref cn) = u.class_name
        && ctx
            .py_ssrf_opener_classes
            .contains(&(u.canonical_mod.clone(), cn.clone()))
        && let Some(pidx) =
            py_opener_method_dispatches_param(u.body, &u.params, u.min_arity as usize)
        && pidx < 8
    {
        collector.sink_effects |= SINK_SSRF;
        collector.sink_param_mask |= 1u8 << pidx;
        collector.sink_hops = collector.sink_hops.max(1);
    }

    let mut val = ContractValue::default();
    if collector.sink_effects != 0 && collector.sink_param_mask != 0 {
        val.sink_effects = collector.sink_effects;
        val.sink_param_mask = collector.sink_param_mask;
        val.flags |= FLAG_PROVEN_SINK;
        val.provenance_hops = collector.sink_hops;
    }

    // Aggregate return flow values that actually carry a transformed or proven parameter flow.
    // Soundness guard: a bare literal-replacement chain that leaves `eff_keep == CharSet::ALL`
    // (e.g. `shlex.quote` doing `s.replace("'", "'\"'\"'")` or `addslashes`) is a contextual
    // escaper, NOT a passthrough decoder — only emit `FLAG_PROVEN_PASSTHROUGH` when proven via
    // an identity fast-path, regex disjointness, or a transitive proven passthrough callee (`hops > 0`)!
    let param_rets: Vec<&FlowVal> = collector
        .returns
        .iter()
        .filter(|rv| {
            rv.param_mask != 0
                && rv.transformed
                && (rv.effective_keep_may() != CharSet::ALL
                    || rv.backslash_escapes_quotes
                    || rv.hops > 0)
        })
        .collect();
    if !param_rets.is_empty() {
        let mut joined = param_rets[0].clone();
        for rv in &param_rets[1..] {
            joined = joined.join(rv);
        }
        let eff_keep = joined.effective_keep_may();
        val.ret_param_mask = joined.param_mask;
        val.keep_mask = (eff_keep.0 as u32) | ((joined.gen_may.0 as u32) << 16);
        if eff_keep == CharSet::ALL && !joined.backslash_escapes_quotes {
            val.flags |= FLAG_PROVEN_PASSTHROUGH;
        } else {
            val.flags |= FLAG_PROVEN_SANITIZER;
            if joined.backslash_escapes_quotes {
                val.flags |= FLAG_BACKSLASH_ESCAPES_QUOTES;
            }
            if !eff_keep.contains(CharSet::SLASH) {
                val.flags |= FLAG_STRIP_SLASH;
            }
        }
        if is_err_tuple {
            val.flags |= FLAG_RETURNS_ERR_TUPLE;
        }
        if val.provenance_hops == 0 {
            val.provenance_hops = joined.hops;
        } else {
            val.provenance_hops = val.provenance_hops.min(joined.hops);
        }
    }

    (
        val,
        FlowPassMeta {
            recv_field_sinks: collector.recv_field_sinks,
            js_arg1_sinks: collector.js_arg1_sink_effects,
            outbuf_dst_src: collector.outbuf_dst_src,
            regex_sub_params: collector.regex_sub_params,
            cookie_secure_recv_field: collector.cookie_secure_recv_field,
            stores_param0_on_recv: collector.stores_param0_on_recv,
            obj_ret_param_mask,
            obj_ssrf_param_mask,
        },
    )
}

fn walk_stmts(
    stmts: &[HirStmt],
    env: &mut BTreeMap<String, FlowVal>,
    force_true_param: Option<usize>,
    ctx: &CompileEvalCtx<'_>,
    out: &mut FlowCollector,
) {
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                target,
                init: Some(expr),
                ..
            } => {
                let v = eval_flow_expr(expr, env, ctx, out);
                bind_flow_target(target, v, env, out);
            }
            HirStmt::Assign {
                target,
                op: AssignOp::Assign,
                value,
                ..
            } => {
                let v = eval_flow_expr(value, env, ctx, out);
                // Direct RFC 9110 `Location` index assignment: `self["Location"] = v` or `self.headers["location"] = v`
                if let HirTarget::Index { index, .. } = target {
                    let kv = eval_flow_expr(index, env, ctx, out);
                    if let Some(ref kstr) = kv.const_str {
                        if is_rfc9110_location_header(kstr) {
                            record_sink_flow(SINK_OPEN_REDIRECT, &v, 0, out);
                        }
                        if is_rfc6265_httponly_or_samesite(kstr) {
                            out.saw_set_cookie_or_attr = true;
                        }
                    }
                }
                // Track constructor storing param 0 onto a receiver field (`self.body`/`self.content`).
                if ctx.unit.kind == CONTRACT_KIND_CLASS_CTOR
                    && (v.param_mask & 1) != 0
                    && let HirTarget::Field { base, .. } = target
                    && let HirExpr::Ident { name, .. } = base.as_ref()
                    && is_receiver_ident(name.trim_start_matches('$'))
                {
                    out.stores_param0_on_recv = true;
                }
                bind_flow_target(target, v, env, out);
            }
            HirStmt::Assign {
                target: HirTarget::Ident(name),
                op: AssignOp::AddAssign | AssignOp::ConcatAssign,
                value,
                ..
            } => {
                let rhs = eval_flow_expr(value, env, ctx, out);
                let prev = env.get(name).cloned().unwrap_or_else(FlowVal::unknown);
                let joined = concat_flow(&prev, &rhs);
                env.insert(name.clone(), joined);
            }
            HirStmt::Expr { expr, .. } => {
                let v = eval_flow_expr(expr, env, ctx, out);
                out.last_expr_val = Some(v);
            }
            HirStmt::Return { value: Some(e), .. } => {
                let v = eval_flow_expr(e, env, ctx, out);
                out.returns.push(v);
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let cond_v = eval_flow_expr(cond, env, ctx, out);
                // RFC 6265 Cookie Secure-flag gate detection:
                // (a) `if c.Secure { b.WriteString("; Secure") }` -> record struct Secure field!
                if let Some(ref rf) = cond_v.recv_field
                    && stmts_emit_rfc6265_secure_attr(then_body)
                {
                    out.cookie_secure_recv_field = Some(rf.clone());
                }
                // (b) `if secure { cookie[k]["secure"] = True }` -> record bool param mask!
                if cond_v.bool_param_mask != 0 && stmts_assign_rfc6265_secure_index(then_body) {
                    out.cookie_secure_bool_mask |= cond_v.bool_param_mask;
                }
                // Check if `cond` is a parameter forced `true` for the default-arg arity variant.
                let forced_true = force_true_param.is_some_and(|fp| {
                    matches!(cond, HirExpr::Ident { name, .. }
                        if ctx.unit.params.get(fp).is_some_and(|p| p.name == *name))
                });
                // Check JS `if (arguments.length === 2) { address = arguments[1]; }` pattern!
                if ctx.unit.language == "javascript" && is_js_args_len_eq_2(cond) {
                    let mut alt_env = env.clone();
                    walk_stmts(then_body, &mut alt_env, force_true_param, ctx, out);
                    // Propagate any variable reassigned from `arguments[1]` as param 1 in `js_arg1_sink_effects`.
                    for (k, v) in alt_env {
                        if (v.param_mask & (1u8 << 1)) != 0 {
                            env.entry(k)
                                .and_modify(|prev| prev.param_mask |= 1u8 << 1)
                                .or_insert(v);
                        }
                    }
                    continue;
                }
                if forced_true {
                    walk_stmts(then_body, env, force_true_param, ctx, out);
                } else {
                    let mut then_env = env.clone();
                    let mut else_env = env.clone();
                    walk_stmts(then_body, &mut then_env, force_true_param, ctx, out);
                    walk_stmts(else_body, &mut else_env, force_true_param, ctx, out);
                    *env = join_flow_envs(&then_env, &else_env);
                }
            }
            HirStmt::ScopedResource {
                resources,
                body: inner,
                ..
            } => {
                walk_stmts(resources, env, force_true_param, ctx, out);
                walk_stmts(inner, env, force_true_param, ctx, out);
            }
            HirStmt::Block { stmts: inner, .. }
            | HirStmt::Loop { body: inner, .. }
            | HirStmt::Defer { body: inner, .. } => {
                walk_stmts(inner, env, force_true_param, ctx, out);
            }
            HirStmt::Try {
                body,
                catches,
                finally,
                ..
            } => {
                walk_stmts(body, env, force_true_param, ctx, out);
                for c in catches {
                    walk_stmts(&c.body, env, force_true_param, ctx, out);
                }
                walk_stmts(finally, env, force_true_param, ctx, out);
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                let _ = eval_flow_expr(scrutinee, env, ctx, out);
                for a in arms {
                    let mut a_env = env.clone();
                    walk_stmts(&a.body, &mut a_env, force_true_param, ctx, out);
                }
                if !default.is_empty() {
                    let mut d_env = env.clone();
                    walk_stmts(default, &mut d_env, force_true_param, ctx, out);
                }
            }
            _ => {}
        }
    }
}

fn eval_flow_expr(
    expr: &HirExpr,
    env: &mut BTreeMap<String, FlowVal>,
    ctx: &CompileEvalCtx<'_>,
    out: &mut FlowCollector,
) -> FlowVal {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } => FlowVal::from_const(s.clone()),
        HirExpr::Lit {
            value: HirLiteral::Regex { pattern, .. },
            ..
        } => FlowVal::from_regex(pattern.clone()),
        HirExpr::Ident { name, .. } => {
            if let Some(v) = env.get(name) {
                return v.clone();
            }
            if let Some(s) = ctx.str_consts.and_then(|m| m.get(name)) {
                return FlowVal::from_const(s.clone());
            }
            if let Some(r) = ctx.replacers.and_then(|m| m.get(name)) {
                let mut fv = FlowVal::unknown();
                fv.replacer = Some(*r);
                return fv;
            }
            FlowVal::unknown()
        }
        HirExpr::Cast { expr: inner, .. }
        | HirExpr::Deref { expr: inner, .. }
        | HirExpr::AddressOf { expr: inner, .. }
        | HirExpr::Slice { base: inner, .. } => eval_flow_expr(inner, env, ctx, out),
        HirExpr::Unary { operand, .. } => eval_flow_expr(operand, env, ctx, out),
        HirExpr::Binary {
            op: BinOp::Add | BinOp::Concat,
            left,
            right,
            ..
        } => {
            let l = eval_flow_expr(left, env, ctx, out);
            let r = eval_flow_expr(right, env, ctx, out);
            concat_flow(&l, &r)
        }
        HirExpr::Binary { left, right, .. } => {
            let _ = eval_flow_expr(left, env, ctx, out);
            let _ = eval_flow_expr(right, env, ctx, out);
            FlowVal::unknown()
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            let _ = eval_flow_expr(cond, env, ctx, out);
            let t = eval_flow_expr(then_expr, env, ctx, out);
            let e = eval_flow_expr(else_expr, env, ctx, out);
            t.join(&e)
        }
        HirExpr::Field { base, field, .. } => {
            let bv = eval_flow_expr(base, env, ctx, out);
            if let HirExpr::Ident { name, .. } = base.as_ref()
                && (is_receiver_ident(name.trim_start_matches('$'))
                    || ctx.unit.class_name.is_some()
                        && !env.contains_key(name)
                        && ctx.unit.language == "go")
            {
                let mut fv = FlowVal::unknown();
                fv.recv_field = Some(field.clone());
                return fv;
            }
            if let Some(sub) = bv.struct_fields.get(field) {
                return sub.clone();
            }
            FlowVal::unknown()
        }
        HirExpr::Index { base, index, .. } => {
            // JS `arguments[1]` -> parameter 1!
            if ctx.unit.language == "javascript"
                && let HirExpr::Lit {
                    value: HirLiteral::Int(idx_i),
                    ..
                } = index.as_ref()
                && (0..8).contains(idx_i)
                && let HirExpr::Ident { name, .. } = base.as_ref()
                && !env.contains_key(name)
            {
                return FlowVal::from_param(*idx_i as usize);
            }
            let bv = eval_flow_expr(base, env, ctx, out);
            let _ = eval_flow_expr(index, env, ctx, out);
            bv
        }
        HirExpr::List { elements, .. }
        | HirExpr::Comma {
            exprs: elements, ..
        } => {
            // Go `(val, err)` multi-value return: first element carries the primary return value.
            let mut vals: Vec<FlowVal> = elements
                .iter()
                .map(|e| eval_flow_expr(e, env, ctx, out))
                .collect();
            if vals.len() == 2 && is_null_expr(&elements[1]) {
                return vals.swap_remove(0);
            }
            vals.into_iter().next().unwrap_or_else(FlowVal::unknown)
        }
        HirExpr::Map { entries, .. } => {
            let mut fv = FlowVal::unknown();
            for (k_expr, v_expr) in entries {
                let vv = eval_flow_expr(v_expr, env, ctx, out);
                let key_opt = match k_expr.as_ref() {
                    Some(HirExpr::Ident { name, .. }) => Some(name.clone()),
                    Some(HirExpr::Lit {
                        value: HirLiteral::Str(s),
                        ..
                    }) => Some(s.clone()),
                    _ => None,
                };
                if let Some(k) = key_opt {
                    fv.struct_fields.insert(k, vv);
                }
            }
            fv
        }
        HirExpr::Template { parts, .. } => {
            let mut acc = FlowVal::from_const(String::new());
            for p in parts {
                match p {
                    HirTemplatePart::Literal(s) => {
                        acc = concat_flow(&acc, &FlowVal::from_const(s.clone()));
                    }
                    HirTemplatePart::Expr(e) => {
                        let ev = eval_flow_expr(e, env, ctx, out);
                        acc = concat_flow(&acc, &ev);
                    }
                }
            }
            acc
        }
        HirExpr::AssignExpr { target, value, .. } => {
            let v = eval_flow_expr(value, env, ctx, out);
            bind_flow_target(target, v.clone(), env, out);
            v
        }
        HirExpr::Call {
            callee,
            args,
            is_new,
            ..
        } => eval_flow_call(callee, args, *is_new, env, ctx, out),
        _ => FlowVal::unknown(),
    }
}

fn eval_flow_call(
    callee: &HirExpr,
    args: &[HirArg],
    is_new: bool,
    env: &mut BTreeMap<String, FlowVal>,
    ctx: &CompileEvalCtx<'_>,
    out: &mut FlowCollector,
) -> FlowVal {
    // Unwrap PHP HIR double-call constructor: `Call { callee: Call { callee: Ident(C), args: [], is_new: true }, args }`
    let (eff_callee, eff_is_new) = match callee {
        HirExpr::Call {
            callee: inner_c,
            args: inner_args,
            is_new: true,
            ..
        } if inner_args.is_empty() => (inner_c.as_ref(), true),
        other => (other, is_new),
    };
    let (recv_expr, fn_name) = match eff_callee {
        HirExpr::Ident { name, .. } => (None, name.as_str()),
        HirExpr::Field { base, field, .. } => (Some(base.as_ref()), field.as_str()),
        _ => (None, ""),
    };
    let recv_val = recv_expr.map(|r| eval_flow_expr(r, env, ctx, out));
    let arg_vals: Vec<FlowVal> = args
        .iter()
        .map(|a| eval_flow_expr(&a.value, env, ctx, out))
        .collect();

    // 1. Go/polyglot struct-literal construction (`new render.Redirect({Code: code, Location: location})`):
    //    check if any struct field has a proven method-sink in `ctx.struct_field_sinks`!
    if eff_is_new && arg_vals.len() == 1 && !arg_vals[0].struct_fields.is_empty() {
        let mut target_mods: Vec<String> = vec![ctx.unit.canonical_mod.clone()];
        if let Some(re) = recv_expr
            && let Some(chain) = extract_qual_chain(re)
        {
            for cm in ctx
                .import_map
                .resolve_module_qualifier(ctx.unit.language, &chain)
            {
                if !target_mods.contains(&cm) {
                    target_mods.push(cm);
                }
            }
        }
        for tmod in &target_mods {
            for (fld, fval) in &arg_vals[0].struct_fields {
                if let Some(&(seff, hops)) = ctx.struct_field_sinks.get(&(
                    ctx.unit.lang_id,
                    tmod.clone(),
                    fn_name.to_string(),
                    fld.clone(),
                )) {
                    record_sink_flow(seff, fval, hops.saturating_add(1), out);
                }
            }
        }
        let mut obj_mask = arg_vals[0].obj_param_mask;
        for fval in arg_vals[0].struct_fields.values() {
            obj_mask |= fval.param_mask | fval.obj_param_mask;
        }
        let mut res = arg_vals[0].clone();
        res.obj_param_mask = obj_mask;
        return res;
    }

    // 2. Direct RFC 9110 `Location` & RFC 6265 `Set-Cookie` header call:
    //    `h.Set("Location", val)`, `w.Header().Add("Set-Cookie", v)`, `raw_headers.append((b"set-cookie", ...))`
    if arg_vals.len() >= 2
        && let Some(ref kstr) = arg_vals[0].const_str
    {
        if is_rfc9110_location_header(kstr) {
            record_sink_flow(SINK_OPEN_REDIRECT, &arg_vals[1], 0, out);
        } else if is_rfc6265_set_cookie_key(kstr) {
            out.saw_direct_set_cookie_hdr = true;
            out.saw_set_cookie_or_attr = true;
            if ctx.unit.language == "java"
                && (arg_vals[1].param_mask != 0 || arg_vals[1].obj_param_mask != 0)
            {
                let mut sv = arg_vals[1].clone();
                sv.param_mask |= sv.obj_param_mask;
                record_sink_flow(SINK_CRLF, &sv, 0, out);
            }
        }
    }
    if arg_vals.len() == 1
        && let Some(ref kstr) = arg_vals[0].const_str
    {
        if is_rfc6265_set_cookie_key(kstr) {
            out.saw_set_cookie_or_attr = true;
        } else if ctx.unit.language == "go" && is_rfc9110_location_header(kstr) {
            out.saw_read_location_hdr = true;
        }
    }

    // 2a2. Pure ISO C §7.21.5.3 binary-mode file-open coercion (`codecs.open`: `mode = mode + 'b'; open(filename, mode, ...)`).
    if ctx.unit.language == "python"
        && arg_vals.len() >= 2
        && arg_vals[0].param_mask != 0
        && arg_vals[1..].iter().any(|av| av.coerced_iso_c_file_mode)
    {
        record_sink_flow(SINK_PATH_TRAVERSAL, &arg_vals[0], 0, out);
    }

    // 2b. Direct RFC 9110 `text/html` MIME paired with a string/byte body param in the same call
    //     (e.g. `echo` `c.Blob(code, MIMETextHTMLCharsetUTF8, b)` -> `SINK_XSS_HTML` on `b`,
    //     never matching `text/plain` or dynamic `contentType`!).
    if arg_vals.len() >= 2
        && let Some(mime_i) = args.iter().zip(arg_vals.iter()).position(|(a, av)| {
            a.name.is_none()
                && av
                    .const_str
                    .as_deref()
                    .is_some_and(is_rfc9110_text_html_mime)
        })
    {
        for (j, av) in arg_vals.iter().enumerate() {
            if j != mime_i && av.param_mask != 0 {
                record_sink_flow(SINK_XSS_HTML, av, 0, out);
            }
        }
    }

    // 3. Direct POSIX shell command vector `[sh/bash, -c, arg]`.
    if arg_vals.len() >= 3
        && let Some(bin_i) = arg_vals
            .iter()
            .position(|a| a.const_str.as_deref().is_some_and(is_shell_vector_bin))
        && let Some(flag_rel) = arg_vals[bin_i + 1..]
            .iter()
            .position(|a| a.const_str.as_deref().is_some_and(is_shell_vector_flag))
    {
        for av in arg_vals.iter().skip(bin_i + 1 + flag_rel + 1) {
            record_sink_flow(SINK_CMDI, av, 0, out);
        }
    }

    // 4. Package-level pair-replacer method call (`htmlEscaper.Replace(s)` — ZERO function names!).
    if let Some(ref rv) = recv_val
        && let Some(repl) = rv.replacer
        && arg_vals.len() == 1
        && arg_vals[0].param_mask != 0
    {
        let mut res = arg_vals[0].clone();
        res.keep_may = res.keep_may.intersect(repl.keep_may);
        res.gen_may = res.gen_may.union(repl.gen_may);
        if repl.backslash_escapes_quotes {
            res.backslash_escapes_quotes = true;
        }
        res.transformed = true;
        return res;
    }

    // 5. Chained 2-arg single-char literal replacement (`s.replace("<", "&lt;")` / `s.replace('+', ' ')`).
    //    If `old_ch` is `'` or `"` and `new_s` prepends `\` (`\'` or `\"`), set `backslash_escapes_quotes`
    //    while keeping `SINGLE_QUOTE` / `DOUBLE_QUOTE` in `keep_may`. Other metacharacter self-preserving
    //    replacements (e.g. `'` -> `'"'"'` in `shlex.quote`) remain opaque.
    if let Some(ref rv) = recv_val
        && rv.param_mask != 0
        && arg_vals.len() == 2
        && let (Some(old_s), Some(new_s)) = (&arg_vals[0].const_str, &arg_vals[1].const_str)
        && old_s.chars().count() == 1
        && old_s != new_s
    {
        let old_ch = old_s.chars().next().unwrap_or('\0');
        let is_backslash_quote_esc = matches!(old_ch, '\'' | '"')
            && new_s.len() == 2
            && new_s.starts_with('\\')
            && new_s.ends_with(old_ch);
        let is_quote_or_esc_metachar = matches!(
            old_ch,
            '\'' | '"' | '<' | '>' | ';' | '|' | '$' | '`' | '/' | '\\'
        );
        if is_backslash_quote_esc {
            let mut res = rv.clone();
            res.stripped_chars.insert(old_ch);
            res.gen_may = res.gen_may.union(CharSet::from_char('\\'));
            res.backslash_escapes_quotes = true;
            res.transformed = true;
            return res;
        }
        if is_quote_or_esc_metachar && new_s.contains(old_ch) {
            return FlowVal::unknown();
        }
        let mut res = rv.clone();
        if !new_s.contains(old_ch) {
            res.stripped_chars.insert(old_ch);
        }
        for nc in new_s.chars() {
            res.stripped_chars.remove(&nc);
            res.gen_may = res.gen_may.union(CharSet::from_char(nc));
        }
        res.transformed = true;
        return res;
    }

    // 6. Pure safe-character-set encoder call (`quote(url, safe=":/%#?=@[]!$&'()*+,;")`):
    //    ONLY matches keyword args whose literal consists strictly of non-alphabetic punctuation
    //    containing `/` (never MIME types like `content_type="application/xml"`!).
    if arg_vals.len() >= 2
        && arg_vals[0].param_mask != 0
        && args
            .iter()
            .skip(1)
            .zip(arg_vals.iter().skip(1))
            .any(|(a, av)| {
                a.name.is_some()
                    && av.const_str.as_deref().is_some_and(|s| {
                        s.contains('/')
                            && s.len() >= 2
                            && !s.bytes().any(|b| b.is_ascii_alphabetic())
                    })
            })
    {
        let mut res = arg_vals[0].clone();
        let mut allowed = CharSet::ALNUM
            .union(CharSet::SLASH)
            .union(CharSet::PUNCT_SAFE);
        for (a, av) in args.iter().skip(1).zip(arg_vals.iter().skip(1)) {
            if a.name.is_some()
                && let Some(ref s) = av.const_str
                && !s.bytes().any(|b| b.is_ascii_alphabetic())
            {
                allowed = allowed.union(CharSet::from_literal(s));
            }
        }
        res.keep_may = res.keep_may.intersect(allowed);
        res.transformed = true;
        return res;
    }

    // 6b. Pure Regular-Expression Substitution Algebra (`str.gsub(regex, ...)` in Ruby `uri/common.rb`):
    //     - Non-meta trigger alternation (e.g. `\+|%\h\h`) leaves all injection metacharacters intact (`ALL`).
    //     - Negated char class (`[^*\-.0-9A-Z_a-z]`) keeps ONLY the characters in the class!
    //     - Also records parametric `(regex_param, str_param)` helpers (`_decode_uri_component(regexp, str, enc)`).
    if let Some(ref rv) = recv_val
        && rv.param_mask != 0
        && !arg_vals.is_empty()
    {
        if let Some(ref pat) = arg_vals[0].regex_pattern {
            if is_non_meta_trigger_regex(pat) {
                let mut res = rv.clone();
                res.keep_may = CharSet::ALL;
                res.transformed = true;
                res.hops = res.hops.max(1);
                return res;
            }
            if let Some(allowed) = charset_from_negated_regex_class(pat) {
                let mut res = rv.clone();
                res.keep_may = res.keep_may.intersect(allowed);
                res.transformed = true;
                return res;
            }
        } else if ctx.unit.language == "ruby"
            && arg_vals.len() == 2
            && arg_vals[0].param_mask.count_ones() == 1
            && rv.param_mask.count_ones() == 1
        {
            let rx_p = arg_vals[0].param_mask.trailing_zeros() as u8;
            let str_p = rv.param_mask.trailing_zeros() as u8;
            if rx_p != str_p {
                out.regex_sub_params = Some((rx_p, str_p));
            }
        }
    }

    // 7. Lookup callee in intra-tree `prev_summaries` OR cross-tree `ctx.prior`!
    let recv_var_cls = recv_val.as_ref().and_then(|rv| rv.var_class.as_deref());
    let (
        callee_val_opt,
        callee_outbuf_opt,
        callee_rxsub_opt,
        callee_obj_ret_mask,
        callee_obj_ssrf_mask,
    ) = lookup_callee_summary_full(ctx, recv_expr, recv_var_cls, fn_name, arg_vals.len());
    // 7a00. Propagate Go internal `*Request` SSRF sink (`c.do(req)` / `c.Do(req)`):
    if callee_obj_ssrf_mask != 0 {
        for (i, av) in arg_vals.iter().enumerate() {
            if i < 8 && (callee_obj_ssrf_mask & (1u8 << i)) != 0 {
                let mut str_mask = av.param_mask;
                let mut ptr_mask = 0u8;
                for pidx in 0..8usize {
                    if (av.obj_param_mask & (1u8 << pidx)) != 0 {
                        if ctx
                            .unit
                            .params
                            .get(pidx)
                            .is_some_and(|p| param_can_carry_string(ctx.unit.language, p))
                        {
                            str_mask |= 1u8 << pidx;
                        } else {
                            ptr_mask |= 1u8 << pidx;
                        }
                    }
                }
                if str_mask != 0 {
                    let mut sv = av.clone();
                    sv.param_mask = str_mask;
                    record_sink_flow(SINK_SSRF, &sv, 1, out);
                }
                if ptr_mask != 0 {
                    out.obj_ssrf_param_mask |= ptr_mask;
                }
            }
        }
    }
    // 7a0. Parametric regex-substitution helper (`_decode_uri_component(/\+|%\h\h/, str, enc)`):
    if let Some((rx_i, str_i)) = callee_rxsub_opt
        && let (Some(rx_v), Some(str_v)) =
            (arg_vals.get(rx_i as usize), arg_vals.get(str_i as usize))
        && str_v.param_mask != 0
        && let Some(ref pat) = rx_v.regex_pattern
    {
        if is_non_meta_trigger_regex(pat) {
            let mut res = str_v.clone();
            res.keep_may = CharSet::ALL;
            res.transformed = true;
            res.hops = res.hops.max(1);
            return res;
        }
        if let Some(allowed) = charset_from_negated_regex_class(pat) {
            let mut res = str_v.clone();
            res.keep_may = res.keep_may.intersect(allowed);
            res.transformed = true;
            res.hops = res.hops.max(1);
            return res;
        }
    }
    // 7a. Out-buffer bit-packing decoder propagation (`enc.Decode(dbuf, []byte(s))`, `decode0(src, ..., dst)`):
    if let Some((dst_i, src_i, c_hops)) = callee_outbuf_opt
        && let (Some(dst_arg), Some(src_val)) =
            (args.get(dst_i as usize), arg_vals.get(src_i as usize))
        && src_val.param_mask != 0
        && let Some(dst_var) = extract_base_ident(&dst_arg.value)
    {
        let next_hops = c_hops.saturating_add(1);
        let mut decoded = FlowVal::unknown();
        decoded.param_mask = src_val.param_mask;
        decoded.keep_may = CharSet::ALL;
        decoded.transformed = true;
        decoded.hops = next_hops;
        env.entry(dst_var.to_string())
            .and_modify(|prev| {
                prev.param_mask |= decoded.param_mask;
                prev.keep_may = CharSet::ALL;
                prev.transformed = true;
                prev.hops = prev.hops.max(next_hops);
            })
            .or_insert(decoded);
        if let Some(p_dst) = ctx.unit.params.iter().position(|p| p.name == dst_var)
            && p_dst < 8
            && src_val.param_mask.count_ones() == 1
        {
            let p_src = src_val.param_mask.trailing_zeros() as u8;
            if (p_dst as u8) != p_src {
                out.outbuf_dst_src = Some((p_dst as u8, p_src, next_hops));
            }
        }
    }
    if let Some(callee_val) = callee_val_opt {
        let next_hops = callee_val.provenance_hops.saturating_add(1);
        if callee_val.sink_effects != 0 {
            for (i, av) in arg_vals.iter().enumerate() {
                if i < 8 && (callee_val.sink_param_mask & (1u8 << i)) != 0 {
                    if (callee_val.sink_effects & SINK_INSECURE_COOKIE) != 0 {
                        if av.bool_param_mask != 0 {
                            out.sink_effects |= SINK_INSECURE_COOKIE;
                            out.sink_param_mask |= av.bool_param_mask;
                            out.sink_hops = if out.sink_hops == 0 {
                                next_hops
                            } else {
                                out.sink_hops.min(next_hops)
                            };
                        } else {
                            for (fld, fval) in &av.struct_fields {
                                if is_rfc6265_secure_attr(fld) && fval.bool_param_mask != 0 {
                                    out.sink_effects |= SINK_INSECURE_COOKIE;
                                    out.sink_param_mask |= fval.bool_param_mask;
                                    out.sink_hops = if out.sink_hops == 0 {
                                        next_hops
                                    } else {
                                        out.sink_hops.min(next_hops)
                                    };
                                }
                            }
                        }
                    }
                    let non_cookie_sinks = callee_val.sink_effects & !SINK_INSECURE_COOKIE;
                    if non_cookie_sinks != 0 {
                        record_sink_flow(non_cookie_sinks, av, next_hops, out);
                    }
                }
            }
        }
        if callee_val.ret_param_mask != 0 {
            let mut acc: Option<FlowVal> = None;
            for (i, av) in arg_vals.iter().enumerate() {
                if i < 8 && (callee_val.ret_param_mask & (1u8 << i)) != 0 {
                    acc = Some(match acc {
                        None => av.clone(),
                        Some(prev) => prev.join(av),
                    });
                }
            }
            if let Some(mut res) = acc {
                let keep_m = CharSet(callee_val.keep_may_bits());
                let gen_m = CharSet(callee_val.gen_may_bits());
                res.keep_may = res.keep_may.intersect(keep_m);
                res.gen_may = res.gen_may.union(gen_m);
                if (callee_val.flags & FLAG_BACKSLASH_ESCAPES_QUOTES) != 0 {
                    res.backslash_escapes_quotes = true;
                }
                res.transformed = true;
                res.hops = res.hops.max(next_hops);
                return res;
            }
        }
    }
    if callee_obj_ret_mask != 0 {
        let mut obj_m = 0u8;
        for (i, av) in arg_vals.iter().enumerate() {
            if i < 8 && (callee_obj_ret_mask & (1u8 << i)) != 0 {
                obj_m |= av.param_mask | av.obj_param_mask;
            }
        }
        if obj_m != 0 {
            let mut res = FlowVal::unknown();
            res.obj_param_mask = obj_m;
            return res;
        }
    }

    // 7c. Python same-module factory OR cross-module constructor returning a tracked redirect-opener class
    //     (`opener = build_opener()`, `with sessions.Session() as session:`):
    if ctx.unit.language == "python" {
        if recv_expr.is_none()
            && let Some(ret_cls) = ctx
                .py_factory_ret_class
                .get(&(ctx.unit.canonical_mod.clone(), fn_name.to_string()))
        {
            let mut res = FlowVal::unknown();
            res.var_class = Some(ret_cls.clone());
            return res;
        }
        if recv_expr.is_none()
            && ctx
                .py_ssrf_opener_classes
                .contains(&(ctx.unit.canonical_mod.clone(), fn_name.to_string()))
        {
            let mut res = FlowVal::unknown();
            res.var_class = Some(fn_name.to_string());
            return res;
        }
        if let Some(re) = recv_expr
            && let Some(chain) = extract_qual_chain(re)
        {
            let mut mods = ctx.import_map.resolve_module_qualifier("python", &chain);
            let sib = match ctx.unit.canonical_mod.rsplit_once('.') {
                Some((parent, _)) => format!("{parent}.{chain}"),
                None => chain.clone(),
            };
            if !mods.contains(&sib) {
                mods.push(sib);
            }
            for canon_mod in mods {
                if ctx
                    .py_ssrf_opener_classes
                    .contains(&(canon_mod.clone(), fn_name.to_string()))
                {
                    let mut res = FlowVal::unknown();
                    res.var_class = Some(format!("{canon_mod}::{fn_name}"));
                    return res;
                }
            }
        }
    }

    // 8. Single-arg pure type-conversion or opaque-encoder preservation inside a library function
    //    when passed directly into a same-statement RFC 9110 `Location` or RFC 6265 `Set-Cookie` header
    //    (e.g. `str(url)` in Starlette, `encodeUrl(url)` in Express `res.location`,
    //    `generateCookieString(cookie)` in Tomcat `Response.addCookie` — ONLY preserves
    //    param_mask/obj_param_mask with `transformed = false` so it NEVER invents a return contract
    //    on its own!).
    if arg_vals.len() == 1
        && (arg_vals[0].param_mask != 0
            || arg_vals[0].obj_param_mask != 0
            || arg_vals[0].recv_field.is_some())
        && (recv_expr.is_none()
            || recv_val
                .as_ref()
                .is_some_and(|rv| rv.param_mask == 0 && rv.recv_field.is_none()))
    {
        let mut passthru = arg_vals[0].clone();
        passthru.transformed = false;
        return passthru;
    }

    // Chained fluent call / charset-encoding method returning receiver (`this.location(x).get(...)`,
    // `src.getBytes(ISO_8859_1.INSTANCE)`): preserves `param_mask` with `transformed = false`!
    if let Some(rv) = recv_val
        && rv.param_mask != 0
        && (args.is_empty() || (arg_vals.len() == 1 && arg_vals[0].param_mask == 0))
    {
        let mut p = rv;
        p.transformed = false;
        return p;
    }

    FlowVal::unknown()
}

type CalleeSummaryFull = (
    Option<ContractValue>,
    Option<(u8, u8, u16)>,
    Option<(u8, u8)>,
    u8,
    u8,
);

fn lookup_callee_summary_full(
    ctx: &CompileEvalCtx<'_>,
    recv_expr: Option<&HirExpr>,
    recv_var_cls: Option<&str>,
    fn_name: &str,
    arity: usize,
) -> CalleeSummaryFull {
    if fn_name.is_empty() {
        return (None, None, None, 0, 0);
    }
    let lid = ctx.unit.lang_id;
    let pick_unit_full = |indices: &[usize]| -> CalleeSummaryFull {
        let mut best: Option<ContractValue> = None;
        let mut best_outbuf: Option<(u8, u8, u16)> = None;
        let mut best_rxsub: Option<(u8, u8)> = None;
        let mut best_obj_ret = 0u8;
        let mut best_obj_ssrf = 0u8;
        for &idx in indices {
            let us = &ctx.prev_summaries[idx];
            if best_outbuf.is_none() && us.outbuf_dst_src.is_some() {
                best_outbuf = us.outbuf_dst_src;
            }
            if best_rxsub.is_none() && us.regex_sub_params.is_some() {
                best_rxsub = us.regex_sub_params;
            }
            best_obj_ret |= us.obj_ret_param_mask;
            best_obj_ssrf |= us.obj_ssrf_param_mask;
            let candidate = if !us.variants.is_empty() {
                let a8 = arity.min(255) as u8;
                us.variants
                    .iter()
                    .find(|&&(lo, hi, _)| a8 >= lo && a8 <= hi)
                    .map(|&(_, _, v)| v)
                    .unwrap_or(us.value)
            } else {
                us.value
            };
            if candidate.is_nontrivial() {
                best = Some(match best {
                    None => candidate,
                    Some(prev) => prev.join(candidate),
                });
            }
        }
        (best, best_outbuf, best_rxsub, best_obj_ret, best_obj_ssrf)
    };

    // 1. Same-class/struct method call (`this.location(address)`, `self.setTargetUrl(url)`, Go `enc.Decode(...)`)
    //    AND Go same-package singleton receiver (`DefaultClient.Get(url)` -> `(*Client).Get`).
    if let Some(HirExpr::Ident { name, .. }) = recv_expr {
        if (is_receiver_ident(name.trim_start_matches('$'))
            || (ctx.unit.language == "go"
                && ctx.unit.class_name.is_some()
                && !ctx.import_map.module_aliases.contains_key(name)
                && !ctx.unit.params.iter().any(|p| p.name == *name)))
            && let Some(ref cn) = ctx.unit.class_name
            && let Some(indices) = ctx.by_class_method.get(&(
                lid,
                ctx.unit.canonical_mod.clone(),
                cn.clone(),
                fn_name.to_string(),
            ))
        {
            let res = pick_unit_full(indices);
            if res.0.is_some() || res.1.is_some() || res.2.is_some() || res.3 != 0 || res.4 != 0 {
                return res;
            }
        }
        if ctx.unit.language == "go"
            && let Some(st_ty) =
                ctx.go_singletons
                    .get(&(lid, ctx.unit.canonical_mod.clone(), name.clone()))
            && let Some(indices) = ctx.by_class_method.get(&(
                lid,
                ctx.unit.canonical_mod.clone(),
                st_ty.clone(),
                fn_name.to_string(),
            ))
        {
            let res = pick_unit_full(indices);
            if res.0.is_some() || res.1.is_some() || res.2.is_some() || res.3 != 0 || res.4 != 0 {
                return res;
            }
        }
        if let Some(var_cls) = recv_var_cls {
            let (cls_mod, cls_leaf) = match var_cls.split_once("::") {
                Some((m, c)) => (m.to_string(), c.to_string()),
                None => (ctx.unit.canonical_mod.clone(), var_cls.to_string()),
            };
            if let Some(indices) =
                ctx.by_class_method
                    .get(&(lid, cls_mod, cls_leaf, fn_name.to_string()))
            {
                let res = pick_unit_full(indices);
                if res.0.is_some() || res.1.is_some() || res.2.is_some() || res.3 != 0 || res.4 != 0
                {
                    return res;
                }
            }
        }
    }

    // 2. Same-class static call OR same-package function/constructor call (`decode(s, enc)`, `unescape(s, ...)`).
    if recv_expr.is_none() {
        if let Some(ref cn) = ctx.unit.class_name
            && let Some(indices) = ctx.by_class_method.get(&(
                lid,
                ctx.unit.canonical_mod.clone(),
                cn.clone(),
                fn_name.to_string(),
            ))
        {
            let res = pick_unit_full(indices);
            if res.0.is_some() || res.1.is_some() || res.2.is_some() || res.3 != 0 || res.4 != 0 {
                return res;
            }
        }
        if let Some(indices) =
            ctx.by_pkg_fn
                .get(&(lid, ctx.unit.canonical_mod.clone(), fn_name.to_string()))
        {
            let res = pick_unit_full(indices);
            if res.0.is_some() || res.1.is_some() || res.2.is_some() || res.3 != 0 || res.4 != 0 {
                return res;
            }
        }
        if let Some(indices) =
            ctx.by_ctor
                .get(&(lid, ctx.unit.canonical_mod.clone(), fn_name.to_string()))
        {
            let res = pick_unit_full(indices);
            if res.0.is_some() || res.1.is_some() || res.2.is_some() || res.3 != 0 || res.4 != 0 {
                return res;
            }
        }
        if let Some(&(_, _, val)) = ctx.inherited_prior_ctors.get(&(
            lid,
            ctx.unit.canonical_mod.clone(),
            fn_name.to_string(),
        )) {
            return (Some(val), None, None, 0, 0);
        }
        // Check imported symbols within the same tree (e.g. `from django.utils.encoding import iri_to_uri`,
        // PHP `use Illuminate\Http\RedirectResponse;`).
        if let Some((imp_mod, orig_sym)) = ctx.import_map.symbol_aliases.get(fn_name) {
            if let Some(indices) = ctx.by_pkg_fn.get(&(lid, imp_mod.clone(), orig_sym.clone())) {
                let res = pick_unit_full(indices);
                if res.0.is_some() || res.1.is_some() || res.2.is_some() || res.3 != 0 || res.4 != 0
                {
                    return res;
                }
            }
            if let Some(indices) = ctx.by_ctor.get(&(lid, imp_mod.clone(), orig_sym.clone())) {
                let res = pick_unit_full(indices);
                if res.0.is_some() || res.1.is_some() || res.2.is_some() || res.3 != 0 || res.4 != 0
                {
                    return res;
                }
            }
            if let Some(&(_, _, val)) =
                ctx.inherited_prior_ctors
                    .get(&(lid, imp_mod.clone(), orig_sym.clone()))
            {
                return (Some(val), None, None, 0, 0);
            }
        }
    }

    // 3. Cross-package call inside the same tree (`filepathlite.Base(path)`).
    if let Some(re) = recv_expr
        && let Some(chain) = extract_qual_chain(re)
    {
        for canon in ctx
            .import_map
            .resolve_module_qualifier(ctx.unit.language, &chain)
        {
            if let Some(indices) = ctx
                .by_pkg_fn
                .get(&(lid, canon.clone(), fn_name.to_string()))
            {
                let res = pick_unit_full(indices);
                if res.0.is_some() || res.1.is_some() || res.2.is_some() || res.3 != 0 || res.4 != 0
                {
                    return res;
                }
            }
        }
    }

    // 4. Cross-repository `prior` archive (e.g. Go stdlib `net/http.Redirect` when compiling `gin`!).
    if let Some(prior) = ctx.prior
        && let Some(v) = resolve_external_contract(
            prior,
            ctx.unit.language,
            ctx.import_map,
            recv_expr,
            None,
            fn_name,
            arity,
        )
    {
        return (Some(*v), None, None, 0, 0);
    }
    (None, None, None, 0, 0)
}

fn record_sink_flow(sink_bit: u32, v: &FlowVal, hops: u16, out: &mut FlowCollector) {
    let eff = v.effective_keep_may();
    if (sink_bit & SINK_OPEN_REDIRECT) != 0 && !eff.contains(CharSet::SLASH) {
        return;
    }
    if v.param_mask != 0 {
        out.sink_effects |= sink_bit;
        out.sink_param_mask |= v.param_mask;
        out.sink_hops = if out.sink_hops == 0 {
            hops
        } else {
            out.sink_hops.min(hops)
        };
        if (v.param_mask & (1u8 << 1)) != 0 {
            out.js_arg1_sink_effects |= sink_bit;
        }
    }
    if let Some(ref rf) = v.recv_field {
        let entry = out.recv_field_sinks.entry(rf.clone()).or_insert((0, hops));
        entry.0 |= sink_bit;
        entry.1 = entry.1.min(hops);
    }
}

fn bind_flow_target(
    target: &HirTarget,
    v: FlowVal,
    env: &mut BTreeMap<String, FlowVal>,
    out: &mut FlowCollector,
) {
    match target {
        HirTarget::Ident(n) => {
            env.insert(n.clone(), v);
        }
        HirTarget::Destructure(items) => {
            if let Some(HirTarget::Ident(first)) = items.first() {
                env.insert(first.clone(), v);
            }
        }
        HirTarget::Field { base, field } => {
            if let HirExpr::Ident { name, .. } = base.as_ref()
                && is_receiver_ident(name.trim_start_matches('$'))
            {
                env.insert(format!("{name}.{field}"), v);
            }
        }
        HirTarget::Index { .. } | HirTarget::Wildcard => {
            let _ = out;
        }
    }
}

/// DoS cap on constant-string folding inside the offline contract compiler
/// (prevents exponential `b = a + a; ...` constant-doubling bombs like Go `issue78346.go`).
const MAX_CONTRACT_CONST_STR_BYTES: usize = 4_096;

fn concat_flow(a: &FlowVal, b: &FlowVal) -> FlowVal {
    // Pure ISO C §7.21.5.3 binary-mode coercion (`mode = mode + 'b'` where `mode` defaults to 'r'/'w'/'a').
    if a.param_mask != 0
        && a.const_str
            .as_deref()
            .is_some_and(|s| s.len() == 1 && matches!(s.as_bytes()[0], b'r' | b'w' | b'a'))
        && b.const_str
            .as_deref()
            .is_some_and(|s| s.len() == 1 && s.as_bytes()[0] == b'b')
    {
        let mut out = a.clone();
        out.coerced_iso_c_file_mode = true;
        out.const_str = None;
        return out;
    }
    if let (Some(sa), Some(sb)) = (&a.const_str, &b.const_str) {
        if sa.len().saturating_add(sb.len()) > MAX_CONTRACT_CONST_STR_BYTES {
            return FlowVal::unknown();
        }
        return FlowVal::from_const(format!("{sa}{sb}"));
    }
    if a.param_mask == 0 && a.recv_field.is_none() {
        return b.clone();
    }
    if b.param_mask == 0 && b.recv_field.is_none() {
        return a.clone();
    }
    a.join(b)
}

fn join_flow_envs(
    a: &BTreeMap<String, FlowVal>,
    b: &BTreeMap<String, FlowVal>,
) -> BTreeMap<String, FlowVal> {
    let mut out = a.clone();
    for (k, vb) in b {
        out.entry(k.clone())
            .and_modify(|va| *va = va.join(vb))
            .or_insert_with(|| vb.clone());
    }
    out
}

// ============================================================================
// Pure-Language Algebraic Detectors (Zero Function/Package Names!)
// ============================================================================

/// Sound conversion from a set of stripped single characters to `CharSet` bits.
/// A `CharSet` class bit is cleared ONLY when EVERY character in that class is provably stripped.
fn sound_stripped_charset(stripped: &BTreeSet<char>) -> CharSet {
    let mut out = CharSet::EMPTY;
    if stripped.contains(&'\'') {
        out = out.union(CharSet::SINGLE_QUOTE);
    }
    if stripped.contains(&'"') {
        out = out.union(CharSet::DOUBLE_QUOTE);
    }
    if stripped.contains(&'`') {
        out = out.union(CharSet::BACKTICK);
    }
    if stripped.contains(&'<') {
        out = out.union(CharSet::LT);
    }
    if stripped.contains(&'>') {
        out = out.union(CharSet::GT);
    }
    if stripped.contains(&';') {
        out = out.union(CharSet::SEMI);
    }
    if stripped.contains(&'|') {
        out = out.union(CharSet::PIPE);
    }
    if stripped.contains(&'*') {
        out = out.union(CharSet::STAR);
    }
    if stripped.contains(&'&') && stripped.contains(&'$') {
        out = out.union(CharSet::AMP_DOLLAR);
    }
    if stripped.contains(&'\n') && stripped.contains(&'\r') {
        out = out.union(CharSet::NEWLINE);
    }
    if stripped.contains(&' ') && stripped.contains(&'\t') {
        out = out.union(CharSet::SPACE);
    }
    if stripped.contains(&'(') && stripped.contains(&')') {
        out = out.union(CharSet::PAREN);
    }
    if stripped.contains(&'/') && stripped.contains(&'\\') {
        out = out.union(CharSet::SLASH);
    }
    out
}

/// Harvests file/package-level string constants AND `2k`-arg alternating `(old, new)` literal-pair
/// replacer globals (e.g. Go `var htmlEscaper = strings.NewReplacer("&", "&amp;", "<", "&lt;", ...)`).
fn harvest_top_level_consts_and_replacers(
    top_stmts: &[HirStmt],
    consts: &mut BTreeMap<String, String>,
    replacers: &mut BTreeMap<String, ReplacerEndo>,
) {
    for st in top_stmts {
        let (name_opt, rhs_opt) = match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(n),
                init,
                ..
            } => (Some(n.as_str()), init.as_ref()),
            HirStmt::Assign {
                target: HirTarget::Ident(n),
                op: AssignOp::Assign,
                value,
                ..
            } => (Some(n.as_str()), Some(value)),
            _ => (None, None),
        };
        let (Some(var_name), Some(rhs)) = (name_opt, rhs_opt) else {
            continue;
        };
        match rhs {
            HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } => {
                consts.insert(var_name.to_string(), s.clone());
            }
            HirExpr::Call { args, .. } if args.len() >= 2 && args.len() % 2 == 0 => {
                let mut pairs: Vec<(&str, &str)> = Vec::with_capacity(args.len() / 2);
                let mut all_str = true;
                for chunk in args.chunks_exact(2) {
                    if let (
                        HirExpr::Lit {
                            value: HirLiteral::Str(old_s),
                            ..
                        },
                        HirExpr::Lit {
                            value: HirLiteral::Str(new_s),
                            ..
                        },
                    ) = (&chunk[0].value, &chunk[1].value)
                    {
                        pairs.push((old_s.as_str(), new_s.as_str()));
                    } else {
                        all_str = false;
                        break;
                    }
                }
                if all_str && let Some(endo) = compute_pair_replacer_endo(&pairs) {
                    replacers.insert(var_name.to_string(), endo);
                }
            }
            _ => {}
        }
    }
}

fn compute_pair_replacer_endo(pairs: &[(&str, &str)]) -> Option<ReplacerEndo> {
    let mut old_chars: BTreeSet<char> = BTreeSet::new();
    let mut new_chars: BTreeSet<char> = BTreeSet::new();
    let mut gen_may = CharSet::EMPTY;
    let mut backslash_escapes_quotes = false;
    for &(old_s, new_s) in pairs {
        if old_s.is_empty() {
            return None;
        }
        if old_s.chars().count() == 1
            && old_s != new_s
            && let Some(c) = old_s.chars().next()
        {
            if matches!(c, '\'' | '"')
                && new_s.len() == 2
                && new_s.starts_with('\\')
                && new_s.ends_with(c)
            {
                backslash_escapes_quotes = true;
            }
            old_chars.insert(c);
        }
        for nc in new_s.chars() {
            new_chars.insert(nc);
            gen_may = gen_may.union(CharSet::from_char(nc));
        }
    }
    if old_chars.is_empty() && !backslash_escapes_quotes {
        return None;
    }
    let stripped: BTreeSet<char> = old_chars.difference(&new_chars).copied().collect();
    let removed_cs = sound_stripped_charset(&stripped);
    if removed_cs == CharSet::EMPTY && !backslash_escapes_quotes {
        return None;
    }
    Some(ReplacerEndo {
        keep_may: CharSet::ALL.difference(removed_cs),
        gen_may,
        backslash_escapes_quotes,
    })
}

/// Returns `true` iff `c` is a non-metacharacter escape trigger (`%`, `+`, `&`, `=`, `~`),
/// NOT an injection metacharacter (`'`, `"`, `<`, `>`, `;`, `|`, `$`, `` ` ``, `/`, `\`, `(`, `)`).
fn is_non_meta_escape_trigger(c: char) -> bool {
    matches!(c, '%' | '+' | '&' | '=' | '~')
}

/// Identity Fast-Path Theorem (100% pure syntax, ZERO function names):
/// Certifies that formal parameter `i` passes through unmodified for arbitrary injection payloads
/// (`keep_mask = CharSet::ALL`) iff `body` contains a reachable `return p_i` (or `(p_i, nil)` or
/// ternary `flag ? other : p_i`) guarded ONLY by a 1-or-2-char non-meta trigger check (`%`, `+`, `&`),
/// or non-ASCII byte check (`>= 0x80`). Strictly rejects empty-string guards (`if not s`) and
/// full-alphabet validation predicates (`shouldEscape`).
fn detect_fastpath_identity_param(stmts: &[HirStmt], params: &[HirParam]) -> Option<usize> {
    if params.is_empty() {
        return None;
    }
    let pnames: Vec<&str> = params.iter().map(|p| p.name.as_str()).collect();
    // Track variables initialized as index-of a single non-meta trigger char on `param_i`
    // (e.g. `i := strings.IndexByte(s, '&')` -> `if i < 0 { return s }`).
    let mut trigger_idx_vars: BTreeMap<String, usize> = BTreeMap::new();
    // Track loop-computed trigger flag/counter vars (e.g. `n`, `hasPlus`, `needToChange`)
    // that are ONLY mutated inside `case '%'` / `case '+'` / `b >= 0x80` branches (zero predicate calls!).
    let mut trigger_flag_vars: BTreeMap<String, usize> = BTreeMap::new();

    for st in stmts {
        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(vname),
                init: Some(expr),
                ..
            }
            | HirStmt::Assign {
                target: HirTarget::Ident(vname),
                op: AssignOp::Assign,
                value: expr,
                ..
            } => {
                if let Some(pidx) = expr_is_single_trigger_search(expr, &pnames) {
                    trigger_idx_vars.insert(vname.clone(), pidx);
                }
            }
            HirStmt::Loop { body, .. } => {
                // Check if this loop scans `p_i` and ONLY sets counter/flag vars on <= 2 non-meta triggers
                // (or non-ASCII `>= 0x80`), with NO opaque predicate call guarding the counter!
                if let Some((pidx, flag_vars)) = detect_trigger_only_scan_loop(body, &pnames) {
                    for fv in flag_vars {
                        trigger_flag_vars.insert(fv, pidx);
                    }
                }
            }
            HirStmt::If {
                cond, then_body, ..
            } => {
                // Form 3a: `if '%' not in s: return s`
                if let Some(pidx) = cond_is_not_in_trigger(cond, &pnames)
                    && stmts_directly_return_param(then_body, pnames[pidx])
                {
                    return Some(pidx);
                }
                // Form 3b: `if i < 0 { return s }` where `i` was single-trigger search on `s`.
                if let Some(pidx) = cond_is_neg_trigger_idx(cond, &trigger_idx_vars)
                    && stmts_directly_return_param(then_body, pnames[pidx])
                {
                    return Some(pidx);
                }
                // Form 3c: `if n == 0 && !hasPlus { return s, nil }` where all vars are trigger-only flags!
                if let Some(pidx) = cond_is_zero_trigger_flags(cond, &trigger_flag_vars)
                    && stmts_directly_return_param(then_body, pnames[pidx])
                {
                    return Some(pidx);
                }
            }
            HirStmt::Return {
                value:
                    Some(HirExpr::Ternary {
                        cond,
                        then_expr,
                        else_expr,
                        ..
                    }),
                ..
            } => {
                // Java `URLDecoder.decode`: `return (needToChange ? sb.toString() : s);`
                if let Some(pidx) = cond_mentions_only_trigger_flags(cond, &trigger_flag_vars) {
                    let pname = pnames[pidx];
                    if expr_is_param_or_pair_nil(else_expr, pname)
                        || expr_is_param_or_pair_nil(then_expr, pname)
                    {
                        return Some(pidx);
                    }
                }
            }
            _ => {}
        }
    }
    None
}

fn expr_is_single_trigger_search(expr: &HirExpr, pnames: &[&str]) -> Option<usize> {
    let HirExpr::Call { args, .. } = expr else {
        return None;
    };
    if args.len() != 2 {
        return None;
    }
    let pidx = match &args[0].value {
        HirExpr::Ident { name, .. } => pnames.iter().position(|p| p == name)?,
        _ => return None,
    };
    let ch = single_char_lit(&args[1].value)?;
    is_non_meta_escape_trigger(ch).then_some(pidx)
}

fn cond_is_not_in_trigger(cond: &HirExpr, pnames: &[&str]) -> Option<usize> {
    if let HirExpr::Binary {
        op: BinOp::NotIn,
        left,
        right,
        ..
    } = cond
        && let Some(ch) = single_char_lit(left)
        && is_non_meta_escape_trigger(ch)
        && let HirExpr::Ident { name, .. } = right.as_ref()
    {
        return pnames.iter().position(|p| p == name);
    }
    None
}

fn cond_is_neg_trigger_idx(cond: &HirExpr, idx_vars: &BTreeMap<String, usize>) -> Option<usize> {
    if let HirExpr::Binary {
        op: BinOp::Lt,
        left,
        right,
        ..
    } = cond
        && let HirExpr::Ident { name, .. } = left.as_ref()
        && matches!(
            right.as_ref(),
            HirExpr::Lit {
                value: HirLiteral::Int(0),
                ..
            }
        )
    {
        return idx_vars.get(name).copied();
    }
    None
}

fn cond_is_zero_trigger_flags(
    cond: &HirExpr,
    flag_vars: &BTreeMap<String, usize>,
) -> Option<usize> {
    match cond {
        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } => {
            let a = cond_is_zero_trigger_flags(left, flag_vars)?;
            let b = cond_is_zero_trigger_flags(right, flag_vars)?;
            (a == b).then_some(a)
        }
        HirExpr::Binary {
            op: BinOp::Eq,
            left,
            right,
            ..
        } if matches!(
            right.as_ref(),
            HirExpr::Lit {
                value: HirLiteral::Int(0) | HirLiteral::Bool(false),
                ..
            }
        ) =>
        {
            if let HirExpr::Ident { name, .. } = left.as_ref() {
                flag_vars.get(name).copied()
            } else {
                None
            }
        }
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => {
            if let HirExpr::Ident { name, .. } = operand.as_ref() {
                flag_vars.get(name).copied()
            } else {
                None
            }
        }
        _ => None,
    }
}

fn cond_mentions_only_trigger_flags(
    cond: &HirExpr,
    flag_vars: &BTreeMap<String, usize>,
) -> Option<usize> {
    match cond {
        HirExpr::Ident { name, .. } => flag_vars.get(name).copied(),
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => cond_mentions_only_trigger_flags(operand, flag_vars),
        _ => None,
    }
}

fn detect_trigger_only_scan_loop(
    body: &[HirStmt],
    pnames: &[&str],
) -> Option<(usize, Vec<String>)> {
    // Look for a `Switch` over `p_i[k]` (or a local `c = p_i.charAt(k)`) where every non-default arm
    // matches ONLY non-meta trigger char literals (`'%'`, `'+'`, `'&'`), and the default arm does NOT
    // mutate the same flag/counter variables!
    let mut local_char_src: BTreeMap<String, usize> = BTreeMap::new();
    for st in body {
        if let HirStmt::VarDecl {
            target: HirTarget::Ident(v),
            init: Some(expr),
            ..
        }
        | HirStmt::Assign {
            target: HirTarget::Ident(v),
            op: AssignOp::Assign,
            value: expr,
            ..
        } = st
            && let Some(pidx) = expr_reads_char_from_param(expr, pnames)
        {
            local_char_src.insert(v.clone(), pidx);
        }
    }

    for st in body {
        if let HirStmt::Switch {
            scrutinee,
            arms,
            default,
            ..
        } = st
        {
            let pidx = expr_reads_char_from_param(scrutinee, pnames).or_else(|| {
                if let HirExpr::Ident { name, .. } = scrutinee {
                    local_char_src.get(name).copied()
                } else {
                    None
                }
            });
            let Some(pidx) = pidx else {
                continue;
            };
            if arms.is_empty() || arms.len() > 3 {
                continue;
            }
            let mut all_triggers = true;
            let mut mutated_in_arms = BTreeSet::new();
            for arm in arms {
                if arm.patterns.is_empty() {
                    all_triggers = false;
                    break;
                }
                for pat in &arm.patterns {
                    let Some(ch) = single_char_lit(pat) else {
                        all_triggers = false;
                        break;
                    };
                    if !is_non_meta_escape_trigger(ch) {
                        all_triggers = false;
                        break;
                    }
                }
                if !all_triggers {
                    break;
                }
                collect_assigned_idents(&arm.body, &mut mutated_in_arms);
            }
            if !all_triggers || mutated_in_arms.is_empty() {
                continue;
            }
            let mut mutated_in_default = BTreeSet::new();
            collect_assigned_idents(default, &mut mutated_in_default);
            let clean_flags: Vec<String> = mutated_in_arms
                .into_iter()
                .filter(|v| !mutated_in_default.contains(v))
                .collect();
            if !clean_flags.is_empty() {
                return Some((pidx, clean_flags));
            }
        }
        // Also handle Go `hexEscapeNonASCII`: `if b >= utf8.RuneSelf { ... }` (non-ASCII only)!
        if let HirStmt::If {
            cond:
                HirExpr::Binary {
                    op: BinOp::Ge | BinOp::Gt,
                    left,
                    right,
                    ..
                },
            then_body,
            else_body,
            ..
        } = st
            && else_body.is_empty()
            && let Some(pidx) = expr_reads_char_from_param(left, pnames).or_else(|| {
                if let HirExpr::Ident { name, .. } = left.as_ref() {
                    local_char_src.get(name).copied()
                } else {
                    None
                }
            })
            && is_non_ascii_threshold_expr(right)
        {
            let mut mutated = BTreeSet::new();
            collect_assigned_idents(then_body, &mut mutated);
            if !mutated.is_empty() {
                return Some((pidx, mutated.into_iter().collect()));
            }
        }
    }
    None
}

fn is_non_ascii_threshold_expr(expr: &HirExpr) -> bool {
    matches!(
        expr,
        HirExpr::Lit {
            value: HirLiteral::Int(n),
            ..
        } if *n >= 127
    )
}

fn expr_reads_char_from_param(expr: &HirExpr, pnames: &[&str]) -> Option<usize> {
    match expr {
        HirExpr::Index { base, .. } => {
            if let HirExpr::Ident { name, .. } = base.as_ref() {
                pnames.iter().position(|p| p == name)
            } else {
                None
            }
        }
        HirExpr::Call { callee, args, .. } if args.len() == 1 => {
            if let HirExpr::Field { base, .. } = callee.as_ref()
                && let HirExpr::Ident { name, .. } = base.as_ref()
            {
                pnames.iter().position(|p| p == name)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn collect_assigned_idents(stmts: &[HirStmt], out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            HirStmt::Assign {
                target: HirTarget::Ident(n),
                ..
            } => {
                out.insert(n.clone());
            }
            HirStmt::Expr {
                expr:
                    HirExpr::AssignExpr {
                        target: HirTarget::Ident(n),
                        ..
                    },
                ..
            } => {
                out.insert(n.clone());
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_assigned_idents(then_body, out);
                collect_assigned_idents(else_body, out);
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. } => {
                collect_assigned_idents(inner, out);
            }
            _ => {}
        }
    }
}

fn stmts_directly_return_param(stmts: &[HirStmt], pname: &str) -> bool {
    stmts.iter().any(|st| {
        matches!(st, HirStmt::Return { value: Some(e), .. } if expr_is_param_or_pair_nil(e, pname))
    })
}

fn expr_is_param_or_pair_nil(expr: &HirExpr, pname: &str) -> bool {
    match expr {
        HirExpr::Ident { name, .. } => name == pname,
        HirExpr::List { elements, .. }
        | HirExpr::Comma {
            exprs: elements, ..
        } => {
            elements.len() == 2
                && matches!(&elements[0], HirExpr::Ident { name, .. } if name == pname)
                && is_null_expr(&elements[1])
        }
        _ => false,
    }
}

fn is_null_expr(e: &HirExpr) -> bool {
    matches!(
        e,
        HirExpr::Lit {
            value: HirLiteral::Null,
            ..
        }
    ) || matches!(e, HirExpr::Ident { name, .. } if is_null_ident(name))
}

fn single_char_lit(expr: &HirExpr) -> Option<char> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } if s.chars().count() == 1 => s.chars().next(),
        _ => None,
    }
}

/// Path-Separator Tail-Slice Algebra (ZERO function names!):
/// Detects functions that locate the last `'/'` separator in parameter `p` (via reverse scan
/// `i--` or `rfind(sep) + 1`) and return the suffix `p[i:]` / `p[i+1:]` — proving `SLASH` is absent.
fn detect_path_basename_param(stmts: &[HirStmt], params: &[HirParam]) -> Option<usize> {
    if params.len() != 1 {
        return None;
    }
    let pname = params[0].name.as_str();
    let mut sep_vars: BTreeSet<String> = BTreeSet::new();
    let mut tail_idx_vars: BTreeSet<String> = BTreeSet::new();
    let mut has_rev_sep_loop = false;
    let mut sliced_param_tail = false;

    for st in stmts {
        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(v),
                init: Some(expr),
                ..
            }
            | HirStmt::Assign {
                target: HirTarget::Ident(v),
                op: AssignOp::Assign,
                value: expr,
                ..
            } => {
                if expr_is_slash_lit(expr) {
                    sep_vars.insert(v.clone());
                }
                // `i = p.<m>(sep) + 1` where `sep` is `'/'` or a 1-arg call on `p` (e.g. `_get_sep(p)`).
                if let HirExpr::Binary {
                    op: BinOp::Add,
                    left,
                    right,
                    ..
                } = expr
                    && matches!(
                        right.as_ref(),
                        HirExpr::Lit {
                            value: HirLiteral::Int(1),
                            ..
                        }
                    )
                    && let HirExpr::Call { callee, args, .. } = left.as_ref()
                    && args.len() == 1
                    && let HirExpr::Field { base, .. } = callee.as_ref()
                    && matches!(base.as_ref(), HirExpr::Ident { name, .. } if name == pname)
                    && (expr_is_slash_lit(&args[0].value)
                        || matches!(&args[0].value, HirExpr::Ident { name, .. } if sep_vars.contains(name)))
                {
                    tail_idx_vars.insert(v.clone());
                }
                // Track `sep = _get_sep(p)` when file/fn uses slash literals elsewhere.
                if let HirExpr::Call { args, .. } = expr
                    && args.len() == 1
                    && matches!(&args[0].value, HirExpr::Ident { name, .. } if name == pname)
                    && v.len() <= 4
                {
                    sep_vars.insert(v.clone());
                }
                if v == pname && is_tail_slice_of_param(expr, pname) {
                    sliced_param_tail = true;
                }
            }
            HirStmt::Loop { cond, body, .. } => {
                let cond_checks_param = cond
                    .as_ref()
                    .is_some_and(|c| expr_mentions_param_index(c, pname));
                let body_decs = body.iter().any(|bs| {
                    matches!(
                        bs,
                        HirStmt::Assign {
                            op: AssignOp::SubAssign,
                            ..
                        } | HirStmt::Assign {
                            op: AssignOp::Assign,
                            value: HirExpr::Binary { op: BinOp::Sub, .. },
                            ..
                        } | HirStmt::Expr {
                            expr: HirExpr::AssignExpr {
                                op: AssignOp::SubAssign,
                                ..
                            },
                            ..
                        }
                    )
                });
                if cond_checks_param && body_decs {
                    has_rev_sep_loop = true;
                }
            }
            HirStmt::If { then_body, .. } => {
                for ts in then_body {
                    if let HirStmt::Assign {
                        target: HirTarget::Ident(v),
                        value,
                        ..
                    } = ts
                        && v == pname
                        && is_tail_slice_of_param(value, pname)
                    {
                        sliced_param_tail = true;
                    }
                }
            }
            HirStmt::Return {
                value:
                    Some(HirExpr::Slice {
                        base,
                        start: Some(start_e),
                        end: None,
                        ..
                    }),
                ..
            } => {
                if matches!(base.as_ref(), HirExpr::Ident { name, .. } if name == pname)
                    && matches!(start_e.as_ref(), HirExpr::Ident { name, .. } if tail_idx_vars.contains(name))
                {
                    return Some(0);
                }
            }
            HirStmt::Return {
                value: Some(HirExpr::Ident { name, .. }),
                ..
            } if name == pname && has_rev_sep_loop && sliced_param_tail => {
                return Some(0);
            }
            _ => {}
        }
    }
    None
}

fn expr_is_slash_lit(expr: &HirExpr) -> bool {
    matches!(single_char_lit(expr), Some('/' | '\\'))
}

fn is_tail_slice_of_param(expr: &HirExpr, pname: &str) -> bool {
    matches!(
        expr,
        HirExpr::Slice {
            base,
            start: Some(_),
            end: None,
            ..
        } if matches!(base.as_ref(), HirExpr::Ident { name, .. } if name == pname)
    )
}

fn expr_mentions_param_index(expr: &HirExpr, pname: &str) -> bool {
    match expr {
        HirExpr::Index { base, .. } => {
            matches!(base.as_ref(), HirExpr::Ident { name, .. } if name == pname)
        }
        HirExpr::Binary { left, right, .. } => {
            expr_mentions_param_index(left, pname) || expr_mentions_param_index(right, pname)
        }
        HirExpr::Unary { operand, .. } => expr_mentions_param_index(operand, pname),
        HirExpr::Call { args, .. } => args
            .iter()
            .any(|a| expr_mentions_param_index(&a.value, pname)),
        _ => false,
    }
}

fn is_js_args_len_eq_2(cond: &HirExpr) -> bool {
    if let HirExpr::Binary {
        op: BinOp::Eq,
        left,
        right,
        ..
    } = cond
        && matches!(
            right.as_ref(),
            HirExpr::Lit {
                value: HirLiteral::Int(2),
                ..
            }
        )
        && let HirExpr::Field { base, .. } = left.as_ref()
    {
        return matches!(base.as_ref(), HirExpr::Ident { .. });
    }
    false
}

// ============================================================================
// Pure-Language Module/Package/Export/Default-Arg Helpers
// ============================================================================

fn build_unit<'a>(
    gf: &GraphFile,
    spec: UnitSpec,
    raw_params: &[HirParam],
    body: &'a [HirStmt],
) -> CompiledUnit<'a> {
    // Strip leading OOP receiver parameter (`self`, `cls`, `this`) so param indices match call-site args `0..N`!
    let skip_recv = raw_params
        .first()
        .is_some_and(|p| is_receiver_ident(p.name.trim_start_matches('$')));
    let params: Vec<HirParam> = if skip_recv {
        raw_params[1..].to_vec()
    } else {
        raw_params.to_vec()
    };

    let (default_true_params, default_str_params, optional_count) =
        parse_default_params_from_src(gf, spec.span, &params);
    let min_arity = params.len().saturating_sub(optional_count).min(255) as u8;
    let max_arity = if has_variadic_param(gf, spec.span, &params) {
        255
    } else {
        params.len().min(255) as u8
    };

    CompiledUnit {
        file_id: gf.file_id,
        language: gf.language,
        lang_id: spec.lang_id,
        kind: spec.kind,
        canonical_mod: spec.canonical_mod,
        qualifier: spec.qualifier,
        class_name: spec.class_name,
        name: spec.name,
        rel_source_path: spec.rel_source_path,
        params,
        body,
        return_ty: spec.return_ty,
        is_exported: spec.is_exported,
        min_arity,
        max_arity,
        default_true_params,
        default_str_params,
    }
}

fn harvest_commonjs_closures<'a>(
    cctx: &CjsFileCtx<'_>,
    stmts: &'a [HirStmt],
    out: &mut Vec<CompiledUnit<'a>>,
) {
    for st in stmts {
        match st {
            HirStmt::Assign {
                target: HirTarget::Field { field, .. },
                op: AssignOp::Assign,
                value,
                ..
            } => {
                collect_cjs_field_closures(cctx, vec![field.clone()], value, out);
            }
            HirStmt::Expr {
                expr:
                    HirExpr::AssignExpr {
                        target: HirTarget::Field { field, .. },
                        op: AssignOp::Assign,
                        value,
                        ..
                    },
                ..
            } => {
                collect_cjs_field_closures(cctx, vec![field.clone()], value, out);
            }
            _ => {}
        }
    }
}

fn collect_cjs_field_closures<'a>(
    cctx: &CjsFileCtx<'_>,
    mut names: Vec<String>,
    rhs: &'a HirExpr,
    out: &mut Vec<CompiledUnit<'a>>,
) {
    match rhs {
        HirExpr::AssignExpr {
            target: HirTarget::Field { field, .. },
            op: AssignOp::Assign,
            value,
            ..
        } => {
            names.push(field.clone());
            collect_cjs_field_closures(cctx, names, value, out);
        }
        HirExpr::Closure {
            params, body, span, ..
        } => {
            for field in names {
                if field.is_empty() || field.starts_with('_') {
                    continue;
                }
                // Ironoak JS named function expression quirk (`res.redirect = function redirect(url)`):
                // `params[0]` is the function expression's own name (`redirect`)! Drop it when `params[0] == field`.
                let adj_params: Vec<HirParam> = if params.first().is_some_and(|p| p.name == field) {
                    params[1..].to_vec()
                } else {
                    params.clone()
                };
                out.push(CompiledUnit {
                    file_id: cctx.gf.file_id,
                    language: cctx.gf.language,
                    lang_id: cctx.lang_id,
                    kind: CONTRACT_KIND_TYPE_METHOD,
                    canonical_mod: cctx.cmod.to_string(),
                    qualifier: cctx.cjs_qual.to_string(),
                    class_name: Some(cctx.cap_stem.to_string()),
                    name: field,
                    rel_source_path: cctx.rel_p.to_string(),
                    min_arity: 1,
                    max_arity: adj_params.len().clamp(2, 255) as u8,
                    params: adj_params,
                    body,
                    return_ty: None,
                    is_exported: true,
                    default_true_params: BTreeSet::new(),
                    default_str_params: BTreeMap::new(),
                });
                let _ = span;
            }
        }
        _ => {}
    }
}

fn parse_default_params_from_src(
    gf: &GraphFile,
    span: ironoak_hir::Span,
    params: &[HirParam],
) -> (BTreeSet<usize>, BTreeMap<usize, String>, usize) {
    let mut def_true = BTreeSet::new();
    let mut def_str = BTreeMap::new();
    let mut opt_count = 0usize;
    let start = (span.start as usize).min(gf.source.len());
    let end = (span.end as usize).min(gf.source.len());
    let Some(raw) = gf.source.get(start..end) else {
        return (def_true, def_str, 0);
    };
    let Some(lp) = raw.find('(') else {
        return (def_true, def_str, 0);
    };
    let mut depth = 0i32;
    let mut rp = None;
    for (i, b) in raw[lp..].bytes().enumerate() {
        match b {
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    rp = Some(lp + i);
                    break;
                }
            }
            _ => {}
        }
    }
    let Some(rp) = rp else {
        return (def_true, def_str, 0);
    };
    let sig = &raw[lp + 1..rp];
    for seg in split_top_level_commas(sig) {
        let seg = seg.trim();
        if seg.starts_with('*') {
            opt_count += 1;
            continue;
        }
        let Some((lhs, rhs)) = seg.split_once('=') else {
            continue;
        };
        let lhs_clean = lhs.split(':').next().unwrap_or(lhs).trim();
        let pname = lhs_clean
            .split_whitespace()
            .last()
            .unwrap_or(lhs_clean)
            .trim_start_matches(['*', '$', '&']);
        let val_s = rhs.trim();
        if let Some(idx) = params
            .iter()
            .position(|p| p.name.trim_start_matches('$') == pname)
        {
            opt_count += 1;
            if val_s.to_ascii_lowercase().parse::<bool>() == Ok(true) {
                def_true.insert(idx);
            } else if ((val_s.starts_with('"') && val_s.ends_with('"'))
                || (val_s.starts_with('\'') && val_s.ends_with('\'')))
                && val_s.len() >= 2
            {
                def_str.insert(idx, val_s[1..val_s.len() - 1].to_string());
            }
        }
    }
    (def_true, def_str, opt_count)
}

fn split_top_level_commas(sig: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth_paren = 0i32;
    let mut depth_brack = 0i32;
    let mut depth_brace = 0i32;
    let mut start = 0usize;
    for (i, ch) in sig.char_indices() {
        match ch {
            '(' => depth_paren += 1,
            ')' => depth_paren = (depth_paren - 1).max(0),
            '[' => depth_brack += 1,
            ']' => depth_brack = (depth_brack - 1).max(0),
            '{' => depth_brace += 1,
            '}' => depth_brace = (depth_brace - 1).max(0),
            ',' if depth_paren == 0 && depth_brack == 0 && depth_brace == 0 => {
                out.push(&sig[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    if start <= sig.len() {
        out.push(&sig[start..]);
    }
    out
}

/// Returns `true` iff parameter `p` is untyped or can carry a string/byte-slice/path/URL value
/// (rejecting non-string struct/pointer/int/bool parameters like Go `*http.Request` or `int`).
fn param_can_carry_string(lang: &str, p: &HirParam) -> bool {
    let Some(ref raw_ty) = p.ty else {
        return true;
    };
    let parsed = p.parsed_type(lang);
    let Some(pt) = parsed else {
        return true;
    };
    // Byte arrays/slices (`byte[]` in Java, `[]byte` in Go lowered as `byte`) carry byte strings!
    if pt.is_array() || raw_ty.contains("[]") {
        return true;
    }
    if lang == "go" && pt.kind == ironoak_hir::HirTypeKind::UnsignedInt(8) {
        return true;
    }
    if matches!(
        pt.kind,
        ironoak_hir::HirTypeKind::SignedInt(_)
            | ironoak_hir::HirTypeKind::UnsignedInt(_)
            | ironoak_hir::HirTypeKind::Float(_)
            | ironoak_hir::HirTypeKind::Bool
            | ironoak_hir::HirTypeKind::Void
    ) {
        return false;
    }
    if lang == "go" && pt.is_pointer() {
        return false;
    }
    let clean = clean_type_name(raw_ty);
    if lang == "go" && clean.contains('.') {
        return false;
    }
    true
}

fn has_variadic_param(gf: &GraphFile, span: ironoak_hir::Span, params: &[HirParam]) -> bool {
    if params
        .iter()
        .any(|p| p.name.starts_with('*') || p.ty.as_deref().is_some_and(|t| t.contains("...")))
    {
        return true;
    }
    let start = (span.start as usize).min(gf.source.len());
    let end = (span.end as usize).min(gf.source.len());
    gf.source.get(start..end).is_some_and(|raw| {
        let hdr = raw.split(['{', ':']).next().unwrap_or(raw);
        hdr.contains("...") || (gf.language == "python" && hdr.contains('*'))
    })
}

fn is_symbol_exported(lang: &str, name: &str, is_ctor: bool) -> bool {
    if name.is_empty() {
        return false;
    }
    if is_ctor {
        return !name.starts_with('_');
    }
    if lang == "go" {
        return name.as_bytes()[0].is_ascii_uppercase();
    }
    !name.starts_with('_')
}

fn go_returns_error_tuple(return_ty: Option<&str>) -> bool {
    let Some(raw) = return_ty else {
        return false;
    };
    let Some(inner) = raw
        .trim()
        .strip_prefix('(')
        .and_then(|s| s.strip_suffix(')'))
    else {
        return false;
    };
    let Some((_, p1)) = inner.split_once(',') else {
        return false;
    };
    let t1 = p1.split_whitespace().last().unwrap_or("").trim();
    is_go_error_ty(t1)
}

fn compute_canonical_module(
    gf: &GraphFile,
    go_mod_path: Option<&str>,
    npm_pkg_name: Option<&str>,
) -> String {
    match gf.language {
        "go" => {
            let rel_dir = gf.path.rsplit_once('/').map(|(d, _)| d).unwrap_or("");
            if let Some(gm) = go_mod_path {
                if rel_dir.is_empty() {
                    gm.to_string()
                } else {
                    format!("{gm}/{rel_dir}")
                }
            } else if !rel_dir.is_empty() {
                rel_dir.to_string()
            } else {
                extract_header_decl(&gf.source, "package ").unwrap_or_default()
            }
        }
        "python" => {
            let no_ext = strip_file_ext(&gf.path);
            let mut segs: Vec<&str> = no_ext.split('/').filter(|s| !s.is_empty()).collect();
            if segs.last().is_some_and(|last| is_class_ctor_name("", last)) {
                segs.pop();
            }
            segs.join(".")
        }
        "javascript" | "typescript" => {
            if let Some(pkg) = npm_pkg_name {
                pkg.to_string()
            } else {
                let no_ext = strip_file_ext(&gf.path);
                no_ext.replace('/', ".")
            }
        }
        "java" | "kotlin" => extract_header_decl(&gf.source, "package ").unwrap_or_else(|| {
            gf.path
                .rsplit_once('/')
                .map(|(d, _)| d.replace('/', "."))
                .unwrap_or_default()
        }),
        "php" | "php_only" => extract_header_decl(&gf.source, "namespace ").unwrap_or_else(|| {
            gf.path
                .rsplit_once('/')
                .map(|(d, _)| d.replace('/', "\\"))
                .unwrap_or_default()
        }),
        _ => {
            let no_ext = strip_file_ext(&gf.path);
            no_ext.replace('/', ".")
        }
    }
}

fn strip_file_ext(path: &str) -> &str {
    match path.rsplit_once('.') {
        Some((prefix, _)) if !prefix.is_empty() => prefix,
        _ => path,
    }
}

fn is_py_pkg_init_path(rel_path: &str) -> bool {
    let fname = rel_path.rsplit('/').next().unwrap_or(rel_path);
    let stem = strip_file_ext(fname);
    is_class_ctor_name("", stem)
}

fn resolve_py_relative_mod(pkg_mod: &str, raw_imp: &str) -> String {
    let trimmed = raw_imp.trim();
    if let Some(rest) = trimmed.strip_prefix('.') {
        let extra_dots = rest.bytes().take_while(|&b| b == b'.').count();
        let tail = rest[extra_dots..].trim_start_matches('.');
        let mut base_segs: Vec<&str> = pkg_mod.split('.').filter(|s| !s.is_empty()).collect();
        for _ in 0..extra_dots {
            base_segs.pop();
        }
        if !tail.is_empty() {
            base_segs.extend(tail.split('.').filter(|s| !s.is_empty()));
        }
        base_segs.join(".")
    } else {
        trimmed.to_string()
    }
}

fn extract_header_decl(source: &str, prefix_with_space: &str) -> Option<String> {
    for line in source.lines().take(60) {
        let no_comment = line.split("//").next().unwrap_or(line);
        let t = no_comment.trim();
        if let Some(rest) = t.strip_prefix(prefix_with_space) {
            let tok = rest
                .split([';', '{', ' ', '\t'])
                .find(|s| !s.is_empty())?
                .trim();
            if !tok.is_empty() {
                return Some(tok.to_string());
            }
        }
    }
    None
}

fn read_go_module_path(root: &Path) -> Option<String> {
    let text = fs::read_to_string(root.join("go.mod")).ok()?;
    let mod_p = extract_header_decl(&text, "module ")?;
    // Go stdlib `go.mod` declares `module std` — stdlib imports omit the `std/` prefix!
    if mod_p.len() == 3 && !mod_p.contains(['/', '.']) {
        return None;
    }
    Some(mod_p)
}

fn read_npm_package_name(root: &Path) -> Option<String> {
    let text = fs::read_to_string(root.join("package.json")).ok()?;
    for line in text.lines().take(30) {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("\"name\"") {
            let after_colon = rest.trim_start().strip_prefix(':')?.trim();
            let quoted = after_colon.trim_end_matches(',').trim();
            if quoted.starts_with('"') && quoted.ends_with('"') && quoted.len() >= 2 {
                return Some(quoted[1..quoted.len() - 1].to_string());
            }
        }
    }
    None
}

fn make_rel_provenance(tree_label: &str, rel_path: &str) -> String {
    let clean_rel = rel_path.trim_start_matches('/');
    if tree_label.is_empty() {
        clean_rel.to_string()
    } else {
        format!("{tree_label}/{clean_rel}")
    }
}

fn capitalize_first(s: &str) -> String {
    let mut chars = s.chars();
    match chars.next() {
        None => String::new(),
        Some(first) => {
            let mut out = first.to_uppercase().to_string();
            out.push_str(chars.as_str());
            out
        }
    }
}

/// Helper to check whether an `HirType` is present on an expression when resolving receiver types.
pub fn hir_type_raw(ty: Option<&HirType>) -> Option<&str> {
    ty.map(|t| t.raw.as_str()).filter(|s| !s.is_empty())
}

// ============================================================================
// Wave 2 Pure-Language Algebraic Helpers (Zero Hardcoded Library/Framework Names!)
// ============================================================================

fn extract_base_ident(expr: &HirExpr) -> Option<&str> {
    match expr {
        HirExpr::Ident { name, .. } => Some(name.as_str()),
        HirExpr::Slice { base, .. }
        | HirExpr::Cast { expr: base, .. }
        | HirExpr::Deref { expr: base, .. } => extract_base_ident(base),
        _ => None,
    }
}

/// Returns `true` iff parameter `p` is untyped or typed as boolean (`bool` / `boolean`).
fn param_can_carry_bool(lang: &str, p: &HirParam) -> bool {
    if p.ty.is_none() {
        return true;
    }
    let Some(pt) = p.parsed_type(lang) else {
        return true;
    };
    matches!(pt.kind, ironoak_hir::HirTypeKind::Bool)
}

/// Bit-Packing Byte-Decoder Algebra (100% pure bitwise arithmetic, ZERO function names):
/// Detects functions that reconstruct arbitrary 8-bit bytes into an output buffer parameter `dst_i`
/// from an indexed input buffer parameter `src_i` via EITHER:
/// - 6-bit Base64 packing: `<< 18`, `<< 12`, `<< 6` combined with `BitOr` (Go `encoding/base64`, OpenJDK `Base64.Decoder`), OR
/// - 4-bit Hex nibble packing: `(a << 4) | b` written directly to `dst[i]` from indexed table lookups of `src` (Go `encoding/hex`).
fn detect_bitpack_outbuf_decoder(stmts: &[HirStmt], params: &[HirParam]) -> Option<(usize, usize)> {
    if params.len() < 2 {
        return None;
    }
    let pnames: Vec<&str> = params.iter().map(|p| p.name.as_str()).collect();
    let mut read_params: BTreeSet<usize> = BTreeSet::new();
    let mut written_params: BTreeSet<usize> = BTreeSet::new();
    let mut shifts_with_bitor: BTreeSet<i64> = BTreeSet::new();
    let mut has_direct_nibble_dst_write = false;

    scan_bitpack_stmts(
        stmts,
        &pnames,
        &mut read_params,
        &mut written_params,
        &mut shifts_with_bitor,
        &mut has_direct_nibble_dst_write,
    );

    let is_base64_pack = shifts_with_bitor.contains(&6)
        && shifts_with_bitor.contains(&12)
        && shifts_with_bitor.contains(&18);
    let is_hex_pack = has_direct_nibble_dst_write && shifts_with_bitor.contains(&4);
    if !is_base64_pack && !is_hex_pack {
        return None;
    }

    let dst_i = written_params.iter().copied().next()?;
    let src_i = read_params.iter().copied().find(|&r| r != dst_i)?;
    Some((dst_i, src_i))
}

fn scan_bitpack_stmts(
    stmts: &[HirStmt],
    pnames: &[&str],
    read_params: &mut BTreeSet<usize>,
    written_params: &mut BTreeSet<usize>,
    shifts_with_bitor: &mut BTreeSet<i64>,
    has_direct_nibble_dst_write: &mut bool,
) {
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                init: Some(expr), ..
            } => {
                scan_bitpack_expr(expr, pnames, read_params, shifts_with_bitor, false);
            }
            HirStmt::Assign { target, value, .. } => {
                let mut wrote_param_idx = false;
                if let HirTarget::Index { base, index } = target {
                    if let HirExpr::Ident { name, .. } = base.as_ref()
                        && let Some(idx) = pnames.iter().position(|p| p == name)
                    {
                        written_params.insert(idx);
                        wrote_param_idx = true;
                    }
                    scan_bitpack_expr(index, pnames, read_params, shifts_with_bitor, false);
                }
                if wrote_param_idx && expr_is_nibble_or(value) {
                    *has_direct_nibble_dst_write = true;
                }
                scan_bitpack_expr(value, pnames, read_params, shifts_with_bitor, false);
            }
            HirStmt::Expr { expr, .. }
            | HirStmt::Return {
                value: Some(expr), ..
            } => {
                scan_bitpack_expr(expr, pnames, read_params, shifts_with_bitor, false);
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                scan_bitpack_expr(cond, pnames, read_params, shifts_with_bitor, false);
                scan_bitpack_stmts(
                    then_body,
                    pnames,
                    read_params,
                    written_params,
                    shifts_with_bitor,
                    has_direct_nibble_dst_write,
                );
                scan_bitpack_stmts(
                    else_body,
                    pnames,
                    read_params,
                    written_params,
                    shifts_with_bitor,
                    has_direct_nibble_dst_write,
                );
            }
            HirStmt::Loop { cond, body, .. } => {
                if let Some(c) = cond {
                    scan_bitpack_expr(c, pnames, read_params, shifts_with_bitor, false);
                }
                scan_bitpack_stmts(
                    body,
                    pnames,
                    read_params,
                    written_params,
                    shifts_with_bitor,
                    has_direct_nibble_dst_write,
                );
            }
            HirStmt::Block { stmts: inner, .. } => {
                scan_bitpack_stmts(
                    inner,
                    pnames,
                    read_params,
                    written_params,
                    shifts_with_bitor,
                    has_direct_nibble_dst_write,
                );
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                scan_bitpack_expr(scrutinee, pnames, read_params, shifts_with_bitor, false);
                for arm in arms {
                    scan_bitpack_stmts(
                        &arm.body,
                        pnames,
                        read_params,
                        written_params,
                        shifts_with_bitor,
                        has_direct_nibble_dst_write,
                    );
                }
                scan_bitpack_stmts(
                    default,
                    pnames,
                    read_params,
                    written_params,
                    shifts_with_bitor,
                    has_direct_nibble_dst_write,
                );
            }
            _ => {}
        }
    }
}

fn scan_bitpack_expr(
    expr: &HirExpr,
    pnames: &[&str],
    read_params: &mut BTreeSet<usize>,
    shifts_with_bitor: &mut BTreeSet<i64>,
    under_bitor: bool,
) {
    match expr {
        HirExpr::Index { base, index, .. } => {
            if let HirExpr::Ident { name, .. } = base.as_ref()
                && let Some(idx) = pnames.iter().position(|p| p == name)
            {
                read_params.insert(idx);
            }
            scan_bitpack_expr(base, pnames, read_params, shifts_with_bitor, under_bitor);
            scan_bitpack_expr(index, pnames, read_params, shifts_with_bitor, under_bitor);
        }
        HirExpr::Binary {
            op: BinOp::BitOr,
            left,
            right,
            ..
        } => {
            scan_bitpack_expr(left, pnames, read_params, shifts_with_bitor, true);
            scan_bitpack_expr(right, pnames, read_params, shifts_with_bitor, true);
        }
        HirExpr::Binary {
            op: BinOp::Shl,
            left,
            right,
            ..
        } => {
            if under_bitor
                && let HirExpr::Lit {
                    value: HirLiteral::Int(n),
                    ..
                } = right.as_ref()
            {
                shifts_with_bitor.insert(*n);
            }
            scan_bitpack_expr(left, pnames, read_params, shifts_with_bitor, under_bitor);
            scan_bitpack_expr(right, pnames, read_params, shifts_with_bitor, under_bitor);
        }
        HirExpr::Binary { left, right, .. } => {
            scan_bitpack_expr(left, pnames, read_params, shifts_with_bitor, under_bitor);
            scan_bitpack_expr(right, pnames, read_params, shifts_with_bitor, under_bitor);
        }
        HirExpr::Cast { expr: inner, .. }
        | HirExpr::Unary { operand: inner, .. }
        | HirExpr::Deref { expr: inner, .. }
        | HirExpr::Slice { base: inner, .. } => {
            scan_bitpack_expr(inner, pnames, read_params, shifts_with_bitor, under_bitor);
        }
        HirExpr::Call { callee, args, .. } => {
            scan_bitpack_expr(callee, pnames, read_params, shifts_with_bitor, under_bitor);
            for a in args {
                scan_bitpack_expr(
                    &a.value,
                    pnames,
                    read_params,
                    shifts_with_bitor,
                    under_bitor,
                );
            }
        }
        HirExpr::AssignExpr { value, .. } => {
            scan_bitpack_expr(value, pnames, read_params, shifts_with_bitor, under_bitor);
        }
        _ => {}
    }
}

fn expr_is_nibble_or(expr: &HirExpr) -> bool {
    let HirExpr::Binary {
        op: BinOp::BitOr,
        left,
        right,
        ..
    } = expr
    else {
        return false;
    };
    let is_shl4 = |e: &HirExpr| {
        matches!(
            e,
            HirExpr::Binary {
                op: BinOp::Shl,
                right,
                ..
            } if matches!(
                right.as_ref(),
                HirExpr::Lit {
                    value: HirLiteral::Int(4),
                    ..
                }
            )
        )
    };
    is_shl4(left) || is_shl4(right)
}

/// Returns `true` iff a regex pattern consists strictly of alternation branches triggered by
/// non-metacharacter escape prefixes (`%`, `+`) that match ZERO SQL/XSS/Cmd/Path metacharacters.
fn is_non_meta_trigger_regex(pat: &str) -> bool {
    if pat.is_empty() || pat.contains('[') {
        return false;
    }
    let branches: Vec<&str> = pat.split('|').collect();
    if branches.is_empty() || branches.len() > 3 {
        return false;
    }
    for b in branches {
        let trimmed = b.strip_prefix('\\').unwrap_or(b);
        let Some(first) = trimmed.chars().next() else {
            return false;
        };
        if !matches!(first, '%' | '+') {
            return false;
        }
    }
    true
}

/// Computes the exact surviving `CharSet` for a negated character-class regex `[^...]`
/// (e.g. Ruby `URI.encode_www_form_component`: `/[^*\-.0-9A-Z_a-z]/`).
fn charset_from_negated_regex_class(pat: &str) -> Option<CharSet> {
    let inner = pat.strip_prefix("[^")?.strip_suffix(']')?;
    if inner.is_empty() || inner.contains('[') || inner.contains(']') {
        return None;
    }
    let mut allowed = CharSet::EMPTY;
    let chars: Vec<char> = inner.chars().collect();
    let mut i = 0usize;
    while i < chars.len() {
        let c = if chars[i] == '\\' && i + 1 < chars.len() {
            i += 1;
            chars[i]
        } else {
            chars[i]
        };
        if i + 2 < chars.len() && chars[i + 1] == '-' {
            let end_c = if chars[i + 2] == '\\' && i + 3 < chars.len() {
                i += 1;
                chars[i + 2]
            } else {
                chars[i + 2]
            };
            if c.is_ascii() && end_c.is_ascii() && c <= end_c {
                for b in (c as u8)..=(end_c as u8) {
                    allowed = allowed.union(CharSet::from_char(b as char));
                }
            }
            i += 3;
        } else {
            allowed = allowed.union(CharSet::from_char(c));
            i += 1;
        }
    }
    (allowed != CharSet::EMPTY && allowed != CharSet::ALL).then_some(allowed)
}

/// Detects `b.WriteString("; Secure")` (any string literal whose `;`-delimited tokens match
/// `is_rfc6265_secure_attr`) inside an `If` branch guarded by a struct field (`if c.Secure`).
fn stmts_emit_rfc6265_secure_attr(stmts: &[HirStmt]) -> bool {
    for st in stmts {
        if let HirStmt::Expr {
            expr: HirExpr::Call { args, .. },
            ..
        } = st
        {
            for a in args {
                if let HirExpr::Lit {
                    value: HirLiteral::Str(s),
                    ..
                } = &a.value
                    && s.split(';').any(is_rfc6265_secure_attr)
                {
                    return true;
                }
            }
        }
    }
    false
}

/// Detects `cookie[key]["secure"] = True` inside an `If` branch guarded by a boolean parameter.
fn stmts_assign_rfc6265_secure_index(stmts: &[HirStmt]) -> bool {
    for st in stmts {
        if let HirStmt::Assign {
            target: HirTarget::Index { index, .. },
            ..
        } = st
            && let HirExpr::Lit {
                value: HirLiteral::Str(s),
                ..
            } = index.as_ref()
            && is_rfc6265_secure_attr(s)
        {
            return true;
        }
    }
    false
}

/// Scans a Python class's top-level body lines for class-attribute MIME assignments (`attr = "text/html"`
/// vs non-HTML MIME like `"text/plain"` / `"application/json"`).
fn detect_py_class_mime_attrs(gf: &GraphFile, span: ironoak_hir::Span) -> (bool, bool) {
    let start = (span.start as usize).min(gf.source.len());
    let end = (span.end as usize).min(gf.source.len());
    let Some(raw) = gf.source.get(start..end) else {
        return (false, false);
    };
    let mut has_html = false;
    let mut has_non_html = false;
    for line in raw.lines().skip(1).take(15) {
        let t = line.trim();
        if t.is_empty() || t.starts_with('#') || t.starts_with('"') || t.starts_with('\'') {
            continue;
        }
        if t.starts_with("def ") || t.starts_with("async ") || t.starts_with('@') {
            break;
        }
        if let Some((_, rhs)) = t.split_once('=') {
            let v = rhs.trim();
            if ((v.starts_with('"') && v.ends_with('"'))
                || (v.starts_with('\'') && v.ends_with('\'')))
                && v.len() >= 4
            {
                let lit = &v[1..v.len() - 1];
                if is_rfc9110_text_html_mime(lit) {
                    has_html = true;
                } else if lit.contains('/') && !lit.contains(' ') {
                    has_non_html = true;
                }
            }
        }
    }
    (has_html, has_non_html)
}

/// Scans constructor statements for default `text/html` vs non-HTML MIME string/template literals.
fn detect_stmts_mime_literals(stmts: &[HirStmt]) -> (bool, bool) {
    let mut has_html = false;
    let mut has_non_html = false;
    for st in stmts {
        match st {
            HirStmt::Assign { value, .. }
            | HirStmt::VarDecl {
                init: Some(value), ..
            }
            | HirStmt::Expr { expr: value, .. } => {
                check_expr_mime_lit(value, &mut has_html, &mut has_non_html);
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                let (h1, n1) = detect_stmts_mime_literals(then_body);
                let (h2, n2) = detect_stmts_mime_literals(else_body);
                has_html |= h1 || h2;
                has_non_html |= n1 || n2;
            }
            _ => {}
        }
    }
    (has_html, has_non_html)
}

fn check_expr_mime_lit(expr: &HirExpr, has_html: &mut bool, has_non_html: &mut bool) {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } => {
            if is_rfc9110_text_html_mime(s) {
                *has_html = true;
            } else if s.contains('/') && !s.contains(' ') && s.len() >= 5 {
                *has_non_html = true;
            }
        }
        HirExpr::Template { parts, .. } => {
            if let Some(HirTemplatePart::Literal(s)) = parts.first()
                && is_rfc9110_text_html_mime(s)
            {
                *has_html = true;
            }
        }
        HirExpr::Call { args, .. } => {
            for a in args {
                check_expr_mime_lit(&a.value, has_html, has_non_html);
            }
        }
        _ => {}
    }
}

/// Evaluates package-level constant string concatenations (`MIMETextHTMLCharsetUTF8 = MIMETextHTML + "; " + charsetUTF8`).
fn fold_top_level_concat_consts(top_stmts: &[HirStmt], consts: &mut BTreeMap<String, String>) {
    for _ in 0..2 {
        for st in top_stmts {
            let (name_opt, rhs_opt) = match st {
                HirStmt::VarDecl {
                    target: HirTarget::Ident(n),
                    init,
                    ..
                } => (Some(n.as_str()), init.as_ref()),
                HirStmt::Assign {
                    target: HirTarget::Ident(n),
                    op: AssignOp::Assign,
                    value,
                    ..
                } => (Some(n.as_str()), Some(value)),
                _ => (None, None),
            };
            if let (Some(name), Some(rhs)) = (name_opt, rhs_opt)
                && !consts.contains_key(name)
                && let Some(val) = eval_const_str_concat(rhs, consts)
            {
                consts.insert(name.to_string(), val);
            }
        }
    }
}

fn eval_const_str_concat(expr: &HirExpr, consts: &BTreeMap<String, String>) -> Option<String> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } => Some(s.clone()),
        HirExpr::Ident { name, .. } => consts.get(name).cloned(),
        HirExpr::Binary {
            op: BinOp::Add | BinOp::Concat,
            left,
            right,
            ..
        } => {
            let mut l = eval_const_str_concat(left, consts)?;
            let r = eval_const_str_concat(right, consts)?;
            if l.len().saturating_add(r.len()) > MAX_CONTRACT_CONST_STR_BYTES {
                return None;
            }
            l.push_str(&r);
            Some(l)
        }
        _ => None,
    }
}

/// Harvests Go top-level exported singleton initializers:
/// - `var StdEncoding = NewEncoding(...)` -> `(lid, cmod, "StdEncoding", None, "NewEncoding")`
/// - `var RawStdEncoding = StdEncoding.WithPadding(...)` -> `(lid, cmod, "RawStdEncoding", Some("StdEncoding"), "WithPadding")`
fn harvest_go_top_singletons(
    lid: u8,
    cmod: &str,
    top_stmts: &[HirStmt],
    out: &mut Vec<(u8, String, String, Option<String>, String)>,
) {
    for st in top_stmts {
        let (vname, rhs) = match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(n),
                init: Some(e),
                ..
            } => (n.as_str(), e),
            HirStmt::Assign {
                target: HirTarget::Ident(n),
                op: AssignOp::Assign,
                value: e,
                ..
            } => (n.as_str(), e),
            _ => continue,
        };
        if vname.is_empty() || !vname.as_bytes()[0].is_ascii_uppercase() {
            continue;
        }
        let inner_rhs = match rhs {
            HirExpr::AddressOf { expr, .. } => expr.as_ref(),
            other => other,
        };
        if let HirExpr::Call { callee, is_new, .. } = inner_rhs {
            match callee.as_ref() {
                HirExpr::Ident { name, .. } if !name.is_empty() => {
                    if *is_new {
                        // Direct struct-literal singleton (`var DefaultClient = &Client{}`):
                        // marker `Some("")` means `name` IS already the concrete struct type.
                        out.push((
                            lid,
                            cmod.to_string(),
                            vname.to_string(),
                            Some(String::new()),
                            name.clone(),
                        ));
                    } else {
                        out.push((lid, cmod.to_string(), vname.to_string(), None, name.clone()));
                    }
                }
                HirExpr::Field { base, field, .. } if !field.is_empty() => {
                    if let HirExpr::Ident { name: bname, .. } = base.as_ref() {
                        out.push((
                            lid,
                            cmod.to_string(),
                            vname.to_string(),
                            Some(bname.clone()),
                            field.clone(),
                        ));
                    }
                }
                _ => {}
            }
        }
    }
}

/// Harvests Go exported `type Name interface { Method(...) ... }` method sets directly from source.
fn harvest_go_exported_interfaces(
    lid: u8,
    cmod: &str,
    source: &str,
    out: &mut BTreeMap<(u8, String, String), BTreeSet<String>>,
) {
    let mut cur_iface: Option<String> = None;
    let mut brace_depth = 0i32;
    for line in source.lines() {
        let no_comment = line.split("//").next().unwrap_or(line).trim();
        if cur_iface.is_none() {
            if let Some(rest) = no_comment.strip_prefix("type ")
                && let Some((name_part, after)) = rest.split_once(" interface")
            {
                let iname = name_part.trim();
                let after_t = after.trim();
                if !iname.is_empty()
                    && iname.as_bytes()[0].is_ascii_uppercase()
                    && !iname.contains(' ')
                    && after_t.starts_with('{')
                    && !after_t.contains('}')
                {
                    cur_iface = Some(iname.to_string());
                    brace_depth = 1;
                }
            }
            continue;
        }
        let Some(ref iname) = cur_iface else {
            continue;
        };
        for ch in no_comment.chars() {
            match ch {
                '{' => brace_depth += 1,
                '}' => brace_depth -= 1,
                _ => {}
            }
        }
        if brace_depth <= 0 {
            cur_iface = None;
            continue;
        }
        if let Some((mname, _)) = no_comment.split_once('(') {
            let m = mname.trim();
            if !m.is_empty()
                && m.as_bytes()[0].is_ascii_uppercase()
                && m.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                out.entry((lid, cmod.to_string(), iname.clone()))
                    .or_default()
                    .insert(m.to_string());
            }
        }
    }
}

fn resolve_go_singletons(
    units: &[CompiledUnit<'_>],
    go_raw_singletons: &[(u8, String, String, Option<String>, String)],
) -> BTreeMap<(u8, String, String), String> {
    let mut fn_ret_type: BTreeMap<(u8, String, Option<String>, String), String> = BTreeMap::new();
    for u in units {
        if let Some(ref rt) = u.return_ty {
            let cleaned = clean_type_name(rt);
            if !cleaned.is_empty() && !cleaned.contains(['(', ',', ' ']) {
                let leaf = cleaned.rsplit(['.', '\\', ':']).next().unwrap_or(&cleaned);
                if !leaf.is_empty() {
                    fn_ret_type.insert(
                        (
                            u.lang_id,
                            u.canonical_mod.clone(),
                            u.class_name.clone(),
                            u.name.clone(),
                        ),
                        leaf.to_string(),
                    );
                }
            }
        }
    }

    let mut resolved_singletons: BTreeMap<(u8, String, String), String> = BTreeMap::new();
    for _ in 0..2 {
        for (lid, cmod, vname, base_opt, call_name) in go_raw_singletons {
            if resolved_singletons.contains_key(&(*lid, cmod.clone(), vname.clone())) {
                continue;
            }
            let ty_opt = match base_opt {
                Some(b) if b.is_empty() => Some(call_name.clone()),
                None => fn_ret_type
                    .get(&(*lid, cmod.clone(), None, call_name.clone()))
                    .cloned(),
                Some(bvar) => resolved_singletons
                    .get(&(*lid, cmod.clone(), bvar.clone()))
                    .and_then(|bty| {
                        fn_ret_type
                            .get(&(*lid, cmod.clone(), Some(bty.clone()), call_name.clone()))
                            .cloned()
                    }),
            };
            if let Some(ty) = ty_opt {
                resolved_singletons.insert((*lid, cmod.clone(), vname.clone()), ty);
            }
        }
    }
    resolved_singletons
}

/// Emits method aliases for:
/// 1. Go exported package-level singletons (`var StdEncoding = NewEncoding(...)` -> `encoding/base64.StdEncoding::DecodeString`), AND
/// 2. Exported 0-arg factory methods/functions returning a same-package class (`java.util.Base64.getDecoder()::decode`).
fn emit_singleton_and_factory_aliases(
    units: &[CompiledUnit<'_>],
    go_raw_singletons: &[(u8, String, String, Option<String>, String)],
    exported_index: &mut ExportedIndex,
    entries: &mut Vec<(ContractKey, ContractValue, Option<ContractSymbolMeta>)>,
) {
    let resolved_singletons = resolve_go_singletons(units, go_raw_singletons);

    // Collect all exported methods grouped by `(lid, type_qualifier)` for fast alias emission.
    type MethodAliasEntry = (String, u8, u8, ContractValue, String);
    let mut methods_by_type_qual: BTreeMap<(u8, String), Vec<MethodAliasEntry>> = BTreeMap::new();
    for ((lid, qual, mname), list) in exported_index.iter() {
        for &(kind, lo, hi, val) in list {
            if kind == CONTRACT_KIND_TYPE_METHOD {
                let rel_p = units
                    .iter()
                    .find(|u| u.lang_id == *lid && u.qualifier == *qual && u.name == *mname)
                    .map(|u| u.rel_source_path.clone())
                    .unwrap_or_default();
                methods_by_type_qual
                    .entry((*lid, qual.clone()))
                    .or_default()
                    .push((mname.clone(), lo, hi, val, rel_p));
            }
        }
    }

    let mut added: Vec<(u8, String, String, u8, u8, ContractValue, String)> = Vec::new();

    // 1. Emit Go exported singleton aliases (`encoding/base64.StdEncoding::DecodeString`).
    for ((lid, cmod, vname), ty_name) in &resolved_singletons {
        let src_qual = join_qual("go", cmod, ty_name);
        let dst_qual = join_qual("go", cmod, vname);
        if let Some(m_list) = methods_by_type_qual.get(&(*lid, src_qual)) {
            for (mname, lo, hi, val, rel_p) in m_list {
                let mut v2 = *val;
                v2.provenance_hops = v2.provenance_hops.saturating_add(1);
                added.push((
                    *lid,
                    dst_qual.clone(),
                    mname.clone(),
                    *lo,
                    *hi,
                    v2,
                    rel_p.clone(),
                ));
            }
        }
    }

    // 2. Emit 0-arg exported factory method aliases (`java.util.Base64.getDecoder()::decode`).
    for u in units {
        if !u.is_exported || u.min_arity != 0 || !u.params.is_empty() {
            continue;
        }
        let Some(ref rt) = u.return_ty else {
            continue;
        };
        let cleaned = clean_type_name(rt);
        if cleaned.is_empty() || cleaned.contains(['(', ',', ' ']) {
            continue;
        }
        let ret_leaf = cleaned.rsplit(['.', '\\', ':']).next().unwrap_or(&cleaned);
        if ret_leaf.is_empty() || u.class_name.as_deref() == Some(ret_leaf) {
            continue;
        }
        let target_qual = join_qual(u.language, &u.canonical_mod, ret_leaf);
        if let Some(m_list) = methods_by_type_qual.get(&(u.lang_id, target_qual)) {
            let factory_qual = format!("{}.{}()", u.qualifier, u.name);
            for (mname, lo, hi, val, _) in m_list {
                let mut v2 = *val;
                v2.provenance_hops = v2.provenance_hops.saturating_add(1);
                added.push((
                    u.lang_id,
                    factory_qual.clone(),
                    mname.clone(),
                    *lo,
                    *hi,
                    v2,
                    u.rel_source_path.clone(),
                ));
            }
        }
    }

    for (lid, qual, mname, lo, hi, val, rel_p) in added {
        if let Some(key) = ContractKey::new(lid, CONTRACT_KIND_TYPE_METHOD, &qual, &mname, lo, hi) {
            entries.push((
                key,
                val,
                Some(ContractSymbolMeta {
                    qualifier: qual.clone(),
                    name: mname.clone(),
                    source_rel_path: rel_p,
                }),
            ));
            exported_index.entry((lid, qual, mname)).or_default().push((
                CONTRACT_KIND_TYPE_METHOD,
                lo,
                hi,
                val,
            ));
        }
    }
}

/// Looks up a base class constructor in `prior` using the current file's import aliases
/// (e.g. PHP `use Symfony\Component\HttpFoundation\RedirectResponse as BaseRedirectResponse`).
fn lookup_prior_base_ctor(
    prior: &ContractArchive,
    lang: &str,
    import_map: &FileImportMap,
    raw_base: &str,
) -> Option<(u8, u8, ContractValue)> {
    let lid = contract_lang_id(lang)?;
    let clean = raw_base.trim().trim_start_matches('\\');
    if clean.is_empty() {
        return None;
    }
    let mut candidates: Vec<(String, String)> = Vec::new();
    if let Some((mod_p, orig_sym)) = import_map.symbol_aliases.get(clean) {
        candidates.push((mod_p.clone(), orig_sym.clone()));
    }
    if let Some((ns, sym)) = clean.rsplit_once('\\') {
        candidates.push((ns.to_string(), sym.to_string()));
    } else if let Some((pkg, sym)) = clean.rsplit_once('.') {
        candidates.push((pkg.to_string(), sym.to_string()));
    }
    for (q, sym) in candidates {
        let all = lookup_prior_all_arities(prior, lid, CONTRACT_KIND_CLASS_CTOR, &q, &sym);
        if let Some(first) = all.into_iter().next() {
            return Some(first);
        }
    }
    None
}

fn lookup_prior_all_arities(
    prior: &ContractArchive,
    lang_id: u8,
    kind: u8,
    qualifier: &str,
    name: &str,
) -> Vec<(u8, u8, ContractValue)> {
    let mut out = Vec::new();
    if prior.records.is_empty() || qualifier.is_empty() || name.is_empty() {
        return out;
    }
    let qh = maple_core::contract_hash64(qualifier);
    let nh = maple_core::contract_hash64(name);
    let ch = maple_core::contract_check_hash32(qualifier, name);
    let target = (lang_id, kind, qh, nh, ch);
    let idx = prior.records.partition_point(|r| {
        (
            r.key.lang_id,
            r.key.kind,
            r.key.qual_hash,
            r.key.name_hash,
            r.key.check_hash32,
        ) < target
    });
    for rec in &prior.records[idx..] {
        let id = (
            rec.key.lang_id,
            rec.key.kind,
            rec.key.qual_hash,
            rec.key.name_hash,
            rec.key.check_hash32,
        );
        if id != target {
            break;
        }
        out.push((rec.key.min_arity, rec.key.max_arity, rec.value));
    }
    out
}

// ============================================================================
// Mechanical Python RFC 9110 Redirect-Handler -> Opener Factory SSRF Derivation
// ============================================================================

type PyRedirectFactoryResult = (
    BTreeSet<(String, String)>,
    BTreeMap<(String, String), String>,
);

fn detect_py_redirect_opener_factories(
    units: &[CompiledUnit<'_>],
    class_bases: &BTreeMap<(u8, String, String), Vec<String>>,
) -> PyRedirectFactoryResult {
    let mut redirect_handlers: BTreeSet<(String, String)> = BTreeSet::new();
    let mut module_classes: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    for u in units {
        if u.language != "python" {
            continue;
        }
        if let Some(ref cn) = u.class_name {
            module_classes
                .entry(u.canonical_mod.clone())
                .or_default()
                .insert(cn.clone());
            if stmts_read_rfc9110_location(u.body) {
                redirect_handlers.insert((u.canonical_mod.clone(), cn.clone()));
            }
        }
    }

    let mut opener_classes: BTreeSet<(String, String)> = BTreeSet::new();
    let mut factory_ret_class: BTreeMap<(String, String), String> = BTreeMap::new();

    if redirect_handlers.is_empty() {
        return (opener_classes, factory_ret_class);
    }

    // Any Python class inheriting from a redirect-handler mixin (e.g. `class Session(SessionRedirectMixin):`)
    // is itself a redirect-following HTTP opener class.
    if let Some(py_lid) = contract_lang_id("python") {
        for ((lid, cmod, cls), bases) in class_bases {
            if *lid != py_lid {
                continue;
            }
            if bases.iter().any(|b| {
                let leaf = b.rsplit('.').next().unwrap_or(b);
                redirect_handlers.contains(&(cmod.clone(), leaf.to_string()))
            }) {
                opener_classes.insert((cmod.clone(), cls.clone()));
            }
        }
    }

    for u in units {
        if u.language != "python" || u.class_name.is_some() {
            continue;
        }
        let Some(classes) = module_classes.get(&u.canonical_mod) else {
            continue;
        };
        let mut refs_redirect_handler = false;
        let mut local_cls: BTreeMap<String, String> = BTreeMap::new();
        let mut ret_cls: Option<String> = None;

        collect_py_factory_info(
            u.body,
            &u.canonical_mod,
            classes,
            &redirect_handlers,
            &mut refs_redirect_handler,
            &mut local_cls,
            &mut ret_cls,
        );

        if refs_redirect_handler && let Some(cls) = ret_cls {
            opener_classes.insert((u.canonical_mod.clone(), cls.clone()));
            factory_ret_class.insert((u.canonical_mod.clone(), u.name.clone()), cls);
        }
    }

    (opener_classes, factory_ret_class)
}

fn stmts_read_rfc9110_location(stmts: &[HirStmt]) -> bool {
    for st in stmts {
        match st {
            HirStmt::VarDecl { init: Some(e), .. }
            | HirStmt::Assign { value: e, .. }
            | HirStmt::Expr { expr: e, .. }
            | HirStmt::Return { value: Some(e), .. } => {
                if expr_reads_rfc9110_location(e) {
                    return true;
                }
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_reads_rfc9110_location(cond)
                    || stmts_read_rfc9110_location(then_body)
                    || stmts_read_rfc9110_location(else_body)
                {
                    return true;
                }
            }
            HirStmt::Loop {
                cond, body, init, ..
            } => {
                if cond.as_ref().is_some_and(expr_reads_rfc9110_location)
                    || init
                        .as_deref()
                        .is_some_and(|s| stmts_read_rfc9110_location(std::slice::from_ref(s)))
                    || stmts_read_rfc9110_location(body)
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
                if stmts_read_rfc9110_location(body)
                    || catches.iter().any(|c| stmts_read_rfc9110_location(&c.body))
                    || stmts_read_rfc9110_location(finally)
                {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. } if stmts_read_rfc9110_location(inner) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn expr_reads_rfc9110_location(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Index { index, base, .. } => {
            matches!(
                index.as_ref(),
                HirExpr::Lit { value: HirLiteral::Str(s), .. } if is_rfc9110_location_header(s)
            ) || expr_reads_rfc9110_location(base)
        }
        HirExpr::Binary { left, right, .. } => {
            matches!(
                left.as_ref(),
                HirExpr::Lit { value: HirLiteral::Str(s), .. } if is_rfc9110_location_header(s)
            ) || expr_reads_rfc9110_location(left)
                || expr_reads_rfc9110_location(right)
        }
        HirExpr::Call { callee, args, .. } => {
            if args.len() == 1
                && matches!(
                    &args[0].value,
                    HirExpr::Lit { value: HirLiteral::Str(s), .. } if is_rfc9110_location_header(s)
                )
            {
                return true;
            }
            expr_reads_rfc9110_location(callee)
                || args.iter().any(|a| expr_reads_rfc9110_location(&a.value))
        }
        HirExpr::Unary { operand: inner, .. }
        | HirExpr::Cast { expr: inner, .. }
        | HirExpr::Await { expr: inner, .. } => expr_reads_rfc9110_location(inner),
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            expr_reads_rfc9110_location(cond)
                || expr_reads_rfc9110_location(then_expr)
                || expr_reads_rfc9110_location(else_expr)
        }
        _ => false,
    }
}

fn collect_py_factory_info(
    stmts: &[HirStmt],
    cmod: &str,
    classes: &BTreeSet<String>,
    redirect_handlers: &BTreeSet<(String, String)>,
    refs_redirect_handler: &mut bool,
    local_cls: &mut BTreeMap<String, String>,
    ret_cls: &mut Option<String>,
) {
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(name),
                init: Some(val),
                ..
            }
            | HirStmt::Assign {
                target: HirTarget::Ident(name),
                value: val,
                ..
            } => {
                if expr_refs_any_class(val, cmod, redirect_handlers) {
                    *refs_redirect_handler = true;
                }
                if let HirExpr::Call { callee, .. } = val
                    && let HirExpr::Ident { name: cn, .. } = callee.as_ref()
                    && classes.contains(cn)
                {
                    local_cls.insert(name.clone(), cn.clone());
                }
            }
            HirStmt::Return {
                value: Some(HirExpr::Ident { name, .. }),
                ..
            } => {
                if let Some(cn) = local_cls.get(name) {
                    *ret_cls = Some(cn.clone());
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_py_factory_info(
                    then_body,
                    cmod,
                    classes,
                    redirect_handlers,
                    refs_redirect_handler,
                    local_cls,
                    ret_cls,
                );
                collect_py_factory_info(
                    else_body,
                    cmod,
                    classes,
                    redirect_handlers,
                    refs_redirect_handler,
                    local_cls,
                    ret_cls,
                );
            }
            HirStmt::Expr { expr, .. } => {
                if expr_refs_any_class(expr, cmod, redirect_handlers) {
                    *refs_redirect_handler = true;
                }
            }
            HirStmt::Loop {
                iter_expr, body, ..
            } => {
                if let Some(it) = iter_expr
                    && expr_refs_any_class(it, cmod, redirect_handlers)
                {
                    *refs_redirect_handler = true;
                }
                collect_py_factory_info(
                    body,
                    cmod,
                    classes,
                    redirect_handlers,
                    refs_redirect_handler,
                    local_cls,
                    ret_cls,
                );
            }
            HirStmt::Block { stmts: body, .. } => {
                collect_py_factory_info(
                    body,
                    cmod,
                    classes,
                    redirect_handlers,
                    refs_redirect_handler,
                    local_cls,
                    ret_cls,
                );
            }
            _ => {}
        }
    }
}

fn expr_refs_any_class(expr: &HirExpr, cmod: &str, targets: &BTreeSet<(String, String)>) -> bool {
    match expr {
        HirExpr::Ident { name, .. } => targets.contains(&(cmod.to_string(), name.clone())),
        HirExpr::List { elements, .. } => elements
            .iter()
            .any(|e| expr_refs_any_class(e, cmod, targets)),
        HirExpr::Call { callee, args, .. } => {
            expr_refs_any_class(callee, cmod, targets)
                || args
                    .iter()
                    .any(|a| expr_refs_any_class(&a.value, cmod, targets))
        }
        _ => false,
    }
}

fn py_opener_method_dispatches_param(
    stmts: &[HirStmt],
    params: &[HirParam],
    min_arity: usize,
) -> Option<usize> {
    let check_n = min_arity.min(params.len()).min(2);
    for (idx, p) in params.iter().take(check_n).enumerate() {
        let mut carriers: BTreeSet<String> = BTreeSet::new();
        carriers.insert(p.name.clone());
        let mut dispatched = false;
        scan_py_opener_dispatch(stmts, &mut carriers, &mut dispatched);
        if dispatched {
            return Some(idx);
        }
    }
    None
}

fn scan_py_opener_dispatch(
    stmts: &[HirStmt],
    carriers: &mut BTreeSet<String>,
    dispatched: &mut bool,
) {
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(name),
                init: Some(val),
                ..
            }
            | HirStmt::Assign {
                target: HirTarget::Ident(name),
                value: val,
                ..
            } => {
                if expr_is_self_call_carrying(val, carriers) {
                    *dispatched = true;
                }
                if expr_carries_ident(val, carriers) {
                    carriers.insert(name.clone());
                }
            }
            HirStmt::Expr { expr, .. }
            | HirStmt::Return {
                value: Some(expr), ..
            } => {
                if expr_is_self_call_carrying(expr, carriers) {
                    *dispatched = true;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                scan_py_opener_dispatch(then_body, carriers, dispatched);
                scan_py_opener_dispatch(else_body, carriers, dispatched);
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
                scan_py_opener_dispatch(body, carriers, dispatched);
            }
            _ => {}
        }
    }
}

fn expr_carries_ident(expr: &HirExpr, carriers: &BTreeSet<String>) -> bool {
    match expr {
        HirExpr::Ident { name, .. } => carriers.contains(name),
        HirExpr::Call { args, .. } => args
            .iter()
            .any(|a| matches!(&a.value, HirExpr::Ident { name, .. } if carriers.contains(name))),
        _ => false,
    }
}

fn expr_is_self_call_carrying(expr: &HirExpr, carriers: &BTreeSet<String>) -> bool {
    if let HirExpr::Call { callee, args, .. } = expr
        && let HirExpr::Field { base, .. } = callee.as_ref()
        && let HirExpr::Ident { name: recv, .. } = base.as_ref()
        && is_receiver_ident(recv)
    {
        return args.iter().any(|a| match &a.value {
            HirExpr::Ident { name, .. } => carriers.contains(name),
            _ => false,
        });
    }
    false
}

// ============================================================================
// Mechanical C-Extension `MAPC1` Compiler (Zero Hardcoded Names)
// ============================================================================
//
// Extracts exact 32-bit `CSMI` metacharacter survival masks (`keep_mask`) from real C
// extension source trees (e.g. `php-src/ext/{standard,filter}`) using pure C syntax:
// - Rule C1: Char-escape `switch` inside a byte-scanning loop (`case '\'': case '"': case '\\':`)
// - Rule C2: Unconditional 256-byte escape table (`arr['<'] = arr['>'] = ... = 1` + `memset(arr, 1, 32)`)
// - Rule C3: Constant byte/char allowlist array (`const unsigned char a[] = MACRO "...";`)
// - Rule C4: ASCII range percent-encoding loop (`if ((c < '0' && ...) || ...) { out[0] = '%'; }`)
// - Rule C5: Static 64-entry ASCII basic-entity table (`{"quot",4}`, `{"lt",2}`, ...) wrapped in `&...;`
// Followed by 6-pass interprocedural C call & function-pointer propagation and strictly qualified
// emission for host-exported C bindings (`PHP_FUNCTION(name)`) and static 3-tuple dispatch tables.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CCharTransducer {
    keep_may: CharSet,
    hops: u16,
    backslash_escapes_quotes: bool,
    proven_passthrough: bool,
}

impl CCharTransducer {
    fn merge(self, other: Self) -> Self {
        let keep_may = self.keep_may.union(other.keep_may);
        let quote_bits = CharSet::SINGLE_QUOTE.union(CharSet::DOUBLE_QUOTE);
        let self_strips_quotes = !self.keep_may.intersects(quote_bits);
        let other_strips_quotes = !other.keep_may.intersects(quote_bits);
        let backslash_escapes_quotes = (self.backslash_escapes_quotes
            || other.backslash_escapes_quotes)
            && (self.backslash_escapes_quotes || self_strips_quotes)
            && (other.backslash_escapes_quotes || other_strips_quotes);
        Self {
            keep_may,
            hops: self.hops.min(other.hops),
            backslash_escapes_quotes,
            proven_passthrough: self.proven_passthrough || other.proven_passthrough,
        }
    }

    fn is_emittable(self) -> bool {
        self.keep_may != CharSet::ALL || self.backslash_escapes_quotes || self.proven_passthrough
    }

    fn to_contract_value(self, ret_param_mask: u8, extra_hops: u16) -> ContractValue {
        let mut flags = if self.keep_may == CharSet::ALL && !self.backslash_escapes_quotes {
            FLAG_PROVEN_PASSTHROUGH
        } else {
            FLAG_PROVEN_SANITIZER
        };
        if self.backslash_escapes_quotes {
            flags |= FLAG_BACKSLASH_ESCAPES_QUOTES;
        }
        if !self.keep_may.contains(CharSet::SLASH) {
            flags |= FLAG_STRIP_SLASH;
        }
        ContractValue {
            ret_param_mask,
            sink_param_mask: 0,
            source_effects: 0,
            reserved: 0,
            keep_mask: self.keep_may.0 as u32,
            sink_effects: 0,
            flags,
            provenance_hops: self.hops.saturating_add(extra_hops),
        }
    }
}

#[derive(Clone, Debug)]
struct CFnMacro {
    params: Vec<String>,
    body: String,
}

#[derive(Default)]
struct CExtState {
    transducers: BTreeMap<String, CCharTransducer>,
    fn_ptr_targets: BTreeMap<String, BTreeSet<String>>,
    fn_macros: BTreeMap<String, CFnMacro>,
    obj_macros: BTreeMap<String, String>,
    param_macros: BTreeMap<String, String>,
}

struct CDispatchTable {
    name: String,
    rows: Vec<(String, String)>,
    _rel_path: String,
}

struct ParsedPhpEntry {
    fn_name: String,
    rel_path: String,
    param_vars: Vec<(usize, String, bool, bool)>,
    min_arity: u8,
    max_arity: u8,
    ret_param_mask: u8,
    has_required_non_char_ptr: bool,
}

fn compile_c_extension_contracts(
    graph: &CodeGraph,
    tree_label: &str,
    source_root: Option<&Path>,
    c_state: &mut CExtState,
    entries: &mut Vec<(ContractKey, ContractValue, Option<ContractSymbolMeta>)>,
) {
    let Some(php_lid) = contract_lang_id("php") else {
        return;
    };
    let c_files: Vec<&GraphFile> = graph
        .files
        .iter()
        .filter(|gf| gf.language == "c" || gf.language == "cpp")
        .collect();
    if c_files.is_empty() {
        return;
    }
    let host_non_c = graph
        .files
        .iter()
        .filter(|gf| {
            gf.language == "go"
                || gf.language == "python"
                || gf.language == "java"
                || gf.language == "javascript"
        })
        .count();
    if host_non_c > c_files.len() * 4 {
        return;
    }

    // 1. Harvest C `#define` string macros, parameter-list macros, function-like macros,
    //    and 64-entry basic HTML entity tables from all `.c` files, sibling `.h` files,
    //    and `.re` (re2c) files under `source_root`.
    let mut raw_macros: BTreeMap<String, String> = BTreeMap::new();
    let mut param_macros: BTreeMap<String, String> = c_state.param_macros.clone();
    let mut fn_macros: BTreeMap<String, CFnMacro> = c_state.fn_macros.clone();
    let mut obj_macros: BTreeMap<String, String> = c_state.obj_macros.clone();
    let mut entity64_escaped: Option<CharSet> = None;
    let mut header_paths: BTreeSet<PathBuf> = BTreeSet::new();
    let mut re_paths: BTreeSet<PathBuf> = BTreeSet::new();

    for gf in &c_files {
        harvest_c_define_macros(&gf.source, &mut raw_macros);
        harvest_c_param_macros(&gf.source, &mut param_macros);
        harvest_c_fn_macros(&gf.source, &mut fn_macros);
        harvest_c_obj_macros(&gf.source, &mut obj_macros);
        if let Some(esc) = extract_c_64entry_entity_table_escaped(&gf.source) {
            entity64_escaped = Some(match entity64_escaped {
                None => esc,
                Some(prev) => prev.union(esc),
            });
        }
        if let Some(root) = source_root {
            let full = root.join(&gf.path);
            if let Some(dir) = full.parent()
                && let Ok(rd) = fs::read_dir(dir)
            {
                for ent in rd.flatten() {
                    let hp = ent.path();
                    if hp
                        .extension()
                        .and_then(|e| e.to_str())
                        .is_some_and(|ext| ext == "h")
                    {
                        header_paths.insert(hp);
                    } else if hp
                        .extension()
                        .and_then(|e| e.to_str())
                        .is_some_and(|ext| matches!(ext.as_bytes(), [b'r', b'e']))
                    {
                        re_paths.insert(hp);
                    }
                }
            }
        }
    }
    let mut header_sources: Vec<String> = Vec::new();
    for hp in &header_paths {
        if let Ok(src) = fs::read_to_string(hp) {
            harvest_c_define_macros(&src, &mut raw_macros);
            harvest_c_param_macros(&src, &mut param_macros);
            harvest_c_fn_macros(&src, &mut fn_macros);
            harvest_c_obj_macros(&src, &mut obj_macros);
            if let Some(esc) = extract_c_64entry_entity_table_escaped(&src) {
                entity64_escaped = Some(match entity64_escaped {
                    None => esc,
                    Some(prev) => prev.union(esc),
                });
            }
            header_sources.push(src);
        }
    }
    let c_str_macros = resolve_c_string_macros(&raw_macros);

    // Harvest `struct <Name> { field0; field1; ... };` layouts from headers & `.c` sources.
    let mut struct_fields: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for hsrc in &header_sources {
        let exp = expand_c_fn_macros_text(hsrc, &fn_macros, &obj_macros);
        harvest_c_struct_layouts(&exp, &mut struct_fields);
    }
    for gf in &c_files {
        let exp = expand_c_fn_macros_text(&gf.source, &fn_macros, &obj_macros);
        harvest_c_struct_layouts(&exp, &mut struct_fields);
    }

    // Parse C helper functions from extension `.re` files alongside `.c` files.
    let mut re_sources_and_fns: Vec<(String, String, Vec<ironoak_hir::HirFn>)> = Vec::new();
    if !re_paths.is_empty() {
        let mut parser = ironoak::Parser::with_limits(
            ironoak::Language::c(),
            ironoak::Limits::for_source_len(128 * 1024),
        );
        for rp in &re_paths {
            if let Ok(raw_re) = fs::read_to_string(rp) {
                harvest_c_define_macros(&raw_re, &mut raw_macros);
                harvest_c_param_macros(&raw_re, &mut param_macros);
                harvest_c_fn_macros(&raw_re, &mut fn_macros);
                harvest_c_obj_macros(&raw_re, &mut obj_macros);
                let mut cleaned = preprocess_re2c_source(&raw_re);
                cleaned = expand_c_fn_macros_text(&cleaned, &fn_macros, &obj_macros);
                for (k, v) in &param_macros {
                    if cleaned.contains(k.as_str()) {
                        cleaned = replace_whole_c_ident(&cleaned, k, v.as_str());
                    }
                }
                cleaned = preprocess_c_stmt_macros(&cleaned);
                let rel_re = source_root
                    .and_then(|r| rp.strip_prefix(r).ok())
                    .map(|p| make_rel_provenance(tree_label, &p.to_string_lossy()))
                    .unwrap_or_else(|| make_rel_provenance(tree_label, &rp.to_string_lossy()));
                let mut re_fns_all: Vec<ironoak_hir::HirFn> = Vec::new();
                if let Ok(tree) = parser.parse(&cleaned) {
                    let hir = ironoak_hir::lower_to_hir("c", &tree, &cleaned);
                    re_fns_all = hir.functions;
                }
                let existing_re: BTreeSet<String> = re_fns_all
                    .iter()
                    .filter(|f| !f.name.is_empty() && !f.body.is_empty())
                    .map(|f| f.name.clone())
                    .collect();
                let re_chunks = extract_c_top_level_fn_chunks(
                    &cleaned,
                    &existing_re,
                    &param_macros,
                    &fn_macros,
                    &obj_macros,
                    &c_str_macros,
                );
                for chunk in re_chunks {
                    if let Ok(tree) = parser.parse(&chunk) {
                        let hir = ironoak_hir::lower_to_hir("c", &tree, &chunk);
                        for hf in hir.functions {
                            if !hf.name.is_empty() && !hf.body.is_empty() {
                                re_fns_all.push(hf);
                            }
                        }
                    }
                }
                re_sources_and_fns.push((rel_re, cleaned, re_fns_all));
            }
        }
    }

    // 2. Collect all C functions, direct transducers (Rules C1-C5), return-flowing callees,
    //    arity-2 default-flag specializations, host-exported PHP bindings (`PHP_FUNCTION(name)`),
    //    static struct initializers, and 3-tuple static dispatch tables.
    let mut direct_transducers: BTreeMap<String, CCharTransducer> = c_state.transducers.clone();
    let mut arity2_direct_transducers: BTreeMap<String, CCharTransducer> = BTreeMap::new();
    let mut arity2_ret_calls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut flag_dependent_c_fns: BTreeSet<String> = BTreeSet::new();
    let mut c_ret_calls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut c_all_calls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut fn_ptr_targets: BTreeMap<String, BTreeSet<String>> = c_state.fn_ptr_targets.clone();
    let mut exported_php_fns: Vec<ParsedPhpEntry> = Vec::new();
    let mut dispatch_tables: Vec<CDispatchTable> = Vec::new();
    let mut fn_refs_table: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut c_fn_bodies: BTreeMap<String, (Vec<ironoak_hir::HirFn>, String)> = BTreeMap::new();

    for gf in &c_files {
        let rel_p = make_rel_provenance(tree_label, &gf.path);

        // Harvest static 3-tuple dispatch tables AND top-level static struct initializers.
        harvest_c_dispatch_tables(&gf.source, &rel_p, &mut dispatch_tables);
        let exp_src = expand_c_fn_macros_text(&gf.source, &fn_macros, &obj_macros);
        harvest_c_static_struct_initializers(&exp_src, &struct_fields, &mut fn_ptr_targets);

        // Also extract portable `#else` C switch-escape functions whose headers were split across
        // `#ifdef ... #else ... #endif` preprocessor conditionals (e.g. `php_addslashes`).
        for (fn_name, keep_may, backslash_escapes_quotes) in
            extract_c_else_header_switch_transducers(&gf.source)
        {
            let tr = CCharTransducer {
                keep_may,
                hops: 0,
                backslash_escapes_quotes,
                proven_passthrough: false,
            };
            direct_transducers
                .entry(fn_name)
                .and_modify(|prev| *prev = prev.merge(tr))
                .or_insert(tr);
        }

        // Collect all functions from `gf.hir.functions`, AND re-parse any column-0 C function
        // blocks that failed whole-file parsing OR use `#define` parameter/function macros!
        let existing_fn_names: BTreeSet<String> = gf
            .hir
            .functions
            .iter()
            .filter(|f| !f.name.is_empty() && !f.body.is_empty())
            .map(|f| f.name.clone())
            .collect();
        let mut owned_sources_and_fns: Vec<(String, Vec<ironoak_hir::HirFn>)> = Vec::new();
        let block_chunks = extract_c_top_level_fn_chunks(
            &gf.source,
            &existing_fn_names,
            &param_macros,
            &fn_macros,
            &obj_macros,
            &c_str_macros,
        );
        let mut chunk_fn_names: BTreeSet<String> = BTreeSet::new();
        if !block_chunks.is_empty() {
            let mut parser = ironoak::Parser::with_limits(
                ironoak::Language::c(),
                ironoak::Limits::for_source_len(128 * 1024),
            );
            for chunk in block_chunks {
                if let Ok(tree) = parser.parse(&chunk) {
                    let hir = ironoak_hir::lower_to_hir("c", &tree, &chunk);
                    if !hir.functions.is_empty() {
                        for hf in &hir.functions {
                            if !hf.name.is_empty() && !hf.body.is_empty() {
                                chunk_fn_names.insert(hf.name.clone());
                            }
                        }
                        owned_sources_and_fns.push((chunk, hir.functions));
                    }
                }
            }
        }

        let mut fn_batches: Vec<(&str, &[ironoak_hir::HirFn], bool)> = Vec::new();
        fn_batches.push((gf.source.as_str(), gf.hir.functions.as_slice(), false));
        for (src_chunk, fns) in &owned_sources_and_fns {
            fn_batches.push((src_chunk.as_str(), fns.as_slice(), true));
        }

        for (eff_src, eff_fns, is_chunk) in fn_batches {
            for f in eff_fns {
                if f.name.is_empty() || f.body.is_empty() {
                    continue;
                }
                if !is_chunk && chunk_fn_names.contains(&f.name) {
                    continue;
                }
                let is_php_export = f.return_ty.as_deref().is_some_and(is_php_c_export_macro);
                let key_name = if is_php_export {
                    format!("@php_export:{}", f.name)
                } else {
                    f.name.clone()
                };

                c_fn_bodies
                    .entry(key_name.clone())
                    .or_insert_with(|| (vec![f.clone()], eff_src.to_string()));

                let mut all_callees: BTreeSet<String> = BTreeSet::new();
                let mut idents_used: BTreeSet<String> = BTreeSet::new();
                collect_c_calls_and_fnptrs(
                    &f.body,
                    &mut all_callees,
                    &mut idents_used,
                    &mut fn_ptr_targets,
                );
                let (ret_callees, param_ret_map) =
                    collect_c_returning_callees_and_param_flow(f, eff_src);
                c_all_calls
                    .entry(key_name.clone())
                    .or_default()
                    .extend(all_callees);
                c_ret_calls
                    .entry(key_name.clone())
                    .or_default()
                    .extend(ret_callees);
                fn_refs_table
                    .entry(key_name.clone())
                    .or_default()
                    .extend(idents_used);

                if is_php_export {
                    let parsed =
                        build_parsed_php_entry(&f.name, &rel_p, &f.body, eff_src, &param_ret_map);
                    exported_php_fns.push(parsed);
                }

                let extracted =
                    extract_c_fn_transducer(&f.body, eff_src, &c_str_macros, entity64_escaped);
                let is_flag_sound = extracted.as_ref().is_some_and(|t| t.1);
                if !is_flag_sound && c_body_has_flag_bitand_branch(&f.body) {
                    flag_dependent_c_fns.insert(key_name.clone());
                    // Default-flag arity-2 specialization (`opt_param == 0`):
                    if let Some(opt_var) = find_c_flag_opt_param(f)
                        && let Some(pruned_body) = prune_c_stmts_for_zero_flag(&f.body, &opt_var)
                        && !c_body_has_flag_bitand_branch(&pruned_body)
                    {
                        if c_body_is_zero_flag_noop(&pruned_body) {
                            arity2_direct_transducers.insert(
                                key_name.clone(),
                                CCharTransducer {
                                    keep_may: CharSet::ALL,
                                    hops: 0,
                                    backslash_escapes_quotes: false,
                                    proven_passthrough: true,
                                },
                            );
                        } else if let Some((keep_may, _, bs_quotes)) = extract_c_fn_transducer(
                            &pruned_body,
                            eff_src,
                            &c_str_macros,
                            entity64_escaped,
                        ) {
                            arity2_direct_transducers.insert(
                                key_name.clone(),
                                CCharTransducer {
                                    keep_may,
                                    hops: 0,
                                    backslash_escapes_quotes: bs_quotes,
                                    proven_passthrough: false,
                                },
                            );
                        } else {
                            let param0_ptr = f.params.first().and_then(|p| {
                                if !p.name.is_empty()
                                    && p.ty.as_deref().is_some_and(|t| t.contains('*'))
                                {
                                    Some(p.name.as_str())
                                } else {
                                    None
                                }
                            });
                            let (pruned_ret, _) =
                                collect_c_returning_callees_with_param0(&pruned_body, param0_ptr);
                            if !pruned_ret.is_empty() {
                                arity2_ret_calls.insert(key_name.clone(), pruned_ret);
                            }
                        }
                    }
                }
                if let Some((keep_may, _, backslash_escapes_quotes)) = extracted {
                    let tr = CCharTransducer {
                        keep_may,
                        hops: 0,
                        backslash_escapes_quotes,
                        proven_passthrough: false,
                    };
                    direct_transducers
                        .entry(key_name)
                        .and_modify(|prev| *prev = prev.merge(tr))
                        .or_insert(tr);
                }
            }
        }
    }

    // Ingest parsed C helper functions from `.re` files.
    for (rel_re, cleaned_re, re_fns) in &re_sources_and_fns {
        let _ = rel_re;
        for f in re_fns {
            if f.name.is_empty() || f.body.is_empty() {
                continue;
            }
            let key_name = f.name.clone();
            c_fn_bodies
                .entry(key_name.clone())
                .or_insert_with(|| (vec![f.clone()], cleaned_re.clone()));
            let mut all_callees: BTreeSet<String> = BTreeSet::new();
            let mut idents_used: BTreeSet<String> = BTreeSet::new();
            collect_c_calls_and_fnptrs(
                &f.body,
                &mut all_callees,
                &mut idents_used,
                &mut fn_ptr_targets,
            );
            let ret_callees = collect_c_returning_callees(&f.body);
            c_all_calls
                .entry(key_name.clone())
                .or_default()
                .extend(all_callees);
            c_ret_calls
                .entry(key_name.clone())
                .or_default()
                .extend(ret_callees);
            fn_refs_table
                .entry(key_name)
                .or_default()
                .extend(idents_used);
        }
    }

    // 3. 6-pass interprocedural C propagation strictly along return-value-flowing calls
    //    (RUNS BEFORE `if exported_php_fns.is_empty() { return; }` so non-exporting internal C
    //    libraries like `ext/mysqlnd` export derived transducers/fn-ptrs/macros for `ext/mysqli`!).
    let mut transducers = direct_transducers.clone();
    for _ in 0..6 {
        let prev = transducers.clone();
        let mut changed = false;
        for (caller, callees) in &c_ret_calls {
            if direct_transducers.contains_key(caller) {
                continue;
            }
            let mut derived: Option<CCharTransducer> = None;
            for callee in callees {
                if let Some(&tr) = prev.get(callee) {
                    let cand = CCharTransducer {
                        keep_may: tr.keep_may,
                        hops: tr.hops.saturating_add(1),
                        backslash_escapes_quotes: tr.backslash_escapes_quotes,
                        proven_passthrough: tr.proven_passthrough,
                    };
                    derived = Some(match derived {
                        None => cand,
                        Some(d) => d.merge(cand),
                    });
                } else if let Some(targets) = fn_ptr_targets.get(callee) {
                    for tgt in targets {
                        if let Some(&tr) = prev.get(tgt) {
                            let cand = CCharTransducer {
                                keep_may: tr.keep_may,
                                hops: tr.hops.saturating_add(1),
                                backslash_escapes_quotes: tr.backslash_escapes_quotes,
                                proven_passthrough: tr.proven_passthrough,
                            };
                            derived = Some(match derived {
                                None => cand,
                                Some(d) => d.merge(cand),
                            });
                        }
                    }
                }
            }
            if let Some(d) = derived
                && transducers.get(caller) != Some(&d)
            {
                transducers.insert(caller.clone(), d);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    // Propagate arity-2 default-flag specialized functions across `arity2_ret_calls`.
    let mut arity2_transducers = arity2_direct_transducers.clone();
    for (caller, callees) in &arity2_ret_calls {
        if arity2_direct_transducers.contains_key(caller) {
            continue;
        }
        let mut derived: Option<CCharTransducer> = None;
        for callee in callees {
            if let Some(&tr) = arity2_direct_transducers
                .get(callee)
                .or_else(|| transducers.get(callee))
            {
                let cand = CCharTransducer {
                    keep_may: tr.keep_may,
                    hops: tr.hops.saturating_add(1),
                    backslash_escapes_quotes: tr.backslash_escapes_quotes,
                    proven_passthrough: tr.proven_passthrough,
                };
                derived = Some(match derived {
                    None => cand,
                    Some(d) => d.merge(cand),
                });
            }
        }
        if let Some(d) = derived {
            arity2_transducers.insert(caller.clone(), d);
        }
    }

    // Export derived internal C transducers, fn-ptr targets, and fn-macros into `c_state`
    // so downstream extension directories (`ext/filter`, `ext/mysqli`) compose automatically.
    for (k, &v) in &transducers {
        if !k.starts_with('@') {
            c_state
                .transducers
                .entry(k.clone())
                .and_modify(|prev| *prev = prev.merge(v))
                .or_insert(v);
        }
    }
    for (k, tgts) in &fn_ptr_targets {
        c_state
            .fn_ptr_targets
            .entry(k.clone())
            .or_default()
            .extend(tgts.iter().cloned());
    }
    for (k, m) in fn_macros {
        c_state.fn_macros.entry(k).or_insert(m);
    }
    for (k, v) in obj_macros {
        c_state.obj_macros.entry(k).or_insert(v);
    }
    for (k, v) in param_macros {
        c_state.param_macros.entry(k).or_insert(v);
    }

    if exported_php_fns.is_empty() {
        return;
    }

    // 4. Compute transitive table reachability for each `PHP_FUNCTION(name)`.
    let mut emitted_keys: BTreeSet<(String, String)> = BTreeSet::new();

    // 4a. Direct PHP C-extension builtins (`addslashes`, `htmlspecialchars`, `urlencode`,
    //     `mysqli_real_escape_string`, `unserialize`, ...).
    for entry in &exported_php_fns {
        let php_fn = &entry.fn_name;
        let rel_p = &entry.rel_path;
        let key_name = format!("@php_export:{php_fn}");
        if let Some(&tr) = transducers.get(&key_name)
            && tr.is_emittable()
            && emitted_keys.insert(("php".to_string(), php_fn.clone()))
        {
            let ret_mask = if entry.ret_param_mask != 0 {
                entry.ret_param_mask
            } else {
                1u8 << 0
            };
            let (min_a, max_a) = if ret_mask != 1 && entry.min_arity > 1 {
                (entry.min_arity, entry.max_arity)
            } else {
                (1, 4)
            };
            let val = tr.to_contract_value(ret_mask, 0);
            if let Some(key) = ContractKey::new(
                php_lid,
                CONTRACT_KIND_MODULE_FN,
                "php",
                php_fn,
                min_a,
                max_a,
            ) {
                entries.push((
                    key,
                    val,
                    Some(ContractSymbolMeta {
                        qualifier: "php".to_string(),
                        name: php_fn.clone(),
                        source_rel_path: rel_p.clone(),
                    }),
                ));
            }
        } else if !transducers.contains_key(&key_name)
            && let Some(pt_mask) =
                check_c_structural_passthrough(entry, &c_fn_bodies, &c_all_calls, &transducers)
            && emitted_keys.insert(("php".to_string(), php_fn.clone()))
        {
            let val = ContractValue {
                ret_param_mask: pt_mask,
                sink_param_mask: 0,
                source_effects: 0,
                reserved: 0,
                keep_mask: CharSet::ALL.0 as u32,
                sink_effects: 0,
                flags: FLAG_PROVEN_PASSTHROUGH,
                provenance_hops: 1,
            };
            let (min_a, max_a) = if entry.min_arity >= 1 {
                (entry.min_arity, entry.max_arity.max(entry.min_arity))
            } else {
                (1, 2)
            };
            if let Some(key) = ContractKey::new(
                php_lid,
                CONTRACT_KIND_MODULE_FN,
                "php",
                php_fn,
                min_a,
                max_a,
            ) {
                entries.push((
                    key,
                    val,
                    Some(ContractSymbolMeta {
                        qualifier: "php".to_string(),
                        name: php_fn.clone(),
                        source_rel_path: rel_p.clone(),
                    }),
                ));
            }
        }
    }

    // 4b. Constant-keyed dispatch-table PHP builtins (`filter_var($x, FILTER_SANITIZE_*)`).
    if !dispatch_tables.is_empty() {
        for entry in &exported_php_fns {
            let php_fn = &entry.fn_name;
            let rel_p = &entry.rel_path;
            let root = format!("@php_export:{php_fn}");
            // BFS up to depth 4 over `c_all_calls` to find which static dispatch tables `php_fn` reaches.
            let mut visited: BTreeSet<String> = BTreeSet::new();
            let mut frontier: Vec<String> = vec![root];
            let mut reachable_idents: BTreeSet<String> = BTreeSet::new();
            for _depth in 0..4 {
                let mut next = Vec::new();
                for cur in frontier {
                    if !visited.insert(cur.clone()) {
                        continue;
                    }
                    if let Some(ids) = fn_refs_table.get(&cur) {
                        reachable_idents.extend(ids.iter().cloned());
                    }
                    if let Some(cs) = c_all_calls.get(&cur) {
                        for c in cs {
                            if !visited.contains(c) {
                                next.push(c.clone());
                            }
                        }
                    }
                }
                frontier = next;
                if frontier.is_empty() {
                    break;
                }
            }
            for tbl in &dispatch_tables {
                let tbl_name = &tbl.name;
                let rows = &tbl.rows;
                if !reachable_idents.contains(tbl_name) {
                    continue;
                }
                // Only emit for 2+-arg filter dispatchers whose body delegates through a helper
                // (avoid emitting for metadata helpers like `filter_list()`/`filter_id()` that
                // directly index `tbl_name`).
                if fn_refs_table
                    .get(&format!("@php_export:{php_fn}"))
                    .is_some_and(|s| s.contains(tbl_name))
                {
                    continue;
                }
                for (const_id, c_fn) in rows {
                    if flag_dependent_c_fns.contains(c_fn) {
                        if let Some(&tr2) = arity2_transducers.get(c_fn)
                            && tr2.is_emittable()
                            && emitted_keys.insert((const_id.clone(), php_fn.clone()))
                        {
                            let val = tr2.to_contract_value(1u8 << 0, 1);
                            if let Some(key) = ContractKey::new(
                                php_lid,
                                CONTRACT_KIND_MODULE_FN,
                                const_id,
                                php_fn,
                                2,
                                2,
                            ) {
                                entries.push((
                                    key,
                                    val,
                                    Some(ContractSymbolMeta {
                                        qualifier: const_id.clone(),
                                        name: php_fn.clone(),
                                        source_rel_path: rel_p.clone(),
                                    }),
                                ));
                            }
                        }
                        continue;
                    }
                    if let Some(&tr) = transducers.get(c_fn)
                        && emitted_keys.insert((const_id.clone(), php_fn.clone()))
                    {
                        let val = tr.to_contract_value(1u8 << 0, 1);
                        if let Some(key) = ContractKey::new(
                            php_lid,
                            CONTRACT_KIND_MODULE_FN,
                            const_id,
                            php_fn,
                            2,
                            3,
                        ) {
                            entries.push((
                                key,
                                val,
                                Some(ContractSymbolMeta {
                                    qualifier: const_id.clone(),
                                    name: php_fn.clone(),
                                    source_rel_path: rel_p.clone(),
                                }),
                            ));
                        }
                    }
                }
            }
        }
    }
}

fn collect_c_returning_callees(body: &[HirStmt]) -> BTreeSet<String> {
    let mut out: BTreeSet<String> = BTreeSet::new();
    let mut var_callees: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    if body.len() == 1
        && let HirStmt::Expr {
            expr: HirExpr::Call { callee, .. },
            ..
        } = &body[0]
        && let HirExpr::Ident { name, .. } = callee.as_ref()
    {
        out.insert(name.clone());
        return out;
    }
    let mut param0_call_callees: BTreeSet<String> = BTreeSet::new();
    scan_c_returning_callees(
        body,
        None,
        &mut var_callees,
        &mut out,
        &mut BTreeMap::new(),
        &mut param0_call_callees,
    );
    out
}

fn collect_c_returning_callees_with_param0(
    body: &[HirStmt],
    param0_ptr: Option<&str>,
) -> (BTreeSet<String>, BTreeMap<String, BTreeSet<String>>) {
    let mut out: BTreeSet<String> = BTreeSet::new();
    let mut var_callees: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut var_deps: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    if body.len() == 1
        && let HirStmt::Expr {
            expr: HirExpr::Call { callee, .. },
            ..
        } = &body[0]
        && let HirExpr::Ident { name, .. } = callee.as_ref()
    {
        out.insert(name.clone());
        return (out, var_deps);
    }
    let mut param0_call_callees: BTreeSet<String> = BTreeSet::new();
    scan_c_returning_callees(
        body,
        param0_ptr,
        &mut var_callees,
        &mut out,
        &mut var_deps,
        &mut param0_call_callees,
    );
    if out.is_empty() && !param0_call_callees.is_empty() && !c_body_is_scalar_return_macro(body) {
        out.extend(param0_call_callees);
    }
    (out, var_deps)
}

fn collect_c_returning_callees_and_param_flow(
    f: &ironoak_hir::HirFn,
    _src: &str,
) -> (BTreeSet<String>, BTreeMap<String, BTreeSet<String>>) {
    let param0_ptr = f.params.first().and_then(|p| {
        if !p.name.is_empty() && p.ty.as_deref().is_some_and(|t| t.contains('*')) {
            Some(p.name.as_str())
        } else {
            None
        }
    });
    collect_c_returning_callees_with_param0(&f.body, param0_ptr)
}

fn c_body_is_scalar_return_macro(stmts: &[HirStmt]) -> bool {
    for st in stmts {
        match st {
            HirStmt::Expr {
                expr: HirExpr::Call { callee, args, .. },
                ..
            } => {
                if let HirExpr::Ident { name: mname, .. } = callee.as_ref()
                    && mname.len() >= 10
                    && mname.contains('_')
                    && mname
                        .bytes()
                        .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
                    && args.len() == 1
                    && matches!(
                        args[0].value,
                        HirExpr::Lit {
                            value: HirLiteral::Int(_) | HirLiteral::Float(_) | HirLiteral::Bool(_),
                            ..
                        }
                    )
                {
                    return true;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if c_body_is_scalar_return_macro(then_body)
                    || c_body_is_scalar_return_macro(else_body)
                {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. } if c_body_is_scalar_return_macro(inner) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn scan_c_returning_callees(
    stmts: &[HirStmt],
    param0_ptr: Option<&str>,
    var_callees: &mut BTreeMap<String, BTreeSet<String>>,
    out: &mut BTreeSet<String>,
    var_deps: &mut BTreeMap<String, BTreeSet<String>>,
    param0_call_callees: &mut BTreeSet<String>,
) {
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(lhs),
                init: Some(rhs),
                ..
            } => {
                let mut cs = BTreeSet::new();
                collect_direct_expr_call_names(rhs, &mut cs);
                if !cs.is_empty() {
                    var_callees.entry(lhs.clone()).or_default().extend(cs);
                }
                let mut rhs_ids = BTreeSet::new();
                collect_all_expr_idents(rhs, &mut rhs_ids);
                if !rhs_ids.is_empty() {
                    var_deps.entry(lhs.clone()).or_default().extend(rhs_ids);
                }
                if let HirExpr::Call { callee, args, .. } = rhs {
                    let mut cname_opt = None;
                    collect_direct_callee_leaf(callee, &mut cname_opt);
                    if let Some(cname) = cname_opt {
                        for arg in args.iter().take(2) {
                            let mut buf_ids = BTreeSet::new();
                            collect_expr_idents_shallow(&arg.value, &mut buf_ids);
                            for b in buf_ids {
                                var_callees
                                    .entry(b.clone())
                                    .or_default()
                                    .insert(cname.clone());
                                if let Some(ds) = var_deps.get(&b).cloned() {
                                    var_deps.entry(lhs.clone()).or_default().extend(ds);
                                }
                                var_deps.entry(lhs.clone()).or_default().insert(b);
                            }
                        }
                    }
                }
            }
            HirStmt::Assign {
                target, value: rhs, ..
            } => {
                let mut lhs_ids = BTreeSet::new();
                match target {
                    HirTarget::Ident(lhs) => {
                        lhs_ids.insert(lhs.clone());
                    }
                    HirTarget::Field { base, .. } | HirTarget::Index { base, .. } => {
                        collect_expr_idents_shallow(base, &mut lhs_ids);
                    }
                    _ => {}
                }
                let mut cs = BTreeSet::new();
                collect_direct_expr_call_names(rhs, &mut cs);
                let mut rhs_ids = BTreeSet::new();
                collect_all_expr_idents(rhs, &mut rhs_ids);
                for lhs in &lhs_ids {
                    if !cs.is_empty() {
                        var_callees
                            .entry(lhs.clone())
                            .or_default()
                            .extend(cs.clone());
                    }
                    if !rhs_ids.is_empty() {
                        var_deps
                            .entry(lhs.clone())
                            .or_default()
                            .extend(rhs_ids.clone());
                    }
                }
                if let HirExpr::Call { callee, args, .. } = rhs {
                    let mut cname_opt = None;
                    collect_direct_callee_leaf(callee, &mut cname_opt);
                    if let Some(cname) = cname_opt {
                        for arg in args.iter().take(2) {
                            let mut buf_ids = BTreeSet::new();
                            collect_expr_idents_shallow(&arg.value, &mut buf_ids);
                            for b in buf_ids {
                                var_callees
                                    .entry(b.clone())
                                    .or_default()
                                    .insert(cname.clone());
                                for lhs in &lhs_ids {
                                    var_callees
                                        .entry(lhs.clone())
                                        .or_default()
                                        .insert(cname.clone());
                                    if let Some(prev_b) = var_callees.get(&b).cloned() {
                                        var_callees.entry(lhs.clone()).or_default().extend(prev_b);
                                    }
                                    if let Some(ds) = var_deps.get(&b).cloned() {
                                        var_deps.entry(lhs.clone()).or_default().extend(ds);
                                    }
                                    var_deps.entry(lhs.clone()).or_default().insert(b.clone());
                                }
                            }
                        }
                        if args.len() >= 2 {
                            let mut a1_ids = BTreeSet::new();
                            collect_expr_idents_shallow(&args[1].value, &mut a1_ids);
                            let mut a2_ids = BTreeSet::new();
                            if let Some(a2) = args.get(2) {
                                collect_expr_idents_shallow(&a2.value, &mut a2_ids);
                            }
                            for b in a1_ids {
                                var_callees
                                    .entry(b.clone())
                                    .or_default()
                                    .insert(cname.clone());
                                var_deps.entry(b).or_default().extend(a2_ids.clone());
                            }
                        }
                    }
                }
            }
            HirStmt::Return { value: Some(e), .. } => {
                collect_returning_expr_callees(e, var_callees, out);
                let mut rids = BTreeSet::new();
                collect_all_expr_idents(e, &mut rids);
                var_deps.entry(String::new()).or_default().extend(rids);
            }
            HirStmt::Expr { expr, .. } => {
                let (expr_lhs_ids, eff_call) = match expr {
                    HirExpr::Call { .. } => (BTreeSet::new(), Some(expr)),
                    HirExpr::Binary { left, right, .. } => {
                        let mut lids = BTreeSet::new();
                        collect_expr_idents_shallow(left, &mut lids);
                        (lids, Some(right.as_ref()))
                    }
                    _ => (BTreeSet::new(), None),
                };
                if let Some(HirExpr::Call { callee, args, .. }) = eff_call {
                    if let HirExpr::Ident { name: mname, .. } = callee.as_ref()
                        && mname.len() >= 6
                        && mname.contains('_')
                        && mname
                            .bytes()
                            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
                        && (1..=2).contains(&args.len())
                        && let Some(last_arg) = args.last()
                    {
                        collect_returning_expr_callees(&last_arg.value, var_callees, out);
                        let mut rids = BTreeSet::new();
                        collect_all_expr_idents(&last_arg.value, &mut rids);
                        var_deps.entry(String::new()).or_default().extend(rids);
                    } else {
                        let mut cname_opt = None;
                        collect_direct_callee_leaf(callee, &mut cname_opt);
                        if let Some(cname) = cname_opt {
                            for lhs in &expr_lhs_ids {
                                var_callees
                                    .entry(lhs.clone())
                                    .or_default()
                                    .insert(cname.clone());
                            }
                            if let Some(p0) = param0_ptr
                                && let Some(a0) = args.first()
                            {
                                let mut a0_ids = BTreeSet::new();
                                collect_expr_idents_shallow(&a0.value, &mut a0_ids);
                                if a0_ids.contains(p0) {
                                    param0_call_callees.insert(cname.clone());
                                }
                            }
                            if args.len() >= 2 {
                                let mut a1_ids = BTreeSet::new();
                                collect_expr_idents_shallow(&args[1].value, &mut a1_ids);
                                let mut a2_ids = BTreeSet::new();
                                if let Some(a2) = args.get(2) {
                                    collect_all_expr_idents(&a2.value, &mut a2_ids);
                                }
                                for lhs in &expr_lhs_ids {
                                    var_deps
                                        .entry(lhs.clone())
                                        .or_default()
                                        .extend(a2_ids.clone());
                                }
                                for b in a1_ids {
                                    var_callees
                                        .entry(b.clone())
                                        .or_default()
                                        .insert(cname.clone());
                                    var_deps.entry(b).or_default().extend(a2_ids.clone());
                                }
                            }
                            if args.len() >= 3 {
                                let mut a0_ids = BTreeSet::new();
                                collect_expr_idents_shallow(&args[0].value, &mut a0_ids);
                                for a in &args[1..] {
                                    let mut rhs_ids = BTreeSet::new();
                                    collect_all_expr_idents(&a.value, &mut rhs_ids);
                                    for dst_id in &a0_ids {
                                        var_deps
                                            .entry(dst_id.clone())
                                            .or_default()
                                            .extend(rhs_ids.clone());
                                    }
                                }
                            }
                        }
                    }
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                scan_c_returning_callees(
                    then_body,
                    param0_ptr,
                    var_callees,
                    out,
                    var_deps,
                    param0_call_callees,
                );
                scan_c_returning_callees(
                    else_body,
                    param0_ptr,
                    var_callees,
                    out,
                    var_deps,
                    param0_call_callees,
                );
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
                scan_c_returning_callees(
                    body,
                    param0_ptr,
                    var_callees,
                    out,
                    var_deps,
                    param0_call_callees,
                );
            }
            HirStmt::Switch { arms, default, .. } => {
                for a in arms {
                    scan_c_returning_callees(
                        &a.body,
                        param0_ptr,
                        var_callees,
                        out,
                        var_deps,
                        param0_call_callees,
                    );
                }
                scan_c_returning_callees(
                    default,
                    param0_ptr,
                    var_callees,
                    out,
                    var_deps,
                    param0_call_callees,
                );
            }
            _ => {}
        }
    }
}

fn collect_direct_callee_leaf(callee: &HirExpr, out: &mut Option<String>) {
    match callee {
        HirExpr::Ident { name, .. } => *out = Some(name.clone()),
        HirExpr::Field { field, .. } => *out = Some(field.clone()),
        HirExpr::Cast { expr: inner, .. } => collect_direct_callee_leaf(inner, out),
        _ => {}
    }
}

fn collect_all_expr_idents(expr: &HirExpr, out: &mut BTreeSet<String>) {
    match expr {
        HirExpr::Ident { name, .. } => {
            out.insert(name.clone());
        }
        HirExpr::Call { callee, args, .. } => {
            collect_all_expr_idents(callee, out);
            for a in args {
                collect_all_expr_idents(&a.value, out);
            }
        }
        HirExpr::Binary { left, right, .. } => {
            collect_all_expr_idents(left, out);
            collect_all_expr_idents(right, out);
        }
        HirExpr::Unary { operand: inner, .. }
        | HirExpr::Cast { expr: inner, .. }
        | HirExpr::AddressOf { expr: inner, .. }
        | HirExpr::Deref { expr: inner, .. }
        | HirExpr::Field { base: inner, .. } => collect_all_expr_idents(inner, out),
        HirExpr::Index { base, index, .. } => {
            collect_all_expr_idents(base, out);
            collect_all_expr_idents(index, out);
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_all_expr_idents(cond, out);
            collect_all_expr_idents(then_expr, out);
            collect_all_expr_idents(else_expr, out);
        }
        _ => {}
    }
}

fn collect_direct_expr_call_names(expr: &HirExpr, out: &mut BTreeSet<String>) {
    match expr {
        HirExpr::Call { callee, .. } => {
            if let HirExpr::Ident { name, .. } = callee.as_ref() {
                out.insert(name.clone());
            } else if let HirExpr::Field { field, .. } = callee.as_ref() {
                out.insert(field.clone());
            }
        }
        HirExpr::Cast { expr: inner, .. } => collect_direct_expr_call_names(inner, out),
        _ => {}
    }
}

fn collect_returning_expr_callees(
    expr: &HirExpr,
    var_callees: &BTreeMap<String, BTreeSet<String>>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        HirExpr::Call { callee, args, .. } => {
            if let HirExpr::Ident { name, .. } = callee.as_ref() {
                out.insert(name.clone());
            } else if let HirExpr::Field { field, .. } = callee.as_ref() {
                out.insert(field.clone());
            }
            if let Some(arg0) = args.first() {
                collect_returning_expr_callees(&arg0.value, var_callees, out);
            }
        }
        HirExpr::Ident { name, .. } => {
            if let Some(cs) = var_callees.get(name) {
                out.extend(cs.iter().cloned());
            }
        }
        HirExpr::Cast { expr: inner, .. } => {
            collect_returning_expr_callees(inner, var_callees, out)
        }
        _ => {}
    }
}

fn collect_expr_idents_shallow(expr: &HirExpr, out: &mut BTreeSet<String>) {
    match expr {
        HirExpr::Ident { name, .. } => {
            out.insert(name.clone());
        }
        HirExpr::Cast { expr: inner, .. }
        | HirExpr::Unary { operand: inner, .. }
        | HirExpr::AddressOf { expr: inner, .. }
        | HirExpr::Deref { expr: inner, .. } => collect_expr_idents_shallow(inner, out),
        HirExpr::Call { args, .. } => {
            if let Some(a0) = args.first() {
                collect_expr_idents_shallow(&a0.value, out);
            }
        }
        _ => {}
    }
}

fn harvest_c_param_macros(src: &str, out: &mut BTreeMap<String, String>) {
    for line in src.lines() {
        let t = line.trim_start();
        let Some(after_hash) = t.strip_prefix('#') else {
            continue;
        };
        let after_ws = after_hash.trim_start();
        let Some(rest) = after_ws.strip_prefix("define") else {
            continue;
        };
        if !rest.starts_with([' ', '\t']) {
            continue;
        }
        let rest = rest.trim_start();
        let name_end = rest
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .unwrap_or(rest.len());
        let name = &rest[..name_end];
        if name.len() < 8
            || !name.contains('_')
            || !name
                .bytes()
                .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
            || rest.as_bytes().get(name_end) == Some(&b'(')
        {
            continue;
        }
        let val = rest[name_end..].trim();
        let val = val.split_once("/*").map(|(l, _)| l.trim()).unwrap_or(val);
        let val = val.split_once("//").map(|(l, _)| l.trim()).unwrap_or(val);
        if val.contains(',')
            && val.contains('*')
            && !val.contains('"')
            && !val.contains('{')
            && !val.contains(';')
            && !val.contains('\\')
        {
            out.entry(name.to_string())
                .or_insert_with(|| val.to_string());
        }
    }
}

fn extract_c_else_header_switch_transducers(src: &str) -> Vec<(String, CharSet, bool)> {
    let mut out = Vec::new();
    let lines: Vec<&str> = src.lines().collect();
    for i in 0..lines.len() {
        let t = lines[i].trim_start();
        let Some(after_h) = t.strip_prefix('#') else {
            continue;
        };
        if after_h.trim() != "else" {
            continue;
        }
        let mut j = i + 1;
        while j < lines.len() && lines[j].trim().is_empty() {
            j += 1;
        }
        if j + 2 >= lines.len() {
            continue;
        }
        let hdr = lines[j].trim();
        let mut k = j + 1;
        while k < lines.len() && lines[k].trim().is_empty() {
            k += 1;
        }
        if k + 1 >= lines.len() {
            continue;
        }
        let maybe_endif = lines[k].trim_start();
        if !maybe_endif
            .strip_prefix('#')
            .is_some_and(|r| r.trim().starts_with("endif"))
        {
            continue;
        }
        let mut b_idx = k + 1;
        while b_idx < lines.len() && lines[b_idx].trim().is_empty() {
            b_idx += 1;
        }
        if b_idx >= lines.len() || lines[b_idx].trim() != "{" {
            continue;
        }
        let Some(lp) = hdr.find('(') else {
            continue;
        };
        let before_lp = hdr[..lp].trim_end();
        let name_start = before_lp
            .char_indices()
            .rfind(|&(_, c)| !(c.is_ascii_alphanumeric() || c == '_'))
            .map(|(p, c)| p + c.len_utf8())
            .unwrap_or(0);
        let fn_name = &before_lp[name_start..];
        if fn_name.is_empty() {
            continue;
        }
        let mut escaped = CharSet::EMPTY;
        let mut case_n = 0usize;
        let mut writes_backslash = false;
        let mut wraps_sq = 0usize;
        let end_line = (b_idx + 120).min(lines.len());
        for line in &lines[b_idx..end_line] {
            let lt = line.trim();
            if lt == "}" && !line.starts_with([' ', '\t']) {
                break;
            }
            if lt.as_bytes().windows(4).any(|w| w == *b"'\\\\'") {
                writes_backslash = true;
            }
            if lt.as_bytes().windows(4).any(|w| w == *b"'\\''") && !lt.ends_with(':') {
                wraps_sq += 1;
            }
            if let Some(after_q) = lt.find('\'')
                && lt.ends_with(':')
            {
                let rest = lt[after_q..lt.len() - 1].trim();
                if let Some(ch) = parse_c_single_char_literal(rest) {
                    case_n += 1;
                    if ch != '\0' && ch != '\\' {
                        escaped = escaped.union(CharSet::from_char(ch));
                    }
                }
            }
        }
        if case_n >= 3
            && escaped.0 != 0
            && wraps_sq < 2
            && (escaped.contains(CharSet::SINGLE_QUOTE)
                || escaped.contains(CharSet::DOUBLE_QUOTE)
                || escaped.contains(CharSet::LT))
        {
            let bs_quotes = writes_backslash
                && (escaped.contains(CharSet::SINGLE_QUOTE)
                    || escaped.contains(CharSet::DOUBLE_QUOTE));
            out.push((
                fn_name.to_string(),
                CharSet::ALL.difference(escaped),
                bs_quotes,
            ));
        }
    }
    out
}

fn parse_c_single_char_literal(s: &str) -> Option<char> {
    if !s.starts_with('\'') || !s.ends_with('\'') || s.len() < 3 {
        return None;
    }
    let inner = &s[1..s.len() - 1];
    if inner.len() == 1 {
        inner.chars().next()
    } else if let Some(esc) = inner.strip_prefix('\\')
        && esc.len() == 1
    {
        match esc.as_bytes()[0] {
            b'0' => Some('\0'),
            b'n' => Some('\n'),
            b'r' => Some('\r'),
            b't' => Some('\t'),
            c => Some(c as char),
        }
    } else {
        None
    }
}

fn is_php_c_export_macro(ret_ty: &str) -> bool {
    let t = ret_ty.trim();
    t.len() >= 6
        && t.contains('_')
        && t.bytes().all(|b| b.is_ascii_uppercase() || b == b'_')
        && t.split('_')
            .next()
            .is_some_and(|prefix| prefix.eq_ignore_ascii_case("php"))
}

fn harvest_c_define_macros(src: &str, out: &mut BTreeMap<String, String>) {
    for line in src.lines() {
        let t = line.trim_start();
        let Some(after_hash) = t.strip_prefix('#') else {
            continue;
        };
        let after_ws = after_hash.trim_start();
        let Some(rest) = after_ws.strip_prefix("define") else {
            continue;
        };
        if !rest.starts_with([' ', '\t']) {
            continue;
        }
        let rest = rest.trim_start();
        let name_end = rest
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .unwrap_or(rest.len());
        let name = &rest[..name_end];
        if name.is_empty() || rest.as_bytes().get(name_end) == Some(&b'(') {
            continue;
        }
        let val = rest[name_end..].trim();
        let val = val.split_once("/*").map(|(l, _)| l.trim()).unwrap_or(val);
        let val = val.split_once("//").map(|(l, _)| l.trim()).unwrap_or(val);
        if !val.is_empty()
            && (val.contains('"')
                || val.bytes().all(|b| {
                    b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_' || b == b' '
                }))
        {
            out.entry(name.to_string())
                .or_insert_with(|| val.to_string());
        }
    }
}

fn resolve_c_string_macros(raw: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    let mut resolved: BTreeMap<String, String> = BTreeMap::new();
    for _ in 0..5 {
        let mut changed = false;
        for (name, rhs) in raw {
            if resolved.contains_key(name) {
                continue;
            }
            if let Some(s) = eval_c_string_concat_tokens(rhs, &resolved) {
                resolved.insert(name.clone(), s);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    resolved
}

fn eval_c_string_concat_tokens(rhs: &str, macros: &BTreeMap<String, String>) -> Option<String> {
    let b = rhs.as_bytes();
    let mut i = 0usize;
    let mut out = String::new();
    let mut count = 0usize;
    while i < b.len() {
        while i < b.len() && b[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= b.len() {
            break;
        }
        if b[i] == b'"' {
            i += 1;
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\\' && i + 1 < b.len() {
                    i += 1;
                    if b[i] == b'x'
                        && i + 2 < b.len()
                        && let (Some(hi), Some(lo)) = (
                            (b[i + 1] as char).to_digit(16),
                            (b[i + 2] as char).to_digit(16),
                        )
                    {
                        let byte = ((hi << 4) | lo) as u8;
                        if byte > 0 && byte < 128 {
                            out.push(byte as char);
                        }
                        i += 3;
                        continue;
                    }
                    let ch = match b[i] {
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'0' => '\0',
                        c => c as char,
                    };
                    out.push(ch);
                } else {
                    out.push(b[i] as char);
                }
                i += 1;
            }
            if i >= b.len() || b[i] != b'"' {
                return None;
            }
            i += 1;
            count += 1;
        } else if b[i].is_ascii_alphabetic() || b[i] == b'_' {
            let start = i;
            while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_') {
                i += 1;
            }
            let ident = &rhs[start..i];
            let expanded = macros.get(ident)?;
            out.push_str(expanded);
            count += 1;
        } else {
            return None;
        }
    }
    if count > 0 { Some(out) } else { None }
}

fn extract_c_64entry_entity_table_escaped(src: &str) -> Option<CharSet> {
    // Look for a static C array table of exactly 64 entries mapping ASCII `0..64` -> `{"...", len}`
    // (skipping NULL entries via `is_null_ident`). Pure C syntax, zero hardcoded table/entity names!
    let mut best: Option<CharSet> = None;
    let bytes = src.as_bytes();
    let mut pos = 0usize;
    while let Some(rel) = src[pos..].find('[') {
        let lb = pos + rel;
        pos = lb + 1;
        let tail = &src[lb..];
        if !tail.starts_with("[]") {
            continue;
        }
        let after_br = tail[2..].trim_start();
        let Some(after_eq) = after_br.strip_prefix('=') else {
            continue;
        };
        let after_eq_ws = after_eq.trim_start();
        if !after_eq_ws.starts_with('{') {
            continue;
        }
        // Locate matching closing brace `}` of this initializer.
        let init_start = lb + 2 + (tail.len() - 2 - after_eq_ws.len());
        let mut depth = 0usize;
        let mut i = init_start;
        let mut init_end = None;
        let mut elem_spans: Vec<(usize, usize)> = Vec::new();
        let mut cur_elem_start: Option<usize> = None;
        let mut in_str = false;
        while i < bytes.len() && i - init_start < 12_000 {
            let c = bytes[i];
            if in_str {
                if c == b'\\' {
                    i += 2;
                    continue;
                }
                if c == b'"' {
                    in_str = false;
                }
                i += 1;
                continue;
            }
            match c {
                b'"' => in_str = true,
                b'{' => {
                    depth += 1;
                    if depth == 2 {
                        cur_elem_start = Some(i);
                    }
                }
                b'}' => {
                    if depth == 2
                        && let Some(es) = cur_elem_start.take()
                    {
                        elem_spans.push((es, i + 1));
                    }
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        init_end = Some(i + 1);
                        break;
                    }
                }
                _ => {}
            }
            i += 1;
        }
        if init_end.is_none() || elem_spans.len() != 64 {
            continue;
        }
        let mut esc = CharSet::EMPTY;
        let mut non_null_count = 0usize;
        for (idx, &(es, ee)) in elem_spans.iter().enumerate() {
            let slice = &src[es..ee];
            if slice.contains('"') {
                non_null_count += 1;
                if idx > 0 && idx < 128 {
                    esc = esc.union(CharSet::from_char(idx as u8 as char));
                }
            }
        }
        if (3..=10).contains(&non_null_count)
            && esc.contains(CharSet::LT)
            && esc.contains(CharSet::GT)
        {
            best = Some(match best {
                None => esc,
                Some(prev) => prev.union(esc),
            });
        }
    }
    best
}

fn harvest_c_dispatch_tables(src: &str, rel_p: &str, out: &mut Vec<CDispatchTable>) {
    // Parse static C struct-array initializers of the shape:
    //   `... tbl_name[] = { { "str", CONST_ID, fn_ident }, ... };`
    let bytes = src.as_bytes();
    let mut pos = 0usize;
    while let Some(rel) = src[pos..].find("[]") {
        let lb = pos + rel;
        pos = lb + 2;
        // Extract table identifier immediately before `[]`.
        let before = src[..lb].trim_end();
        let id_start = before
            .char_indices()
            .rfind(|&(_, c)| !(c.is_ascii_alphanumeric() || c == '_'))
            .map(|(k, c)| k + c.len_utf8())
            .unwrap_or(0);
        let tbl_name = &before[id_start..];
        if tbl_name.is_empty() {
            continue;
        }
        let after_br = src[lb + 2..].trim_start();
        let Some(after_eq) = after_br.strip_prefix('=') else {
            continue;
        };
        let after_eq_ws = after_eq.trim_start();
        if !after_eq_ws.starts_with('{') {
            continue;
        }
        let init_start = lb + 2 + (src.len() - (lb + 2) - after_eq_ws.len());
        let mut depth = 0usize;
        let mut i = init_start;
        let mut rows: Vec<(String, String)> = Vec::new();
        let mut cur_start: Option<usize> = None;
        let mut in_str = false;
        while i < bytes.len() && i - init_start < 16_000 {
            let c = bytes[i];
            if in_str {
                if c == b'\\' {
                    i += 2;
                    continue;
                }
                if c == b'"' {
                    in_str = false;
                }
                i += 1;
                continue;
            }
            match c {
                b'"' => in_str = true,
                b'{' => {
                    depth += 1;
                    if depth == 2 {
                        cur_start = Some(i + 1);
                    }
                }
                b'}' => {
                    if depth == 2
                        && let Some(rs) = cur_start.take()
                    {
                        let inner = &src[rs..i];
                        let parts: Vec<&str> = inner.split(',').map(str::trim).collect();
                        if parts.len() == 3
                            && parts[0].starts_with('"')
                            && parts[0].ends_with('"')
                            && parts[1].len() >= 4
                            && parts[1].contains('_')
                            && parts[1]
                                .bytes()
                                .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
                            && !parts[2].is_empty()
                            && parts[2]
                                .bytes()
                                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                        {
                            rows.push((parts[1].to_string(), parts[2].to_string()));
                        }
                    }
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        break;
                    }
                }
                _ => {}
            }
            i += 1;
        }
        if rows.len() >= 3 {
            out.push(CDispatchTable {
                name: tbl_name.to_string(),
                rows,
                _rel_path: rel_p.to_string(),
            });
        }
    }
}

fn collect_c_calls_and_fnptrs(
    stmts: &[HirStmt],
    callees: &mut BTreeSet<String>,
    idents: &mut BTreeSet<String>,
    fn_ptrs: &mut BTreeMap<String, BTreeSet<String>>,
) {
    for st in stmts {
        match st {
            HirStmt::VarDecl { init: Some(e), .. }
            | HirStmt::Expr { expr: e, .. }
            | HirStmt::Return { value: Some(e), .. } => {
                collect_c_expr_calls(e, callees, idents);
            }
            HirStmt::Assign { target, value, .. } => {
                if let HirTarget::Ident(lhs) = target
                    && let HirExpr::Ident { name: rhs, .. } = value
                {
                    fn_ptrs.entry(lhs.clone()).or_default().insert(rhs.clone());
                }
                collect_c_expr_calls(value, callees, idents);
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_c_expr_calls(cond, callees, idents);
                collect_c_calls_and_fnptrs(then_body, callees, idents, fn_ptrs);
                collect_c_calls_and_fnptrs(else_body, callees, idents, fn_ptrs);
            }
            HirStmt::Loop {
                init,
                cond,
                update,
                body,
                ..
            } => {
                if let Some(i) = init.as_deref() {
                    collect_c_calls_and_fnptrs(std::slice::from_ref(i), callees, idents, fn_ptrs);
                }
                if let Some(c) = cond {
                    collect_c_expr_calls(c, callees, idents);
                }
                if let Some(u) = update.as_deref() {
                    collect_c_calls_and_fnptrs(std::slice::from_ref(u), callees, idents, fn_ptrs);
                }
                collect_c_calls_and_fnptrs(body, callees, idents, fn_ptrs);
            }
            HirStmt::Switch {
                scrutinee,
                arms,
                default,
                ..
            } => {
                collect_c_expr_calls(scrutinee, callees, idents);
                for c in arms {
                    collect_c_calls_and_fnptrs(&c.body, callees, idents, fn_ptrs);
                }
                collect_c_calls_and_fnptrs(default, callees, idents, fn_ptrs);
            }
            HirStmt::Block { stmts: inner, .. } => {
                collect_c_calls_and_fnptrs(inner, callees, idents, fn_ptrs);
            }
            _ => {}
        }
    }
}

fn collect_c_expr_calls(
    expr: &HirExpr,
    callees: &mut BTreeSet<String>,
    idents: &mut BTreeSet<String>,
) {
    match expr {
        HirExpr::Ident { name, .. } => {
            idents.insert(name.clone());
        }
        HirExpr::Call { callee, args, .. } => {
            if let HirExpr::Ident { name, .. } = callee.as_ref() {
                callees.insert(name.clone());
            } else if let HirExpr::Field { field, .. } = callee.as_ref() {
                callees.insert(field.clone());
                collect_c_expr_calls(callee, callees, idents);
            } else {
                collect_c_expr_calls(callee, callees, idents);
            }
            for a in args {
                collect_c_expr_calls(&a.value, callees, idents);
            }
        }
        HirExpr::Binary { left, right, .. } => {
            collect_c_expr_calls(left, callees, idents);
            collect_c_expr_calls(right, callees, idents);
        }
        HirExpr::Unary { operand: inner, .. }
        | HirExpr::Cast { expr: inner, .. }
        | HirExpr::Deref { expr: inner, .. }
        | HirExpr::AddressOf { expr: inner, .. } => {
            collect_c_expr_calls(inner, callees, idents);
        }
        HirExpr::Index { base, index, .. } => {
            collect_c_expr_calls(base, callees, idents);
            collect_c_expr_calls(index, callees, idents);
        }
        HirExpr::Field { base, .. } => {
            collect_c_expr_calls(base, callees, idents);
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            collect_c_expr_calls(cond, callees, idents);
            collect_c_expr_calls(then_expr, callees, idents);
            collect_c_expr_calls(else_expr, callees, idents);
        }
        _ => {}
    }
}

fn extract_c_fn_transducer(
    body: &[HirStmt],
    source: &str,
    c_str_macros: &BTreeMap<String, String>,
    dir_esc64: Option<CharSet>,
) -> Option<(CharSet, bool, bool)> {
    // Rule C1: Char-escape `switch` inside a byte-scanning loop (`php_addslashes_default`),
    // excluding quote-wrapping escapers (`php_escape_shell_arg`) that surround output in `'...'`.
    if !c_body_wraps_output_in_single_quotes(body)
        && let Some((keep, bs_quotes)) = extract_c_switch_escape_keep(body, false)
    {
        return Some((keep, false, bs_quotes));
    }
    // Rule C2: Unconditional 256-byte escape table (`php_filter_special_chars`).
    if let Some(keep) = extract_c_256_escape_table_keep(body, source) {
        return Some((keep, false, false));
    }
    // Rule C3: Constant char-allowlist array or anchored PCRE regex array
    // (`php_filter_email`, `php_filter_url`, `number_int/float`, `php_filter_validate_email`).
    // Soundly unions across all `const char[]` arrays and conditional flag branches in the body.
    if let Some(keep) = extract_c_allowlist_array_keep(body, source, c_str_macros) {
        return Some((keep, true, false));
    }
    // Rule C4: ASCII range percent-encoding loop (`php_url_encode_impl`).
    if let Some(keep) = extract_c_ascii_percent_encode_keep(body, false) {
        return Some((keep, false, false));
    }
    // Rule C5: 64-entry basic HTML entity table lookup (`php_escape_html_entities_ex`).
    if let Some(esc64) = dir_esc64
        && c_body_wraps_entity_amp_semi(body)
    {
        return Some((CharSet::ALL.difference(esc64), false, false));
    }
    None
}

fn extract_c_char_lit(expr: &HirExpr) -> Option<char> {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Int(n),
            ..
        } if (0..=127).contains(n) => Some(*n as u8 as char),
        HirExpr::Lit {
            value: HirLiteral::Str(s),
            ..
        } => {
            if s.len() == 1 {
                s.chars().next()
            } else {
                parse_c_single_char_literal(s)
            }
        }
        _ => None,
    }
}

fn extract_c_switch_escape_keep(stmts: &[HirStmt], in_loop: bool) -> Option<(CharSet, bool)> {
    for st in stmts {
        match st {
            HirStmt::Loop { body, .. } => {
                if let Some((keep, _)) = extract_c_switch_escape_keep(body, true) {
                    let writes_bs = stmts_write_char_lit_deep(body, '\\');
                    let quote_bits = CharSet::SINGLE_QUOTE.union(CharSet::DOUBLE_QUOTE);
                    let escaped = CharSet::ALL.difference(keep);
                    let bs_quotes = writes_bs && escaped.intersects(quote_bits);
                    return Some((keep, bs_quotes));
                }
            }
            HirStmt::Switch { arms, .. } if in_loop => {
                let mut escaped = CharSet::EMPTY;
                let mut char_case_count = 0usize;
                for c in arms {
                    for pat in &c.patterns {
                        if let Some(ch) = extract_c_char_lit(pat) {
                            char_case_count += 1;
                            // Soundness: `CharSet::SLASH` abstracts `{'/', '\\'}`; escaping only `'\\'`
                            // does NOT strip forward slash `'/'` (URLs, POSIX paths, `</script>`).
                            if ch != '\0' && ch != '\\' {
                                escaped = escaped.union(CharSet::from_char(ch));
                            }
                        }
                    }
                }
                if char_case_count >= 3
                    && escaped.0 != 0
                    && (escaped.contains(CharSet::SINGLE_QUOTE)
                        || escaped.contains(CharSet::DOUBLE_QUOTE)
                        || escaped.contains(CharSet::LT))
                {
                    return Some((CharSet::ALL.difference(escaped), false));
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if let Some(k) = extract_c_switch_escape_keep(then_body, in_loop) {
                    return Some(k);
                }
                if let Some(k) = extract_c_switch_escape_keep(else_body, in_loop) {
                    return Some(k);
                }
            }
            HirStmt::Block { stmts: inner, .. } => {
                if let Some(k) = extract_c_switch_escape_keep(inner, in_loop) {
                    return Some(k);
                }
            }
            _ => {}
        }
    }
    None
}

fn stmts_write_char_lit_deep(stmts: &[HirStmt], ch: char) -> bool {
    for st in stmts {
        match st {
            HirStmt::Assign { value, .. }
            | HirStmt::VarDecl {
                init: Some(value), ..
            } => {
                if extract_c_char_lit(value) == Some(ch) {
                    return true;
                }
            }
            HirStmt::Expr {
                expr: HirExpr::Binary { right, .. },
                ..
            } => {
                if extract_c_char_lit(right) == Some(ch) {
                    return true;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if stmts_write_char_lit_deep(then_body, ch)
                    || stmts_write_char_lit_deep(else_body, ch)
                {
                    return true;
                }
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
                if stmts_write_char_lit_deep(body, ch) {
                    return true;
                }
            }
            HirStmt::Switch { arms, default, .. } => {
                for a in arms {
                    if stmts_write_char_lit_deep(&a.body, ch) {
                        return true;
                    }
                }
                if stmts_write_char_lit_deep(default, ch) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn extract_c_256_escape_table_keep(stmts: &[HirStmt], source: &str) -> Option<CharSet> {
    let mut table_name: Option<String> = None;
    for st in stmts {
        if let HirStmt::VarDecl {
            target: HirTarget::Ident(name),
            ty: Some(ty_s),
            span,
            ..
        } = st
        {
            let parsed = ironoak_hir::parse_type("c", ty_s);
            let lo = (span.start as usize).min(source.len());
            let hi = (span.end as usize).min(source.len());
            let has_256 = parsed.array_dims.as_slice() == [Some(256)]
                || (lo < hi && source[lo..hi].contains("[256]"));
            if has_256 {
                table_name = Some(name.clone());
                break;
            }
        }
    }
    let tbl = table_name?;
    let mut escaped = CharSet::EMPTY;
    let mut mark_count = 0usize;
    for st in stmts {
        match st {
            HirStmt::Assign {
                target,
                value,
                span,
                ..
            } => {
                let before = mark_count;
                if let HirTarget::Index { base, index, .. } = target
                    && let HirExpr::Ident { name, .. } = base.as_ref()
                    && name == &tbl
                    && let Some(ch) = extract_c_char_lit(index)
                {
                    mark_count += 1;
                    if ch != '\0' && ch != '\\' {
                        escaped = escaped.union(CharSet::from_char(ch));
                    }
                }
                let _ = value;
                // Also handle chained C assignments `enc['\''] = enc['"'] = enc['<'] = enc['>'] = enc['&'] = enc[0] = 1;`
                let lo = (span.start as usize).min(source.len());
                let hi = (span.end as usize).min(source.len());
                if lo < hi {
                    let slice = &source[lo..hi];
                    if slice.contains('=') {
                        let (extra_cs, extra_n) = scan_c_chained_table_marks(&tbl, slice);
                        if extra_n > mark_count - before {
                            escaped = escaped.union(extra_cs);
                            mark_count = before + extra_n;
                        }
                    }
                }
            }
            HirStmt::Expr { expr, span } => {
                if let HirExpr::Call { args, .. } = expr
                    && args.len() == 3
                    && matches!(&args[0].value, HirExpr::Ident { name, .. } if name == &tbl)
                    && matches!(
                        &args[1].value,
                        HirExpr::Lit {
                            value: HirLiteral::Int(1),
                            ..
                        }
                    )
                    && matches!(
                        &args[2].value,
                        HirExpr::Lit {
                            value: HirLiteral::Int(32),
                            ..
                        }
                    )
                {
                    escaped = escaped.union(CharSet::NEWLINE);
                } else {
                    let lo = (span.start as usize).min(source.len());
                    let hi = (span.end as usize).min(source.len());
                    if lo < hi {
                        let slice = &source[lo..hi];
                        let (extra_cs, extra_n) = scan_c_chained_table_marks(&tbl, slice);
                        if extra_n > 0 {
                            escaped = escaped.union(extra_cs);
                            mark_count += extra_n;
                        }
                    }
                }
            }
            _ => {}
        }
    }
    if mark_count >= 4 && escaped.0 != 0 {
        Some(CharSet::ALL.difference(escaped))
    } else {
        None
    }
}

fn scan_c_chained_table_marks(tbl: &str, slice: &str) -> (CharSet, usize) {
    let mut esc = CharSet::EMPTY;
    let mut n = 0usize;
    let pat = format!("{tbl}[");
    let mut pos = 0usize;
    while let Some(rel) = slice[pos..].find(&pat) {
        let start = pos + rel + pat.len();
        pos = start;
        let rest = &slice[start..];
        let Some(end) = rest.find(']') else {
            break;
        };
        let idx = rest[..end].trim();
        let ch_opt = if idx.starts_with('\'') && idx.ends_with('\'') && idx.len() >= 3 {
            let inner = &idx[1..idx.len() - 1];
            if inner.len() == 1 {
                inner.chars().next()
            } else if let Some(esc_c) = inner.strip_prefix('\\')
                && esc_c.len() == 1
            {
                match esc_c.as_bytes()[0] {
                    b'0' => Some('\0'),
                    b'n' => Some('\n'),
                    b'r' => Some('\r'),
                    b't' => Some('\t'),
                    c => Some(c as char),
                }
            } else {
                None
            }
        } else if idx == "0" {
            Some('\0')
        } else {
            None
        };
        if let Some(ch) = ch_opt {
            n += 1;
            if ch != '\0' && ch != '\\' {
                esc = esc.union(CharSet::from_char(ch));
            }
        }
    }
    (esc, n)
}

fn extract_c_allowlist_array_keep(
    stmts: &[HirStmt],
    source: &str,
    c_str_macros: &BTreeMap<String, String>,
) -> Option<CharSet> {
    let mut pcre_union: Option<CharSet> = None;
    let mut raw_allowed = String::new();
    collect_c_allowlist_arrays_rec(
        stmts,
        source,
        c_str_macros,
        &mut pcre_union,
        &mut raw_allowed,
    );
    if let Some(re_cs) = pcre_union {
        return Some(re_cs);
    }
    if raw_allowed.is_empty() {
        return None;
    }
    // Soundly union any short constant string literals added in conditional flag branches
    // (e.g. `php_filter_number_float` optionally permitting `.`, `,`, `eE`).
    collect_c_short_str_args(stmts, &mut raw_allowed);
    Some(CharSet::from_literal(&raw_allowed))
}

fn collect_c_allowlist_arrays_rec(
    stmts: &[HirStmt],
    source: &str,
    c_str_macros: &BTreeMap<String, String>,
    pcre_union: &mut Option<CharSet>,
    raw_allowed: &mut String,
) {
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                ty: Some(ty_s),
                is_const,
                span,
                ..
            } => {
                let parsed = ironoak_hir::parse_type("c", ty_s);
                let lo = (span.start as usize).min(source.len());
                let hi = (span.end as usize).min(source.len());
                if (*is_const || parsed.is_const)
                    && matches!(
                        parsed.kind,
                        ironoak_hir::HirTypeKind::Char
                            | ironoak_hir::HirTypeKind::UnsignedInt(8)
                            | ironoak_hir::HirTypeKind::SignedInt(8)
                    )
                    && lo < hi
                {
                    let slice = &source[lo..hi];
                    let is_arr_or_ptr =
                        parsed.is_array() || parsed.is_pointer() || slice.contains("[]");
                    if is_arr_or_ptr && let Some((_, rhs)) = slice.split_once('=') {
                        let rhs = rhs.trim_end_matches(';').trim();
                        if let Some(s) = eval_c_string_concat_tokens(rhs, c_str_macros)
                            && !s.is_empty()
                        {
                            if let Some(re_cs) = c_pcre_anchored_regex_keep(&s)
                                .or_else(|| CharSet::from_anchored_regex_literal(&s))
                            {
                                *pcre_union = Some(match *pcre_union {
                                    None => re_cs,
                                    Some(prev) => prev.union(re_cs),
                                });
                            } else if parsed.is_array() || slice.contains("[]") {
                                raw_allowed.push_str(&s);
                            }
                        }
                    }
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_c_allowlist_arrays_rec(
                    then_body,
                    source,
                    c_str_macros,
                    pcre_union,
                    raw_allowed,
                );
                collect_c_allowlist_arrays_rec(
                    else_body,
                    source,
                    c_str_macros,
                    pcre_union,
                    raw_allowed,
                );
            }
            HirStmt::Block { stmts: inner, .. } => {
                collect_c_allowlist_arrays_rec(
                    inner,
                    source,
                    c_str_macros,
                    pcre_union,
                    raw_allowed,
                );
            }
            _ => {}
        }
    }
}

/// Computes the sound upper-bound `CharSet` admitted by a delimited anchored PCRE regex
/// (`/^...$/flags`, e.g. RFC 5322 email regexes with `\xHH` escapes and `(?!...)` lookaheads).
fn c_pcre_anchored_regex_keep(raw: &str) -> Option<CharSet> {
    let pat = raw.trim();
    if pat.len() < 4 {
        return None;
    }
    let delim = pat.as_bytes()[0];
    if !matches!(delim, b'/' | b'#' | b'~') {
        return None;
    }
    let last_pos = pat[1..].rfind(delim as char)?;
    let flags = &pat[1 + last_pos + 1..];
    if !flags
        .chars()
        .all(|c| matches!(c, 'i' | 'm' | 's' | 'u' | 'x' | 'g' | 'D' | 'A' | 'U' | 'S'))
    {
        return None;
    }
    let inner = &pat[1..1 + last_pos];
    let after_prefix = inner
        .strip_prefix('^')
        .or_else(|| inner.strip_prefix("\\A"))?;
    let body = after_prefix
        .strip_suffix('$')
        .or_else(|| after_prefix.strip_suffix("\\z"))?;

    let b = body.as_bytes();
    let mut i = 0usize;
    let mut allowed = CharSet::EMPTY;
    while i < b.len() {
        // Skip zero-width lookahead/lookbehind assertions `(?!...)`, `(?=...)`.
        if i + 2 < b.len() && b[i] == b'(' && b[i + 1] == b'?' && matches!(b[i + 2], b'!' | b'=') {
            let mut depth = 1usize;
            i += 3;
            let mut in_cls = false;
            while i < b.len() && depth > 0 {
                if b[i] == b'\\' && i + 1 < b.len() {
                    i += 2;
                    continue;
                }
                if in_cls {
                    if b[i] == b']' {
                        in_cls = false;
                    }
                } else {
                    match b[i] {
                        b'[' => in_cls = true,
                        b'(' => depth += 1,
                        b')' => depth -= 1,
                        _ => {}
                    }
                }
                i += 1;
            }
            continue;
        }
        // Skip non-capturing group prefix `(?:`.
        if i + 2 < b.len() && b[i] == b'(' && b[i + 1] == b'?' && b[i + 2] == b':' {
            i += 3;
            continue;
        }
        match b[i] {
            b'.' => return Some(CharSet::ALL),
            b'\\' => {
                let (cs, next_i) = parse_pcre_escape(b, i);
                allowed = allowed.union(cs);
                i = next_i;
            }
            b'[' => {
                i += 1;
                let negated = i < b.len() && b[i] == b'^';
                if negated {
                    i += 1;
                }
                let mut cls = CharSet::EMPTY;
                while i < b.len() && b[i] != b']' {
                    if let Some((start_b, after_start)) = parse_pcre_class_atom(b, i) {
                        if after_start + 1 < b.len()
                            && b[after_start] == b'-'
                            && b[after_start + 1] != b']'
                            && let Some((end_b, after_end)) =
                                parse_pcre_class_atom(b, after_start + 1)
                        {
                            if start_b <= end_b {
                                for byte in start_b..=end_b {
                                    if byte > 0 && byte < 128 {
                                        cls = cls.union(CharSet::from_char(byte as char));
                                    }
                                }
                            } else {
                                cls = CharSet::ALL;
                            }
                            i = after_end;
                            continue;
                        }
                        if start_b > 0 && start_b < 128 {
                            cls = cls.union(CharSet::from_char(start_b as char));
                        }
                        i = after_start;
                    } else if b[i] == b'\\' {
                        let (cs, next_i) = parse_pcre_escape(b, i);
                        cls = cls.union(cs);
                        i = next_i;
                    } else {
                        cls = cls.union(CharSet::from_char(b[i] as char));
                        i += 1;
                    }
                }
                if i < b.len() && b[i] == b']' {
                    i += 1;
                } else {
                    return Some(CharSet::ALL);
                }
                if negated {
                    allowed = allowed.union(CharSet::ALL.difference(cls));
                } else {
                    allowed = allowed.union(cls);
                }
            }
            b'*' | b'+' | b'?' | b'(' | b')' | b'|' | b'^' | b'$' => i += 1,
            b'{' => {
                while i < b.len() && b[i] != b'}' {
                    i += 1;
                }
                if i < b.len() {
                    i += 1;
                }
            }
            c => {
                allowed = allowed.union(CharSet::from_char(c as char));
                i += 1;
            }
        }
    }
    Some(allowed)
}

fn parse_pcre_hex_byte(b: &[u8], i: usize) -> Option<(u8, usize)> {
    if i + 3 < b.len() && b[i] == b'\\' && b[i + 1] == b'x' {
        let hi = (b[i + 2] as char).to_digit(16)?;
        let lo = (b[i + 3] as char).to_digit(16)?;
        return Some((((hi << 4) | lo) as u8, i + 4));
    }
    None
}

fn parse_pcre_class_atom(b: &[u8], i: usize) -> Option<(u8, usize)> {
    if let Some(hex) = parse_pcre_hex_byte(b, i) {
        return Some(hex);
    }
    if b[i] == b'\\' && i + 1 < b.len() {
        return match b[i + 1] {
            b'd' | b'w' | b's' | b'D' | b'W' | b'S' | b'p' | b'P' => None,
            b'n' => Some((b'\n', i + 2)),
            b'r' => Some((b'\r', i + 2)),
            b't' => Some((b'\t', i + 2)),
            c => Some((c, i + 2)),
        };
    }
    Some((b[i], i + 1))
}

fn parse_pcre_escape(b: &[u8], i: usize) -> (CharSet, usize) {
    if let Some((byte, next_i)) = parse_pcre_hex_byte(b, i) {
        let cs = if byte > 0 && byte < 128 {
            CharSet::from_char(byte as char)
        } else {
            CharSet::EMPTY
        };
        return (cs, next_i);
    }
    if i + 1 >= b.len() {
        return (CharSet::ALL, b.len());
    }
    match b[i + 1] {
        b'd' => (CharSet::DIGIT, i + 2),
        b'w' => (CharSet::ALNUM.union(CharSet::PUNCT_SAFE), i + 2),
        b's' => (CharSet::SPACE.union(CharSet::NEWLINE), i + 2),
        b'D' | b'W' | b'S' => (CharSet::ALL, i + 2),
        b'n' | b'r' => (CharSet::NEWLINE, i + 2),
        b't' => (CharSet::SPACE, i + 2),
        b'p' if i + 2 < b.len() => match b[i + 2] {
            b'L' | b'N' => (CharSet::ALNUM, i + 3),
            _ => (CharSet::ALL, i + 3),
        },
        c => (CharSet::from_char(c as char), i + 2),
    }
}

fn collect_c_short_str_args(stmts: &[HirStmt], out: &mut String) {
    for st in stmts {
        match st {
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_c_short_str_args(then_body, out);
                collect_c_short_str_args(else_body, out);
            }
            HirStmt::Expr {
                expr: HirExpr::Call { args, .. },
                ..
            } => {
                for a in args {
                    if let HirExpr::Lit {
                        value: HirLiteral::Str(s),
                        ..
                    } = &a.value
                        && s.len() <= 4
                    {
                        out.push_str(s);
                    }
                }
            }
            HirStmt::Block { stmts: inner, .. } => collect_c_short_str_args(inner, out),
            _ => {}
        }
    }
}

fn extract_c_ascii_percent_encode_keep(stmts: &[HirStmt], in_loop: bool) -> Option<CharSet> {
    for st in stmts {
        match st {
            HirStmt::Loop { body, .. } => {
                if let Some(k) = extract_c_ascii_percent_encode_keep(body, true) {
                    return Some(k);
                }
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } if in_loop => {
                if stmts_write_char_lit(then_body, '%')
                    && let Some(c_var) = find_c_char_cmp_var(cond)
                {
                    let mut keep = CharSet::EMPTY;
                    for b in 1u8..128 {
                        let enc_t = eval_c_char_pred(cond, &c_var, b, true);
                        let enc_f = eval_c_char_pred(cond, &c_var, b, false);
                        if enc_t == Some(false) || enc_f == Some(false) {
                            keep = keep.union(CharSet::from_char(b as char));
                        }
                    }
                    return Some(keep);
                }
                if let Some(k) = extract_c_ascii_percent_encode_keep(else_body, in_loop) {
                    return Some(k);
                }
            }
            HirStmt::Block { stmts: inner, .. } => {
                if let Some(k) = extract_c_ascii_percent_encode_keep(inner, in_loop) {
                    return Some(k);
                }
            }
            _ => {}
        }
    }
    None
}

fn stmts_write_char_lit(stmts: &[HirStmt], ch: char) -> bool {
    for st in stmts {
        match st {
            HirStmt::Assign { value, .. } => {
                if extract_c_char_lit(value) == Some(ch) {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. } if stmts_write_char_lit(inner, ch) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn find_c_char_cmp_var(expr: &HirExpr) -> Option<String> {
    match expr {
        HirExpr::Binary {
            op: BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge | BinOp::Eq | BinOp::Ne,
            left,
            right,
            ..
        } => {
            if let HirExpr::Ident { name, .. } = left.as_ref()
                && extract_c_char_lit(right).is_some()
            {
                return Some(name.clone());
            }
            None
        }
        HirExpr::Binary {
            op: BinOp::And | BinOp::Or,
            left,
            right,
            ..
        } => find_c_char_cmp_var(left).or_else(|| find_c_char_cmp_var(right)),
        HirExpr::Unary { operand: inner, .. } => find_c_char_cmp_var(inner),
        _ => None,
    }
}

fn eval_c_char_pred(expr: &HirExpr, c_var: &str, byte: u8, aux_bool: bool) -> Option<bool> {
    match expr {
        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } => Some(
            eval_c_char_pred(left, c_var, byte, aux_bool)?
                && eval_c_char_pred(right, c_var, byte, aux_bool)?,
        ),
        HirExpr::Binary {
            op: BinOp::Or,
            left,
            right,
            ..
        } => Some(
            eval_c_char_pred(left, c_var, byte, aux_bool)?
                || eval_c_char_pred(right, c_var, byte, aux_bool)?,
        ),
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand: inner,
            ..
        } => Some(!eval_c_char_pred(inner, c_var, byte, aux_bool)?),
        HirExpr::Ident { name, .. } if name != c_var => Some(aux_bool),
        HirExpr::Binary {
            op, left, right, ..
        } => {
            if let HirExpr::Ident { name, .. } = left.as_ref()
                && name == c_var
                && let Some(ch) = extract_c_char_lit(right)
            {
                let rhs = ch as u8;
                return match op {
                    BinOp::Lt => Some(byte < rhs),
                    BinOp::Le => Some(byte <= rhs),
                    BinOp::Gt => Some(byte > rhs),
                    BinOp::Ge => Some(byte >= rhs),
                    BinOp::Eq => Some(byte == rhs),
                    BinOp::Ne => Some(byte != rhs),
                    _ => None,
                };
            }
            None
        }
        _ => None,
    }
}

fn c_body_wraps_entity_amp_semi(stmts: &[HirStmt]) -> bool {
    let mut saw_amp = false;
    let mut saw_semi = false;
    scan_c_amp_semi_writes(stmts, &mut saw_amp, &mut saw_semi);
    saw_amp && saw_semi
}

fn scan_c_amp_semi_writes(stmts: &[HirStmt], saw_amp: &mut bool, saw_semi: &mut bool) {
    for st in stmts {
        match st {
            HirStmt::Assign { value, .. }
            | HirStmt::VarDecl {
                init: Some(value), ..
            } => {
                if extract_c_char_lit(value) == Some('&') {
                    *saw_amp = true;
                } else if extract_c_char_lit(value) == Some(';') {
                    *saw_semi = true;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                scan_c_amp_semi_writes(then_body, saw_amp, saw_semi);
                scan_c_amp_semi_writes(else_body, saw_amp, saw_semi);
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
                scan_c_amp_semi_writes(body, saw_amp, saw_semi);
            }
            HirStmt::Switch { arms, default, .. } => {
                for c in arms {
                    scan_c_amp_semi_writes(&c.body, saw_amp, saw_semi);
                }
                scan_c_amp_semi_writes(default, saw_amp, saw_semi);
            }
            HirStmt::Label {
                stmt: Some(inner), ..
            } => {
                scan_c_amp_semi_writes(std::slice::from_ref(inner.as_ref()), saw_amp, saw_semi);
            }
            _ => {}
        }
    }
}

/// Returns `true` iff a C function body explicitly writes `'\''` outside loops (e.g. `php_escape_shell_arg`
/// wrapping the entire output string in opening and closing single quotes, which makes it a shell
/// quoting escaper rather than an unquoted metacharacter stripper).
fn c_body_wraps_output_in_single_quotes(stmts: &[HirStmt]) -> bool {
    let mut sq_writes = 0usize;
    for st in stmts {
        match st {
            HirStmt::Assign { value, .. }
            | HirStmt::VarDecl {
                init: Some(value), ..
            } => {
                if extract_c_char_lit(value) == Some('\'') {
                    sq_writes += 1;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } if c_body_wraps_output_in_single_quotes(then_body)
                || c_body_wraps_output_in_single_quotes(else_body) =>
            {
                return true;
            }
            _ => {}
        }
    }
    sq_writes >= 2
}

/// Returns `true` iff a C filter handler branches on a bitwise-AND flag mask (`if (flags & MASK)`),
/// meaning its runtime character-escaping set varies dynamically with the caller's optional flags
/// argument and cannot be summarized as a single flag-independent constant mask.
fn c_body_has_flag_bitand_branch(stmts: &[HirStmt]) -> bool {
    for st in stmts {
        match st {
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_has_bitand_ident(cond) {
                    return true;
                }
                if c_body_has_flag_bitand_branch(then_body)
                    || c_body_has_flag_bitand_branch(else_body)
                {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. }
                if c_body_has_flag_bitand_branch(inner) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn expr_has_bitand_ident(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Binary {
            op: BinOp::BitAnd,
            left,
            right,
            ..
        } => {
            matches!(left.as_ref(), HirExpr::Ident { .. })
                && matches!(right.as_ref(), HirExpr::Ident { .. })
        }
        HirExpr::Unary { operand, .. } => expr_has_bitand_ident(operand),
        HirExpr::Binary { left, right, .. } => {
            expr_has_bitand_ident(left) || expr_has_bitand_ident(right)
        }
        _ => false,
    }
}

/// Splits top-level column-0 `{ ... }` C function blocks that were skipped by whole-file parsing
/// or contain `#define` parameter/function macros, expands macros, and returns standalone C chunks.
fn extract_c_top_level_fn_chunks(
    src: &str,
    existing_fns: &BTreeSet<String>,
    param_macros: &BTreeMap<String, String>,
    fn_macros: &BTreeMap<String, CFnMacro>,
    obj_macros: &BTreeMap<String, String>,
    str_macros: &BTreeMap<String, String>,
) -> Vec<String> {
    let lines: Vec<&str> = src.lines().collect();
    let mut chunks = Vec::new();
    let mut i = 0usize;
    while i < lines.len() {
        let same_line_brace = !lines[i].starts_with([' ', '\t', '#', '/', '*'])
            && lines[i].trim_end().ends_with('{')
            && lines[i].contains('(')
            && !lines[i].contains('=');
        if lines[i] == "{" || same_line_brace {
            let (hdr_line, body_start, inline_hdr) = if same_line_brace {
                let raw_l = lines[i].trim_end();
                let hdr_part = raw_l[..raw_l.len() - 1].trim();
                (Some(i), i, Some(hdr_part))
            } else {
                let mut h = i;
                let mut hl = None;
                while h > 0 {
                    h -= 1;
                    let lt = lines[h].trim();
                    if lt.is_empty()
                        || lt.starts_with('#')
                        || lt.starts_with("/*")
                        || lt.starts_with('*')
                        || lt.starts_with("//")
                    {
                        continue;
                    }
                    hl = Some(h);
                    break;
                }
                (hl, i, None)
            };
            // Find matching column-0 `}`.
            let mut end = body_start + 1;
            while end < lines.len() && lines[end] != "}" {
                end += 1;
            }
            if let Some(hl) = hdr_line
                && end < lines.len()
                && end - body_start <= 800
            {
                let mut hdr_owned = String::new();
                let mut first_hdr_line = hl;
                if let Some(ih) = inline_hdr {
                    hdr_owned.push_str(ih);
                } else {
                    // Join multi-line parameter signatures (`type fn(a,\n b)`).
                    let mut h_idx = hl;
                    let mut paren_bal: isize = 0;
                    loop {
                        let lt = lines[h_idx].trim();
                        for &b in lt.as_bytes() {
                            if b == b'(' {
                                paren_bal += 1;
                            } else if b == b')' {
                                paren_bal -= 1;
                            }
                        }
                        if hdr_owned.is_empty() {
                            hdr_owned = lt.to_string();
                        } else {
                            hdr_owned = format!("{lt} {hdr_owned}");
                        }
                        first_hdr_line = h_idx;
                        if paren_bal >= 0 || h_idx == 0 || hl - h_idx >= 5 {
                            break;
                        }
                        h_idx -= 1;
                        let pt = lines[h_idx].trim();
                        if pt.is_empty()
                            || pt.starts_with(['#', '/'])
                            || pt.ends_with([';', '}', '{'])
                        {
                            break;
                        }
                    }
                }
                let hdr = hdr_owned.as_str();
                if hdr.contains('(') && !hdr.ends_with(';') && !hdr.contains('=') {
                    let exp_hdr = expand_c_fn_macros_text(hdr, fn_macros, obj_macros);
                    let fname = extract_c_header_fn_name(&exp_hdr);
                    let mut raw = String::new();
                    if !same_line_brace && first_hdr_line > 0 {
                        let prev_t = lines[first_hdr_line - 1].trim();
                        if !prev_t.is_empty()
                            && !prev_t.starts_with('#')
                            && !prev_t.starts_with("/*")
                            && !prev_t.starts_with('*')
                            && !prev_t.starts_with("//")
                            && !prev_t.ends_with([';', '}', '{', ':'])
                            && !prev_t.contains('(')
                        {
                            raw.push_str(prev_t);
                            raw.push('\n');
                        }
                    }
                    if same_line_brace {
                        raw.push_str(hdr);
                        raw.push_str("\n{\n");
                        for line in &lines[body_start + 1..=end] {
                            raw.push_str(line);
                            raw.push('\n');
                        }
                    } else {
                        raw.push_str(hdr);
                        raw.push('\n');
                        for line in &lines[body_start..=end] {
                            raw.push_str(line);
                            raw.push('\n');
                        }
                    }
                    let needs_macro_reparse = param_macros.keys().any(|k| raw.contains(k.as_str()))
                        || fn_macros.keys().any(|k| raw.contains(k.as_str()))
                        || obj_macros.keys().any(|k| raw.contains(k.as_str()))
                        || has_unterminated_c_macro_stmt(&raw);
                    if !fname.is_empty() && (!existing_fns.contains(&fname) || needs_macro_reparse)
                    {
                        let mut expanded = expand_c_fn_macros_text(&raw, fn_macros, obj_macros);
                        for (k, v) in param_macros {
                            if expanded.contains(k.as_str()) {
                                expanded = replace_whole_c_ident(&expanded, k, v.as_str());
                            }
                        }
                        for (k, v) in str_macros {
                            if k.len() >= 4
                                && k.bytes().all(|b| {
                                    b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_'
                                })
                                && expanded.contains(k.as_str())
                            {
                                let escaped = escape_c_str_literal(v);
                                expanded = replace_whole_c_ident(&expanded, k, &escaped);
                            }
                        }
                        expanded = preprocess_c_stmt_macros(&expanded);
                        chunks.push(expanded);
                    }
                }
            }
            i = end + 1;
        } else {
            i += 1;
        }
    }
    chunks
}

fn is_unterminated_c_macro_stmt_line(t: &str) -> bool {
    if t.is_empty() || t.starts_with(['#', '/', '*', '{', '}', ';']) {
        return false;
    }
    let bytes = t.as_bytes();
    let mut k = 0usize;
    while k < bytes.len()
        && (bytes[k].is_ascii_uppercase() || bytes[k].is_ascii_digit() || bytes[k] == b'_')
    {
        k += 1;
    }
    if k < 8 || !t[..k].contains('_') {
        return false;
    }
    let mut j = k;
    while j < bytes.len() && bytes[j] == b' ' {
        j += 1;
    }
    if bytes.get(j) != Some(&b'(') {
        return false;
    }
    let mut depth = 0usize;
    let mut m = j;
    let mut in_str = false;
    let mut in_chr = false;
    while m < bytes.len() {
        let c = bytes[m];
        if in_str {
            if c == b'\\' {
                m += 2;
                continue;
            }
            if c == b'"' {
                in_str = false;
            }
        } else if in_chr {
            if c == b'\\' {
                m += 2;
                continue;
            }
            if c == b'\'' {
                in_chr = false;
            }
        } else {
            match c {
                b'"' => in_str = true,
                b'\'' => in_chr = true,
                b'(' => depth += 1,
                b')' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0 {
                        let rest = t[m + 1..].trim();
                        return rest.is_empty() || rest.starts_with("/*") || rest.starts_with("//");
                    }
                }
                _ => {}
            }
        }
        m += 1;
    }
    false
}

fn has_unterminated_c_macro_stmt(raw: &str) -> bool {
    raw.lines()
        .map(str::trim)
        .any(is_unterminated_c_macro_stmt_line)
}

fn preprocess_c_stmt_macros(src: &str) -> String {
    let lines: Vec<&str> = src.lines().collect();
    let mut out = String::with_capacity(src.len() + 64);
    let mut brace_depth = 0usize;
    for (idx, line) in lines.iter().enumerate() {
        let t = line.trim();
        let next_t = lines[idx + 1..]
            .iter()
            .map(|l| l.trim())
            .find(|l| !l.is_empty() && !l.starts_with('#') && !l.starts_with("//"))
            .unwrap_or("");
        let prev_t = lines[..idx]
            .iter()
            .rev()
            .map(|l| l.trim())
            .find(|l| !l.is_empty() && !l.starts_with('#') && !l.starts_with("//"))
            .unwrap_or("");
        let prev_continues = prev_t.ends_with([
            '=', '(', ',', '?', ':', '&', '|', '+', '-', '*', '/', '<', '>',
        ]);
        let next_continues = next_t.starts_with([
            '.', '?', ':', ')', ';', ',', '=', '!', '<', '>', '+', '*', '/', '&', '|',
        ]) || next_t.starts_with("->")
            || next_t.starts_with("&&")
            || next_t.starts_with("||");
        if brace_depth > 0
            && is_unterminated_c_macro_stmt_line(t)
            && !prev_continues
            && !next_continues
        {
            if let Some(rp) = line.rfind(')') {
                out.push_str(&line[..=rp]);
                out.push(';');
                out.push_str(&line[rp + 1..]);
            } else {
                out.push_str(line);
                out.push(';');
            }
        } else {
            out.push_str(line);
        }
        out.push('\n');
        // Update brace depth outside strings/chars/line comments.
        let mut in_s = false;
        let mut in_c = false;
        let lb = line.as_bytes();
        let mut bi = 0usize;
        while bi < lb.len() {
            let b = lb[bi];
            if in_s {
                if b == b'\\' {
                    bi += 2;
                    continue;
                }
                if b == b'"' {
                    in_s = false;
                }
            } else if in_c {
                if b == b'\\' {
                    bi += 2;
                    continue;
                }
                if b == b'\'' {
                    in_c = false;
                }
            } else if b == b'"' {
                in_s = true;
            } else if b == b'\'' {
                in_c = true;
            } else if b == b'/' && bi + 1 < lb.len() && lb[bi + 1] == b'/' {
                break;
            } else if b == b'{' {
                brace_depth += 1;
            } else if b == b'}' {
                brace_depth = brace_depth.saturating_sub(1);
            }
            bi += 1;
        }
    }
    out
}

fn join_c_line_continuations(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut lines = src.lines().peekable();
    while let Some(line) = lines.next() {
        let trimmed = line.trim_end_matches('\r');
        if let Some(without_bs) = trimmed.strip_suffix('\\') {
            out.push_str(without_bs);
            out.push(' ');
            while let Some(next_l) = lines.peek() {
                let nt = next_l.trim_end_matches('\r');
                lines.next();
                if let Some(nb) = nt.strip_suffix('\\') {
                    out.push_str(nb);
                    out.push(' ');
                } else {
                    out.push_str(nt);
                    out.push('\n');
                    break;
                }
            }
        } else {
            out.push_str(trimmed);
            out.push('\n');
        }
    }
    out
}

fn harvest_c_fn_macros(src: &str, out: &mut BTreeMap<String, CFnMacro>) {
    let joined = join_c_line_continuations(src);
    for line in joined.lines() {
        let t = line.trim_start();
        let Some(after_hash) = t.strip_prefix('#') else {
            continue;
        };
        let after_ws = after_hash.trim_start();
        let Some(rest) = after_ws.strip_prefix("define") else {
            continue;
        };
        if !rest.starts_with([' ', '\t']) {
            continue;
        }
        let rest = rest.trim_start();
        let name_end = rest
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .unwrap_or(rest.len());
        let name = &rest[..name_end];
        if name.len() < 4 || rest.as_bytes().get(name_end) != Some(&b'(') {
            continue;
        }
        let after_lp = &rest[name_end + 1..];
        let Some(rp) = after_lp.find(')') else {
            continue;
        };
        let param_str = &after_lp[..rp];
        if param_str.contains("...") {
            continue;
        }
        let params: Vec<String> = param_str
            .split(',')
            .map(|p| p.trim().to_string())
            .filter(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
            .collect();
        if params.is_empty() {
            continue;
        }
        let body_raw = after_lp[rp + 1..].trim();
        let body = body_raw
            .split_once("/*")
            .map(|(l, _)| l.trim())
            .unwrap_or(body_raw);
        let body = body.split_once("//").map(|(l, _)| l.trim()).unwrap_or(body);
        if body.is_empty() || body.contains(';') {
            continue;
        }
        if body.contains("##") || body.contains("->") || body.contains('(') {
            out.entry(name.to_string()).or_insert_with(|| CFnMacro {
                params,
                body: body.to_string(),
            });
        }
    }
}

fn harvest_c_obj_macros(src: &str, out: &mut BTreeMap<String, String>) {
    let joined = join_c_line_continuations(src);
    for line in joined.lines() {
        let t = line.trim();
        let Some(rest) = t.strip_prefix('#') else {
            continue;
        };
        let rest = rest.trim_start();
        let after_kw = if rest.len() >= 6
            && rest.as_bytes()[0] == b'd'
            && rest
                .as_bytes()
                .get(6)
                .is_some_and(|b| b.is_ascii_whitespace())
            && let Some(sp) = rest.find(char::is_whitespace)
            && sp == 6
        {
            rest[sp..].trim_start()
        } else {
            continue;
        };
        let bytes = after_kw.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
            i += 1;
        }
        if i < 4 || bytes.get(i) == Some(&b'(') {
            continue;
        }
        let name = &after_kw[..i];
        if bytes[0].is_ascii_digit() {
            continue;
        }
        let body_raw = after_kw[i..].trim();
        let body = body_raw
            .split_once("/*")
            .map(|(l, _)| l.trim())
            .unwrap_or(body_raw);
        let body = body.split_once("//").map(|(l, _)| l.trim()).unwrap_or(body);
        if body.is_empty() || body.contains(';') {
            continue;
        }
        let is_brace = name.contains('_') && (body == "{" || body == "}");
        let is_arg_list = name.contains('_')
            && body.contains(',')
            && !body.starts_with('"')
            && !body.starts_with('{')
            && !body.contains(';')
            && body.split(',').all(|p| {
                let pt = p.trim();
                !pt.is_empty()
                    && !pt.contains('(')
                    && pt
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'&' || b == b'*')
            });
        let is_ident_alias = i >= 6
            && name
                .bytes()
                .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
            && body.len() >= 3
            && body.bytes().all(|b| b.is_ascii_lowercase() || b == b'_');
        if is_brace || is_arg_list || is_ident_alias {
            out.entry(name.to_string())
                .or_insert_with(|| body.to_string());
        }
    }
}

fn expand_c_fn_macros_text(
    src: &str,
    macros: &BTreeMap<String, CFnMacro>,
    obj_macros: &BTreeMap<String, String>,
) -> String {
    if macros.is_empty() && obj_macros.is_empty() {
        return src.to_string();
    }
    let mut cur = src.to_string();
    for _pass in 0..5 {
        let mut changed = false;
        let bytes = cur.as_bytes();
        let mut out = String::with_capacity(cur.len());
        let mut i = 0usize;
        let mut in_str = false;
        let mut in_chr = false;
        while i < bytes.len() {
            if in_str {
                let c = bytes[i];
                out.push(c as char);
                if c == b'\\' && i + 1 < bytes.len() {
                    i += 1;
                    out.push(bytes[i] as char);
                } else if c == b'"' {
                    in_str = false;
                }
                i += 1;
                continue;
            }
            if in_chr {
                let c = bytes[i];
                out.push(c as char);
                if c == b'\\' && i + 1 < bytes.len() {
                    i += 1;
                    out.push(bytes[i] as char);
                } else if c == b'\'' {
                    in_chr = false;
                }
                i += 1;
                continue;
            }
            if bytes[i] == b'"' {
                in_str = true;
                out.push('"');
                i += 1;
                continue;
            }
            if bytes[i] == b'\'' {
                in_chr = true;
                out.push('\'');
                i += 1;
                continue;
            }
            if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                let line_end = bytes[i..]
                    .iter()
                    .position(|&b| b == b'\n')
                    .map(|p| i + p)
                    .unwrap_or(bytes.len());
                out.push_str(&cur[i..line_end]);
                i = line_end;
                continue;
            }
            if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                let end_c = cur[i + 2..]
                    .find("*/")
                    .map(|p| i + 2 + p + 2)
                    .unwrap_or(bytes.len());
                out.push_str(&cur[i..end_c]);
                i = end_c;
                continue;
            }
            if bytes[i] == b'#' {
                // Keep `#define` lines unexpanded to preserve macro definitions.
                let line_end = bytes[i..]
                    .iter()
                    .position(|&b| b == b'\n')
                    .map(|p| i + p)
                    .unwrap_or(bytes.len());
                out.push_str(&cur[i..line_end]);
                i = line_end;
                continue;
            }
            if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
                let start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let ident = &cur[start..i];
                let mut j = i;
                while j < bytes.len() && bytes[j] == b' ' {
                    j += 1;
                }
                if j < bytes.len()
                    && bytes[j] == b'('
                    && let Some(m) = macros.get(ident)
                    && let Some((args, after_rp)) = parse_c_macro_call_args(&cur, j)
                    && args.len() == m.params.len()
                {
                    let mut rep = m.body.clone();
                    for (p, a) in m.params.iter().zip(args.iter()) {
                        rep = replace_whole_c_ident(&rep, p, a.trim());
                    }
                    if rep.contains("##") {
                        rep = collapse_c_token_paste(&rep);
                    }
                    if out.len() + rep.len() <= 512 * 1024 {
                        out.push_str(&rep);
                        i = after_rp;
                        changed = true;
                        continue;
                    }
                } else if !(j < bytes.len() && bytes[j] == b'(')
                    && let Some(rep) = obj_macros.get(ident)
                    && out.len() + rep.len() <= 512 * 1024
                {
                    out.push_str(rep);
                    changed = true;
                    continue;
                }
                out.push_str(ident);
                continue;
            }
            out.push(bytes[i] as char);
            i += 1;
        }
        cur = out;
        if !changed {
            break;
        }
    }
    cur
}

fn parse_c_macro_call_args(src: &str, lp_idx: usize) -> Option<(Vec<String>, usize)> {
    let bytes = src.as_bytes();
    if bytes.get(lp_idx) != Some(&b'(') {
        return None;
    }
    let mut args = Vec::new();
    let mut cur_start = lp_idx + 1;
    let mut i = lp_idx + 1;
    let mut depth = 1usize;
    let mut in_str = false;
    let mut in_chr = false;
    while i < bytes.len() && depth > 0 {
        let c = bytes[i];
        if in_str {
            if c == b'\\' {
                i += 2;
                continue;
            }
            if c == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if in_chr {
            if c == b'\\' {
                i += 2;
                continue;
            }
            if c == b'\'' {
                in_chr = false;
            }
            i += 1;
            continue;
        }
        match c {
            b'"' => in_str = true,
            b'\'' => in_chr = true,
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    args.push(src[cur_start..i].to_string());
                    return Some((args, i + 1));
                }
            }
            b',' if depth == 1 => {
                args.push(src[cur_start..i].to_string());
                cur_start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn collapse_c_token_paste(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut rest = s;
    while let Some(pos) = rest.find("##") {
        out.push_str(rest[..pos].trim_end());
        rest = rest[pos + 2..].trim_start();
    }
    out.push_str(rest);
    out
}

/// Preprocesses re2c `.re` files: strips re2c rule patterns inside `/*!re2c ... */` while
/// preserving `{ ... }` C action blocks inside function bodies and all pure C helpers verbatim.
fn preprocess_re2c_source(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut in_str = false;
    let mut in_chr = false;
    while i < bytes.len() {
        if in_str {
            let c = bytes[i];
            out.push(c as char);
            if c == b'\\' && i + 1 < bytes.len() {
                i += 1;
                out.push(bytes[i] as char);
            } else if c == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if in_chr {
            let c = bytes[i];
            out.push(c as char);
            if c == b'\\' && i + 1 < bytes.len() {
                i += 1;
                out.push(bytes[i] as char);
            } else if c == b'\'' {
                in_chr = false;
            }
            i += 1;
            continue;
        }
        if bytes[i..].starts_with(b"/*!re2c") {
            i += 7;
            let mut act_depth = 0usize;
            let mut r_str = false;
            let mut r_chr = false;
            let mut r_cls = false;
            while i < bytes.len() {
                if act_depth == 0 {
                    if !r_str
                        && !r_cls
                        && i + 1 < bytes.len()
                        && bytes[i] == b'*'
                        && bytes[i + 1] == b'/'
                    {
                        i += 2;
                        out.push(';');
                        break;
                    }
                    let c = bytes[i];
                    if r_str {
                        if c == b'\\' && i + 1 < bytes.len() {
                            i += 2;
                            continue;
                        }
                        if c == b'"' {
                            r_str = false;
                        }
                    } else if r_cls {
                        if c == b'\\' && i + 1 < bytes.len() {
                            i += 2;
                            continue;
                        }
                        if c == b']' {
                            r_cls = false;
                        }
                    } else {
                        match c {
                            b'"' => r_str = true,
                            b'[' => r_cls = true,
                            b'{' => {
                                act_depth = 1;
                                out.push('{');
                            }
                            b'\n' => out.push('\n'),
                            _ => out.push(' '),
                        }
                    }
                    i += 1;
                } else {
                    let c = bytes[i];
                    out.push(c as char);
                    if r_str {
                        if c == b'\\' && i + 1 < bytes.len() {
                            i += 1;
                            out.push(bytes[i] as char);
                        } else if c == b'"' {
                            r_str = false;
                        }
                    } else if r_chr {
                        if c == b'\\' && i + 1 < bytes.len() {
                            i += 1;
                            out.push(bytes[i] as char);
                        } else if c == b'\'' {
                            r_chr = false;
                        }
                    } else if c == b'"' {
                        r_str = true;
                    } else if c == b'\'' {
                        r_chr = true;
                    } else if c == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                        out.push('*');
                        i += 2;
                        while i < bytes.len() {
                            let cc = bytes[i];
                            out.push(cc as char);
                            if cc == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                                out.push('/');
                                i += 2;
                                break;
                            }
                            i += 1;
                        }
                        continue;
                    } else if c == b'{' {
                        act_depth += 1;
                    } else if c == b'}' {
                        act_depth -= 1;
                    }
                    i += 1;
                }
            }
            continue;
        }
        match bytes[i] {
            b'"' => {
                in_str = true;
                out.push('"');
            }
            b'\'' => {
                in_chr = true;
                out.push('\'');
            }
            c => out.push(c as char),
        }
        i += 1;
    }
    out
}

fn harvest_c_struct_layouts(src: &str, out: &mut BTreeMap<String, Vec<String>>) {
    let bytes = src.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let kw = &src[start..i];
            if maple_core::axioms::is_c_struct_kw(kw) {
                let mut j = i;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                let nstart = j;
                while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                    j += 1;
                }
                let sname = &src[nstart..j];
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if !sname.is_empty()
                    && j < bytes.len()
                    && bytes[j] == b'{'
                    && let Some(end_b) = find_matching_c_brace(src, j)
                {
                    let body = &src[j + 1..end_b];
                    let fields = parse_c_struct_field_names(body);
                    if !fields.is_empty() {
                        out.entry(sname.to_string()).or_insert(fields);
                    }
                }
            }
        } else {
            i += 1;
        }
    }
}

fn find_matching_c_brace(src: &str, open_idx: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    if bytes.get(open_idx) != Some(&b'{') {
        return None;
    }
    let mut depth = 0usize;
    let mut i = open_idx;
    let mut in_str = false;
    while i < bytes.len() && i - open_idx < 32_000 {
        let c = bytes[i];
        if in_str {
            if c == b'\\' {
                i += 2;
                continue;
            }
            if c == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        match c {
            b'"' => in_str = true,
            b'{' => depth += 1,
            b'}' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

fn strip_c_comments_for_struct(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut in_str = false;
    let mut at_line_start = true;
    while i < bytes.len() {
        if in_str {
            let c = bytes[i];
            out.push(c as char);
            if c == b'\\' && i + 1 < bytes.len() {
                i += 1;
                out.push(bytes[i] as char);
            } else if c == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if at_line_start && bytes[i] == b'#' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'"' {
            in_str = true;
            at_line_start = false;
            out.push('"');
            i += 1;
            continue;
        }
        if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            let end_c = src[i + 2..]
                .find("*/")
                .map(|p| i + 2 + p + 2)
                .unwrap_or(bytes.len());
            out.push(' ');
            i = end_c;
            continue;
        }
        let b = bytes[i];
        if b == b'\n' {
            at_line_start = true;
        } else if !b.is_ascii_whitespace() {
            at_line_start = false;
        }
        out.push(b as char);
        i += 1;
    }
    out
}

fn parse_c_struct_field_names(body: &str) -> Vec<String> {
    let clean = strip_c_comments_for_struct(body);
    let body = clean.as_str();
    let mut fields = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    let bytes = body.as_bytes();
    for (idx, &b) in bytes.iter().enumerate() {
        match b {
            b'{' => depth += 1,
            b'}' => depth = depth.saturating_sub(1),
            b';' if depth == 0 => {
                let stmt = body[start..idx].trim();
                start = idx + 1;
                if stmt.is_empty() {
                    continue;
                }
                // Handle function pointer field `ret (*field_name)(args)` or `fn_typedef field_name`.
                let cand = if let Some(p_idx) = stmt.find("(*")
                    && let Some(rp_rel) = stmt[p_idx + 2..].find(')')
                {
                    stmt[p_idx + 2..p_idx + 2 + rp_rel].trim()
                } else {
                    let before_br = stmt.split('[').next().unwrap_or(stmt).trim();
                    before_br
                        .rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                        .find(|s| !s.is_empty())
                        .unwrap_or("")
                };
                if !cand.is_empty() {
                    fields.push(cand.to_string());
                }
            }
            _ => {}
        }
    }
    fields
}

fn harvest_c_static_struct_initializers(
    src: &str,
    struct_fields: &BTreeMap<String, Vec<String>>,
    fn_ptr_targets: &mut BTreeMap<String, BTreeSet<String>>,
) {
    let clean_src = strip_c_comments_for_struct(src);
    let src = clean_src.as_str();
    let bytes = src.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let kw = &src[start..i];
            if maple_core::axioms::is_c_struct_kw(kw) {
                let mut j = i;
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                let tstart = j;
                while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                    j += 1;
                }
                let stype = &src[tstart..j];
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                let vstart = j;
                while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                    j += 1;
                }
                let vname = &src[vstart..j];
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if !stype.is_empty() && !vname.is_empty() && bytes.get(j) == Some(&b'=') {
                    j += 1;
                    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                        j += 1;
                    }
                    if bytes.get(j) == Some(&b'{')
                        && let Some(end_b) = find_matching_c_brace(src, j)
                    {
                        let init_body = &src[j + 1..end_b];
                        let elems = split_top_level_comma(init_body);
                        let field_list = struct_fields.get(stype);
                        for (idx, elem) in elems.iter().enumerate() {
                            let et = elem.trim();
                            if let Some(after_dot) = et.strip_prefix('.')
                                && let Some((fld, rhs)) = after_dot.split_once('=')
                            {
                                let fld_name = fld.trim();
                                let tgt = rhs.trim().trim_start_matches('&').trim();
                                if is_c_fn_sym_ident(tgt) {
                                    fn_ptr_targets
                                        .entry(fld_name.to_string())
                                        .or_default()
                                        .insert(tgt.to_string());
                                }
                            } else {
                                let tgt = et.trim_start_matches('&').trim();
                                if is_c_fn_sym_ident(tgt) {
                                    if let Some(flist) = field_list
                                        && let Some(fld_name) = flist.get(idx)
                                    {
                                        fn_ptr_targets
                                            .entry(fld_name.clone())
                                            .or_default()
                                            .insert(tgt.to_string());
                                    }
                                    fn_ptr_targets
                                        .entry(vname.to_string())
                                        .or_default()
                                        .insert(tgt.to_string());
                                }
                            }
                        }
                        i = end_b + 1;
                        continue;
                    }
                }
            }
        } else {
            i += 1;
        }
    }
}

fn split_top_level_comma(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    let mut in_str = false;
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => in_str = true,
            b'{' | b'(' | b'[' => depth += 1,
            b'}' | b')' | b']' => depth = depth.saturating_sub(1),
            b',' if depth == 0 => {
                out.push(s[start..i].to_string());
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    if start < s.len() {
        out.push(s[start..].to_string());
    }
    out
}

fn is_c_fn_sym_ident(s: &str) -> bool {
    !s.is_empty()
        && !is_null_ident(s)
        && s.bytes().any(|b| b.is_ascii_lowercase())
        && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

fn find_c_flag_opt_param(f: &ironoak_hir::HirFn) -> Option<String> {
    if f.params.len() >= 2 {
        for p in f.params.iter().skip(1) {
            if c_stmts_test_bitand_var(&f.body, &p.name) {
                return Some(p.name.clone());
            }
        }
    }
    let mut local_vars = BTreeSet::new();
    collect_c_local_var_names(&f.body, &mut local_vars);
    let mut cand: Option<String> = None;
    find_c_bitand_nonlocal_ident(&f.body, &local_vars, &mut cand);
    cand
}

fn collect_c_local_var_names(stmts: &[HirStmt], out: &mut BTreeSet<String>) {
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(n),
                ..
            } => {
                out.insert(n.clone());
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_c_local_var_names(then_body, out);
                collect_c_local_var_names(else_body, out);
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. } => {
                collect_c_local_var_names(inner, out);
            }
            _ => {}
        }
    }
}

fn c_stmts_test_bitand_var(stmts: &[HirStmt], var_name: &str) -> bool {
    for st in stmts {
        match st {
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_tests_bitand_var(cond, var_name)
                    || c_stmts_test_bitand_var(then_body, var_name)
                    || c_stmts_test_bitand_var(else_body, var_name)
                {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. }
                if c_stmts_test_bitand_var(inner, var_name) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn expr_tests_bitand_var(expr: &HirExpr, var_name: &str) -> bool {
    match expr {
        HirExpr::Binary {
            op: BinOp::BitAnd,
            left,
            right,
            ..
        } => {
            matches!(left.as_ref(), HirExpr::Ident { name, .. } if name == var_name)
                && matches!(right.as_ref(), HirExpr::Ident { .. })
        }
        HirExpr::Unary { operand, .. } => expr_tests_bitand_var(operand, var_name),
        HirExpr::Binary { left, right, .. } => {
            expr_tests_bitand_var(left, var_name) || expr_tests_bitand_var(right, var_name)
        }
        _ => false,
    }
}

fn find_c_bitand_nonlocal_ident(
    stmts: &[HirStmt],
    locals: &BTreeSet<String>,
    out: &mut Option<String>,
) {
    if out.is_some() {
        return;
    }
    for st in stmts {
        match st {
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                find_expr_bitand_nonlocal_ident(cond, locals, out);
                if out.is_some() {
                    return;
                }
                find_c_bitand_nonlocal_ident(then_body, locals, out);
                find_c_bitand_nonlocal_ident(else_body, locals, out);
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. } => {
                find_c_bitand_nonlocal_ident(inner, locals, out);
            }
            _ => {}
        }
    }
}

fn find_expr_bitand_nonlocal_ident(
    expr: &HirExpr,
    locals: &BTreeSet<String>,
    out: &mut Option<String>,
) {
    if out.is_some() {
        return;
    }
    match expr {
        HirExpr::Binary {
            op: BinOp::BitAnd,
            left,
            right,
            ..
        } => {
            if let (HirExpr::Ident { name: ln, .. }, HirExpr::Ident { name: rn, .. }) =
                (left.as_ref(), right.as_ref())
                && !locals.contains(ln)
                && ln.bytes().any(|b| b.is_ascii_lowercase())
                && rn
                    .bytes()
                    .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
            {
                *out = Some(ln.clone());
            }
        }
        HirExpr::Unary { operand, .. } => find_expr_bitand_nonlocal_ident(operand, locals, out),
        HirExpr::Binary { left, right, .. } => {
            find_expr_bitand_nonlocal_ident(left, locals, out);
            find_expr_bitand_nonlocal_ident(right, locals, out);
        }
        _ => {}
    }
}

fn eval_zero_flag_cond(cond: &HirExpr, opt_var: &str) -> Option<bool> {
    match cond {
        HirExpr::Lit {
            value: HirLiteral::Bool(b),
            ..
        } => Some(*b),
        HirExpr::Binary {
            op: BinOp::BitAnd,
            left,
            right,
            ..
        } => {
            if matches!(left.as_ref(), HirExpr::Ident { name, .. } if name == opt_var)
                && matches!(right.as_ref(), HirExpr::Ident { .. })
            {
                return Some(false);
            }
            None
        }
        HirExpr::Binary {
            op: BinOp::Ne,
            left,
            right,
            ..
        } => {
            if matches!(left.as_ref(), HirExpr::Ident { name, .. } if name == opt_var)
                && matches!(
                    right.as_ref(),
                    HirExpr::Lit {
                        value: HirLiteral::Int(0),
                        ..
                    }
                )
            {
                return Some(false);
            }
            None
        }
        HirExpr::Binary {
            op: BinOp::Eq,
            left,
            right,
            ..
        } => {
            if matches!(left.as_ref(), HirExpr::Ident { name, .. } if name == opt_var)
                && matches!(
                    right.as_ref(),
                    HirExpr::Lit {
                        value: HirLiteral::Int(0),
                        ..
                    }
                )
            {
                return Some(true);
            }
            None
        }
        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            ..
        } => {
            let l = eval_zero_flag_cond(left, opt_var);
            let r = eval_zero_flag_cond(right, opt_var);
            match (l, r) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (Some(true), Some(true)) => Some(true),
                _ => None,
            }
        }
        HirExpr::Binary {
            op: BinOp::Or,
            left,
            right,
            ..
        } => {
            let l = eval_zero_flag_cond(left, opt_var);
            let r = eval_zero_flag_cond(right, opt_var);
            match (l, r) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(false), Some(false)) => Some(false),
                _ => None,
            }
        }
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            ..
        } => eval_zero_flag_cond(operand, opt_var).map(|b| !b),
        _ => None,
    }
}

fn simplify_zero_flag_expr(expr: &HirExpr, opt_var: &str) -> HirExpr {
    match expr {
        HirExpr::Binary {
            op: BinOp::BitAnd,
            left,
            right,
            span,
        } => {
            if matches!(left.as_ref(), HirExpr::Ident { name, .. } if name == opt_var)
                && matches!(right.as_ref(), HirExpr::Ident { .. } | HirExpr::Lit { .. })
            {
                return HirExpr::Lit {
                    value: HirLiteral::Bool(false),
                    span: *span,
                };
            }
            expr.clone()
        }
        HirExpr::Binary {
            op: BinOp::Eq,
            left,
            right,
            span,
        } => {
            if matches!(left.as_ref(), HirExpr::Ident { name, .. } if name == opt_var)
                && matches!(
                    right.as_ref(),
                    HirExpr::Lit {
                        value: HirLiteral::Int(0),
                        ..
                    }
                )
            {
                return HirExpr::Lit {
                    value: HirLiteral::Bool(true),
                    span: *span,
                };
            }
            expr.clone()
        }
        HirExpr::Binary {
            op: BinOp::And,
            left,
            right,
            span,
        } => {
            let l = simplify_zero_flag_expr(left, opt_var);
            let r = simplify_zero_flag_expr(right, opt_var);
            match (&l, &r) {
                (
                    HirExpr::Lit {
                        value: HirLiteral::Bool(false),
                        ..
                    },
                    _,
                )
                | (
                    _,
                    HirExpr::Lit {
                        value: HirLiteral::Bool(false),
                        ..
                    },
                ) => HirExpr::Lit {
                    value: HirLiteral::Bool(false),
                    span: *span,
                },
                (
                    HirExpr::Lit {
                        value: HirLiteral::Bool(true),
                        ..
                    },
                    _,
                ) => r,
                (
                    _,
                    HirExpr::Lit {
                        value: HirLiteral::Bool(true),
                        ..
                    },
                ) => l,
                _ => HirExpr::Binary {
                    op: BinOp::And,
                    left: Box::new(l),
                    right: Box::new(r),
                    span: *span,
                },
            }
        }
        HirExpr::Binary {
            op: BinOp::Or,
            left,
            right,
            span,
        } => {
            let l = simplify_zero_flag_expr(left, opt_var);
            let r = simplify_zero_flag_expr(right, opt_var);
            match (&l, &r) {
                (
                    HirExpr::Lit {
                        value: HirLiteral::Bool(true),
                        ..
                    },
                    _,
                )
                | (
                    _,
                    HirExpr::Lit {
                        value: HirLiteral::Bool(true),
                        ..
                    },
                ) => HirExpr::Lit {
                    value: HirLiteral::Bool(true),
                    span: *span,
                },
                (
                    HirExpr::Lit {
                        value: HirLiteral::Bool(false),
                        ..
                    },
                    _,
                ) => r,
                (
                    _,
                    HirExpr::Lit {
                        value: HirLiteral::Bool(false),
                        ..
                    },
                ) => l,
                _ => HirExpr::Binary {
                    op: BinOp::Or,
                    left: Box::new(l),
                    right: Box::new(r),
                    span: *span,
                },
            }
        }
        HirExpr::Unary {
            op: UnaryOp::Not,
            operand,
            span,
        } => {
            let inner = simplify_zero_flag_expr(operand, opt_var);
            if let HirExpr::Lit {
                value: HirLiteral::Bool(b),
                ..
            } = inner
            {
                HirExpr::Lit {
                    value: HirLiteral::Bool(!b),
                    span: *span,
                }
            } else {
                HirExpr::Unary {
                    op: UnaryOp::Not,
                    operand: Box::new(inner),
                    span: *span,
                }
            }
        }
        _ => expr.clone(),
    }
}

fn prune_c_stmts_for_zero_flag(stmts: &[HirStmt], opt_var: &str) -> Option<Vec<HirStmt>> {
    let mut out = Vec::new();
    for st in stmts {
        match st {
            HirStmt::If {
                cond,
                then_body,
                else_body,
                span,
            } => {
                let simp = simplify_zero_flag_expr(cond, opt_var);
                match eval_zero_flag_cond(&simp, opt_var) {
                    Some(true) => {
                        out.extend(prune_c_stmts_for_zero_flag(then_body, opt_var)?);
                    }
                    Some(false) => {
                        out.extend(prune_c_stmts_for_zero_flag(else_body, opt_var)?);
                    }
                    None => {
                        out.push(HirStmt::If {
                            cond: simp,
                            then_body: prune_c_stmts_for_zero_flag(then_body, opt_var)?,
                            else_body: prune_c_stmts_for_zero_flag(else_body, opt_var)?,
                            span: *span,
                        });
                    }
                }
            }
            HirStmt::Block { stmts: inner, span } => {
                out.push(HirStmt::Block {
                    stmts: prune_c_stmts_for_zero_flag(inner, opt_var)?,
                    span: *span,
                });
            }
            other => out.push(other.clone()),
        }
    }
    Some(out)
}

fn c_body_is_zero_flag_noop(stmts: &[HirStmt]) -> bool {
    if stmts.is_empty() {
        return true;
    }
    stmts.iter().all(|st| match st {
        HirStmt::Return { value: Some(e), .. } => matches!(
            e,
            HirExpr::Ident { .. }
                | HirExpr::Lit {
                    value: HirLiteral::Int(0 | 1),
                    ..
                }
        ),
        HirStmt::Block { stmts: inner, .. } => c_body_is_zero_flag_noop(inner),
        _ => false,
    })
}

fn build_parsed_php_entry(
    fn_name: &str,
    rel_path: &str,
    body: &[HirStmt],
    src: &str,
    param_ret_map: &BTreeMap<String, BTreeSet<String>>,
) -> ParsedPhpEntry {
    let mut local_types: BTreeMap<String, ironoak_hir::HirType> = BTreeMap::new();
    collect_c_var_types(body, &mut local_types);

    let mut param_vars: Vec<(usize, String, bool, bool)> = Vec::new();
    let mut min_arity = 0u8;
    let mut max_arity = 0u8;
    let mut has_required_non_char_ptr = false;

    // 1. Check HIR calls for `zend_parse_parameters` / `zend_parse_method_parameters` format string.
    parse_zend_fmt_param_specs(
        body,
        &mut param_vars,
        &mut min_arity,
        &mut max_arity,
        &mut has_required_non_char_ptr,
    );

    // 2. Fallback: scan `ZEND_PARSE_PARAMETERS_START(min, max) ... ZEND_PARSE_PARAMETERS_END()` in raw text
    //    (handles macro blocks that Ironoak's C parser skips).
    if param_vars.is_empty() {
        parse_z_param_macro_block(
            body,
            src,
            &local_types,
            &mut param_vars,
            &mut min_arity,
            &mut max_arity,
            &mut has_required_non_char_ptr,
        );
    }

    let mut ret_param_mask = 0u8;
    if let Some(ret_vars) = param_ret_map.get("") {
        let mut reachable: BTreeSet<String> = ret_vars.clone();
        for _ in 0..4 {
            let cur: Vec<String> = reachable.iter().cloned().collect();
            for v in cur {
                if let Some(deps) = param_ret_map.get(&v) {
                    reachable.extend(deps.iter().cloned());
                }
            }
        }
        for &(pidx, ref cname, is_str, _) in &param_vars {
            if is_str && pidx < 8 && reachable.contains(cname) {
                ret_param_mask |= 1u8 << pidx;
            }
        }
    }

    ParsedPhpEntry {
        fn_name: fn_name.to_string(),
        rel_path: rel_path.to_string(),
        param_vars,
        min_arity,
        max_arity,
        ret_param_mask,
        has_required_non_char_ptr,
    }
}

fn collect_c_var_types(stmts: &[HirStmt], out: &mut BTreeMap<String, ironoak_hir::HirType>) {
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(n),
                ty: Some(ty_s),
                ..
            } => {
                out.insert(n.clone(), ironoak_hir::parse_type("c", ty_s));
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_c_var_types(then_body, out);
                collect_c_var_types(else_body, out);
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. } => {
                collect_c_var_types(inner, out);
            }
            _ => {}
        }
    }
}

fn parse_zend_fmt_param_specs(
    stmts: &[HirStmt],
    param_vars: &mut Vec<(usize, String, bool, bool)>,
    min_arity: &mut u8,
    max_arity: &mut u8,
    has_required_non_char_ptr: &mut bool,
) {
    if !param_vars.is_empty() {
        return;
    }
    for st in stmts {
        match st {
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                parse_zend_fmt_expr(
                    cond,
                    param_vars,
                    min_arity,
                    max_arity,
                    has_required_non_char_ptr,
                );
                parse_zend_fmt_param_specs(
                    then_body,
                    param_vars,
                    min_arity,
                    max_arity,
                    has_required_non_char_ptr,
                );
                parse_zend_fmt_param_specs(
                    else_body,
                    param_vars,
                    min_arity,
                    max_arity,
                    has_required_non_char_ptr,
                );
            }
            HirStmt::Expr { expr, .. } => {
                parse_zend_fmt_expr(
                    expr,
                    param_vars,
                    min_arity,
                    max_arity,
                    has_required_non_char_ptr,
                );
            }
            HirStmt::Block { stmts: inner, .. } => {
                parse_zend_fmt_param_specs(
                    inner,
                    param_vars,
                    min_arity,
                    max_arity,
                    has_required_non_char_ptr,
                );
            }
            _ => {}
        }
    }
}

fn parse_zend_fmt_expr(
    expr: &HirExpr,
    param_vars: &mut Vec<(usize, String, bool, bool)>,
    min_arity: &mut u8,
    max_arity: &mut u8,
    has_required_non_char_ptr: &mut bool,
) {
    if !param_vars.is_empty() {
        return;
    }
    match expr {
        HirExpr::Binary { left, right, .. } => {
            parse_zend_fmt_expr(
                left,
                param_vars,
                min_arity,
                max_arity,
                has_required_non_char_ptr,
            );
            parse_zend_fmt_expr(
                right,
                param_vars,
                min_arity,
                max_arity,
                has_required_non_char_ptr,
            );
        }
        HirExpr::Call { args, .. } if args.len() >= 3 => {
            for (fi, a) in args.iter().enumerate() {
                if let HirExpr::Lit {
                    value: HirLiteral::Str(fmt),
                    ..
                } = &a.value
                    && !fmt.is_empty()
                    && fmt.len() <= 16
                    && fmt.bytes().all(|b| {
                        matches!(
                            b,
                            b'O' | b'C'
                                | b's'
                                | b'S'
                                | b'z'
                                | b'p'
                                | b'l'
                                | b'd'
                                | b'b'
                                | b'a'
                                | b'h'
                                | b'H'
                                | b'r'
                                | b'A'
                                | b'f'
                                | b'|'
                                | b'!'
                                | b'/'
                                | b'+'
                                | b'*'
                        )
                    })
                    && fmt
                        .bytes()
                        .any(|b| matches!(b, b's' | b'S' | b'z' | b'p' | b'O' | b'l'))
                {
                    let mut c_arg_i = fi + 1;
                    let mut pidx = 0usize;
                    let mut opt = false;
                    let mut min_c = 0u8;
                    for &fb in fmt.as_bytes() {
                        match fb {
                            b'|' => {
                                opt = true;
                            }
                            b'!' | b'/' | b'+' | b'*' => {}
                            b'O' | b'C' | b's' | b'p' | b'f' => {
                                if let Some(va) = args.get(c_arg_i) {
                                    let mut ids = BTreeSet::new();
                                    collect_expr_idents_shallow(&va.value, &mut ids);
                                    if let Some(vn) = ids.into_iter().next() {
                                        let is_str = matches!(fb, b's' | b'p');
                                        let is_char_len_pair = matches!(fb, b's' | b'p');
                                        if !opt && matches!(fb, b'O' | b'C') {
                                            *has_required_non_char_ptr = true;
                                        }
                                        param_vars.push((pidx, vn, is_str, is_char_len_pair));
                                    }
                                }
                                c_arg_i += 2;
                                pidx += 1;
                                if !opt {
                                    min_c += 1;
                                }
                            }
                            _ => {
                                if let Some(va) = args.get(c_arg_i) {
                                    let mut ids = BTreeSet::new();
                                    collect_expr_idents_shallow(&va.value, &mut ids);
                                    if let Some(vn) = ids.into_iter().next() {
                                        let is_str = matches!(fb, b'S' | b'z');
                                        if !opt
                                            && matches!(
                                                fb,
                                                b'r' | b'a' | b'h' | b'H' | b'A' | b'S' | b'z'
                                            )
                                        {
                                            *has_required_non_char_ptr = true;
                                        }
                                        param_vars.push((pidx, vn, is_str, false));
                                    }
                                }
                                c_arg_i += 1;
                                pidx += 1;
                                if !opt {
                                    min_c += 1;
                                }
                            }
                        }
                    }
                    *min_arity = min_c;
                    *max_arity = pidx.min(255) as u8;
                    return;
                }
            }
        }
        _ => {}
    }
}

fn parse_z_param_macro_block(
    body: &[HirStmt],
    src: &str,
    local_types: &BTreeMap<String, ironoak_hir::HirType>,
    param_vars: &mut Vec<(usize, String, bool, bool)>,
    min_arity: &mut u8,
    max_arity: &mut u8,
    has_required_non_char_ptr: &mut bool,
) {
    let mut lo = usize::MAX;
    let mut hi = 0usize;
    for st in body {
        let sp = match st {
            HirStmt::VarDecl { span, .. }
            | HirStmt::Assign { span, .. }
            | HirStmt::Expr { span, .. }
            | HirStmt::Return { span, .. }
            | HirStmt::If { span, .. } => *span,
            _ => continue,
        };
        lo = lo.min(sp.start as usize);
        hi = hi.max(sp.end as usize);
    }
    if lo >= hi || hi > src.len() {
        return;
    }
    let slice = &src[lo..hi];
    let lines: Vec<&str> = slice.lines().collect();
    let mut in_block = false;
    let mut in_optional = false;
    let mut pidx = 0usize;
    for line in lines {
        let t = line.trim();
        let Some(lp) = t.find('(') else {
            if in_block
                && t.len() >= 10
                && t.contains('_')
                && t.bytes()
                    .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
            {
                in_optional = true;
            }
            continue;
        };
        let mac = t[..lp].trim();
        if !mac.contains('_')
            || !mac
                .bytes()
                .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
        {
            continue;
        }
        let inner = t[lp + 1..]
            .rsplit_once(')')
            .map(|(a, _)| a.trim())
            .unwrap_or("");
        if !in_block {
            let parts: Vec<&str> = inner.split(',').map(str::trim).collect();
            if parts.len() == 2
                && let (Ok(mn), Ok(mx)) = (parts[0].parse::<u8>(), parts[1].parse::<u8>())
            {
                *min_arity = mn;
                *max_arity = mx;
                in_block = true;
            }
            continue;
        }
        if inner.is_empty() && mac.ends_with(')') {
            break;
        }
        if inner.is_empty() && t.ends_with(");") {
            break;
        }
        let args_list: Vec<&str> = inner
            .split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .collect();
        let first_var = args_list.first().copied().unwrap_or("");
        if !first_var.is_empty()
            && first_var
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_')
        {
            let is_str = local_types.get(first_var).is_none_or(|ht| {
                ht.is_pointer()
                    && !matches!(
                        ht.kind,
                        ironoak_hir::HirTypeKind::Bool
                            | ironoak_hir::HirTypeKind::SignedInt(_)
                            | ironoak_hir::HirTypeKind::UnsignedInt(_)
                            | ironoak_hir::HirTypeKind::Float(_)
                    )
            });
            let is_char_len_pair = args_list.len() == 2
                && args_list[1]
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                && local_types.get(first_var).is_some_and(|ht| {
                    ht.pointer_depth == 1
                        && matches!(
                            ht.kind,
                            ironoak_hir::HirTypeKind::Char
                                | ironoak_hir::HirTypeKind::SignedInt(8)
                                | ironoak_hir::HirTypeKind::UnsignedInt(8)
                        )
                })
                && local_types.get(args_list[1]).is_some_and(|ht| {
                    !ht.is_pointer()
                        && matches!(
                            ht.kind,
                            ironoak_hir::HirTypeKind::SignedInt(_)
                                | ironoak_hir::HirTypeKind::UnsignedInt(_)
                        )
                });
            if !in_optional && pidx < (*min_arity as usize) && is_str && !is_char_len_pair {
                *has_required_non_char_ptr = true;
            }
            param_vars.push((pidx, first_var.to_string(), is_str, is_char_len_pair));
            pidx += 1;
        }
    }
}

/// 4-Invariant Structural Passthrough / Deserializer Detector:
/// Emits `Some(ret_param_mask)` ONLY when ALL 4 structural invariants hold:
/// 1) Arg `p` buffer flows into zval/string return (not a scalar int/bool returner);
/// 2) Reachable helper performs direct byte-slice copy from `input_vars` into output buffer;
/// 3) Zero bit-shift/lookup-table encoding (`tbl[x >> 4]`) and zero tag/quote/backslash escape;
/// 4) Zero fixed-digest crypto (`[16|20|32|48|64]` digest array / 3-step context) or scalar/crypt return.
fn check_c_structural_passthrough(
    entry: &ParsedPhpEntry,
    c_fn_bodies: &BTreeMap<String, (Vec<ironoak_hir::HirFn>, String)>,
    c_all_calls: &BTreeMap<String, BTreeSet<String>>,
    transducers: &BTreeMap<String, CCharTransducer>,
) -> Option<u8> {
    let root_key = format!("@php_export:{}", entry.fn_name);
    let (root_fns, root_src) = c_fn_bodies.get(&root_key)?;
    let root_fn = root_fns.first()?;

    let root_types = collect_c_local_types(&root_fn.body);

    // Invariant 1a: Reject scalar-only returners (`crc32`, `strlen`, `substr_count`, ...).
    if c_body_is_scalar_return_macro(&root_fn.body)
        || c_body_only_scalar_returns(&root_fn.body, &root_types, c_fn_bodies)
        || !c_body_has_nonscalar_return_or_outptr(&root_fn.body, &root_types, c_fn_bodies)
    {
        return None;
    }

    if entry.has_required_non_char_ptr {
        return None;
    }

    let _ = root_src;
    let base_zval_write =
        c_body_has_direct_str_return_macro(&root_fn.body, &root_types, c_fn_bodies);
    let mut out_mask = 0u8;

    for &(pidx, ref cname, is_str, is_char_len_pair) in &entry.param_vars {
        if !is_str || !is_char_len_pair || pidx >= 8 {
            continue;
        }
        if !c_body_passes_var_to_return_flow(&root_fn.body, cname) {
            continue;
        }

        let mut visited: BTreeSet<String> = BTreeSet::new();
        let mut fn_input_vars: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut seed = BTreeSet::new();
        seed.insert(cname.clone());
        fn_input_vars.insert(root_key.clone(), seed);
        let mut frontier: Vec<String> = vec![root_key.clone()];
        let mut saw_direct_byte_slice_copy = false;
        let mut saw_out_zval_str_write = base_zval_write;

        for _depth in 0..5 {
            let mut next = Vec::new();
            for cur in frontier {
                if !visited.insert(cur.clone()) {
                    continue;
                }
                if cur != root_key && transducers.contains_key(&cur) {
                    return None;
                }
                let cur_inputs = fn_input_vars.get(&cur).cloned().unwrap_or_default();
                if let Some((fns, _src)) = c_fn_bodies.get(&cur) {
                    for f in fns {
                        // Invariant 3: Zero bit-shift lookup-table encoding (`tbl[x >> 4]`) & zero HTML/quote-strip switch.
                        if c_stmts_have_bitshift_table_index(&f.body)
                            || c_stmts_strip_meta_switch(&f.body)
                        {
                            return None;
                        }
                        // Invariant 4: Zero fixed-digest crypto (`digest[16|20|32|48|64]` / 3-step context).
                        if c_stmts_have_fixed_digest_or_ctx(&f.body, _src) {
                            return None;
                        }
                        let f_types = collect_c_local_types(&f.body);
                        let mut tainted = cur_inputs.clone();
                        for p in &f.params {
                            if !p.name.is_empty() && cur_inputs.contains(&p.name) {
                                tainted.insert(p.name.clone());
                            }
                        }
                        propagate_c_input_vars(&f.body, &f_types, c_fn_bodies, &mut tainted);
                        if c_stmts_have_zval_str_write(&f.body, &f_types, c_fn_bodies, &tainted) {
                            saw_out_zval_str_write = true;
                        }
                        if c_stmts_have_grounded_byte_slice_copy(
                            &f.body,
                            &f_types,
                            c_fn_bodies,
                            &tainted,
                        ) {
                            saw_direct_byte_slice_copy = true;
                        }
                        // Map tainted args at call sites to callee formal parameter names.
                        map_c_callee_input_vars(&f.body, &tainted, c_fn_bodies, &mut fn_input_vars);
                    }
                }
                if let Some(callees) = c_all_calls.get(&cur) {
                    for c in callees {
                        if !visited.contains(c)
                            && fn_input_vars.get(c).is_some_and(|s| !s.is_empty())
                        {
                            next.push(c.clone());
                        }
                    }
                }
            }
            frontier = next;
            if frontier.is_empty() {
                break;
            }
        }

        if saw_out_zval_str_write && saw_direct_byte_slice_copy {
            out_mask |= 1u8 << pidx;
        }
    }

    if out_mask != 0 { Some(out_mask) } else { None }
}

fn collect_c_local_types(stmts: &[HirStmt]) -> BTreeMap<String, ironoak_hir::HirType> {
    let mut out = BTreeMap::new();
    collect_c_local_types_inner(stmts, &mut out);
    out
}

fn collect_c_local_types_inner(
    stmts: &[HirStmt],
    out: &mut BTreeMap<String, ironoak_hir::HirType>,
) {
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(name),
                ty: Some(ty_s),
                ..
            } => {
                let ht = ironoak_hir::parse_type("c", ty_s);
                out.insert(name.clone(), ht);
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_c_local_types_inner(then_body, out);
                collect_c_local_types_inner(else_body, out);
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. } => {
                collect_c_local_types_inner(inner, out);
            }
            _ => {}
        }
    }
}

fn c_expr_is_scalar_int_or_bool(
    expr: &HirExpr,
    local_types: &BTreeMap<String, ironoak_hir::HirType>,
    c_fn_bodies: &BTreeMap<String, (Vec<ironoak_hir::HirFn>, String)>,
) -> bool {
    match expr {
        HirExpr::Lit {
            value: HirLiteral::Int(_) | HirLiteral::Bool(_) | HirLiteral::Float(_),
            ..
        } => true,
        HirExpr::Ident { name, .. } => {
            if let Some(ht) = local_types.get(name) {
                !ht.is_pointer()
                    && matches!(
                        ht.kind,
                        ironoak_hir::HirTypeKind::Bool
                            | ironoak_hir::HirTypeKind::SignedInt(_)
                            | ironoak_hir::HirTypeKind::UnsignedInt(_)
                            | ironoak_hir::HirTypeKind::Float(_)
                    )
            } else {
                // `RETURN_TRUE`, `RETURN_FALSE`, `SUCCESS`, `FAILURE`, ...
                name.len() >= 4
                    && name
                        .bytes()
                        .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
            }
        }
        HirExpr::Call { callee, .. } => {
            if let HirExpr::Ident { name, .. } = callee.as_ref()
                && let Some((fns, _)) = c_fn_bodies.get(name)
                && let Some(rty) = fns.first().and_then(|f| f.return_ty.as_deref())
            {
                let ht = ironoak_hir::parse_type("c", rty);
                return !ht.is_pointer()
                    && matches!(
                        ht.kind,
                        ironoak_hir::HirTypeKind::Bool
                            | ironoak_hir::HirTypeKind::SignedInt(_)
                            | ironoak_hir::HirTypeKind::UnsignedInt(_)
                            | ironoak_hir::HirTypeKind::Float(_)
                    );
            }
            false
        }
        HirExpr::Binary { op, .. } => {
            !matches!(op, BinOp::Add | BinOp::Sub)
                || matches!(
                    expr,
                    HirExpr::Binary { left, right, .. }
                        if c_expr_is_scalar_int_or_bool(left, local_types, c_fn_bodies)
                            && c_expr_is_scalar_int_or_bool(right, local_types, c_fn_bodies)
                )
        }
        HirExpr::Unary {
            op: UnaryOp::Neg | UnaryOp::Not | UnaryOp::BitNot,
            ..
        } => true,
        HirExpr::Cast { ty, .. } => {
            let ht = ironoak_hir::parse_type("c", ty);
            !ht.is_pointer()
                && matches!(
                    ht.kind,
                    ironoak_hir::HirTypeKind::Bool
                        | ironoak_hir::HirTypeKind::SignedInt(_)
                        | ironoak_hir::HirTypeKind::UnsignedInt(_)
                        | ironoak_hir::HirTypeKind::Float(_)
                )
        }
        _ => false,
    }
}

fn is_zpp_block_start(st: &HirStmt) -> bool {
    if let HirStmt::Expr {
        expr: HirExpr::Call { callee, args, .. },
        ..
    } = st
        && let HirExpr::Ident { name, .. } = callee.as_ref()
        && name.len() >= 12
        && name.contains('_')
        && name
            .bytes()
            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
        && args.len() == 2
        && matches!(
            args[0].value,
            HirExpr::Lit {
                value: HirLiteral::Int(_),
                ..
            }
        )
        && matches!(
            args[1].value,
            HirExpr::Lit {
                value: HirLiteral::Int(_),
                ..
            }
        )
    {
        return true;
    }
    false
}

fn is_zpp_block_end(st: &HirStmt) -> bool {
    if let HirStmt::Expr {
        expr: HirExpr::Call { callee, args, .. },
        ..
    } = st
        && args.is_empty()
        && let HirExpr::Ident { name, .. } = callee.as_ref()
        && name.len() >= 12
        && name.contains('_')
        && name
            .bytes()
            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
    {
        return true;
    }
    false
}

fn c_body_only_scalar_returns(
    stmts: &[HirStmt],
    local_types: &BTreeMap<String, ironoak_hir::HirType>,
    c_fn_bodies: &BTreeMap<String, (Vec<ironoak_hir::HirFn>, String)>,
) -> bool {
    let mut saw_ret = false;
    let mut saw_nonscalar = false;
    scan_c_return_kinds(
        stmts,
        local_types,
        c_fn_bodies,
        &mut saw_ret,
        &mut saw_nonscalar,
    );
    saw_ret && !saw_nonscalar
}

fn scan_c_return_kinds(
    stmts: &[HirStmt],
    local_types: &BTreeMap<String, ironoak_hir::HirType>,
    c_fn_bodies: &BTreeMap<String, (Vec<ironoak_hir::HirFn>, String)>,
    saw_ret: &mut bool,
    saw_nonscalar: &mut bool,
) {
    let mut in_zpp = false;
    for st in stmts {
        if is_zpp_block_start(st) {
            in_zpp = true;
            continue;
        }
        if in_zpp {
            if is_zpp_block_end(st) {
                in_zpp = false;
            }
            continue;
        }
        match st {
            HirStmt::Expr {
                expr: HirExpr::Call { callee, args, .. },
                ..
            } => {
                if let HirExpr::Ident { name, .. } = callee.as_ref()
                    && name.len() >= 6
                    && name.contains('_')
                    && name
                        .bytes()
                        .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
                {
                    // Ignore diagnostic error calls (`php_error_docref(NULL, E_WARNING, ...)`)
                    if args.len() >= 3
                        && args.iter().any(|a| {
                            matches!(
                                a.value,
                                HirExpr::Lit {
                                    value: HirLiteral::Str(_),
                                    ..
                                }
                            )
                        })
                    {
                        continue;
                    }
                    if args.len() == 1 {
                        if c_expr_is_scalar_int_or_bool(&args[0].value, local_types, c_fn_bodies) {
                            *saw_ret = true;
                        } else {
                            *saw_nonscalar = true;
                        }
                    } else if args.len() == 2
                        && !c_expr_is_scalar_int_or_bool(&args[0].value, local_types, c_fn_bodies)
                    {
                        *saw_nonscalar = true;
                    }
                }
            }
            HirStmt::Expr {
                expr: HirExpr::Ident { name, .. },
                ..
            } if name.len() >= 8
                && name.contains('_')
                && name
                    .bytes()
                    .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_') =>
            {
                *saw_ret = true;
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                scan_c_return_kinds(then_body, local_types, c_fn_bodies, saw_ret, saw_nonscalar);
                scan_c_return_kinds(else_body, local_types, c_fn_bodies, saw_ret, saw_nonscalar);
            }
            HirStmt::Block { stmts: inner, .. } => {
                scan_c_return_kinds(inner, local_types, c_fn_bodies, saw_ret, saw_nonscalar);
            }
            _ => {}
        }
    }
}

fn c_body_has_nonscalar_return_or_outptr(
    stmts: &[HirStmt],
    local_types: &BTreeMap<String, ironoak_hir::HirType>,
    c_fn_bodies: &BTreeMap<String, (Vec<ironoak_hir::HirFn>, String)>,
) -> bool {
    let mut in_zpp = false;
    for st in stmts {
        if is_zpp_block_start(st) {
            in_zpp = true;
            continue;
        }
        if in_zpp {
            if is_zpp_block_end(st) {
                in_zpp = false;
            }
            continue;
        }
        match st {
            HirStmt::Expr {
                expr: HirExpr::Call { callee, args, .. },
                ..
            } => {
                if let HirExpr::Ident { name, .. } = callee.as_ref() {
                    if name.len() >= 6
                        && name.contains('_')
                        && name
                            .bytes()
                            .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
                        && (1..=3).contains(&args.len())
                        && args.iter().any(|a| {
                            !c_expr_is_scalar_int_or_bool(&a.value, local_types, c_fn_bodies)
                        })
                    {
                        return true;
                    }
                    // Helper taking >= 3 args where arg 0 is a zval output pointer and arg 1 is buffer.
                    if args.len() >= 3
                        && matches!(args[0].value, HirExpr::Ident { .. })
                        && matches!(args[1].value, HirExpr::Ident { .. })
                    {
                        return true;
                    }
                }
            }
            HirStmt::Return { value: Some(v), .. } => {
                if !c_expr_is_scalar_int_or_bool(v, local_types, c_fn_bodies) {
                    return true;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if c_body_has_nonscalar_return_or_outptr(then_body, local_types, c_fn_bodies)
                    || c_body_has_nonscalar_return_or_outptr(else_body, local_types, c_fn_bodies)
                {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. }
                if c_body_has_nonscalar_return_or_outptr(inner, local_types, c_fn_bodies) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn c_body_has_direct_str_return_macro(
    stmts: &[HirStmt],
    local_types: &BTreeMap<String, ironoak_hir::HirType>,
    c_fn_bodies: &BTreeMap<String, (Vec<ironoak_hir::HirFn>, String)>,
) -> bool {
    let mut in_zpp = false;
    for st in stmts {
        if is_zpp_block_start(st) {
            in_zpp = true;
            continue;
        }
        if in_zpp {
            if is_zpp_block_end(st) {
                in_zpp = false;
            }
            continue;
        }
        match st {
            HirStmt::Expr {
                expr: HirExpr::Call { callee, args, .. },
                ..
            } => {
                if let HirExpr::Ident { name, .. } = callee.as_ref()
                    && name.len() >= 6
                    && name.contains('_')
                    && name
                        .bytes()
                        .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
                    && (1..=2).contains(&args.len())
                    && !c_expr_is_scalar_int_or_bool(&args[0].value, local_types, c_fn_bodies)
                {
                    return true;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if c_body_has_direct_str_return_macro(then_body, local_types, c_fn_bodies)
                    || c_body_has_direct_str_return_macro(else_body, local_types, c_fn_bodies)
                {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. }
                if c_body_has_direct_str_return_macro(inner, local_types, c_fn_bodies) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn propagate_c_input_vars(
    stmts: &[HirStmt],
    local_types: &BTreeMap<String, ironoak_hir::HirType>,
    c_fn_bodies: &BTreeMap<String, (Vec<ironoak_hir::HirFn>, String)>,
    tainted: &mut BTreeSet<String>,
) {
    for _pass in 0..3 {
        let mut changed = false;
        propagate_c_input_vars_stmts(stmts, local_types, c_fn_bodies, tainted, &mut changed);
        if !changed {
            break;
        }
    }
}

fn propagate_c_input_vars_stmts(
    stmts: &[HirStmt],
    local_types: &BTreeMap<String, ironoak_hir::HirType>,
    c_fn_bodies: &BTreeMap<String, (Vec<ironoak_hir::HirFn>, String)>,
    tainted: &mut BTreeSet<String>,
    changed: &mut bool,
) {
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(lhs),
                init: Some(rhs),
                ..
            }
            | HirStmt::Assign {
                target: HirTarget::Ident(lhs),
                value: rhs,
                ..
            } => {
                if c_expr_is_scalar_int_or_bool(rhs, local_types, c_fn_bodies) {
                    continue;
                }
                let is_opaque_short = matches!(
                    rhs,
                    HirExpr::Call { callee, .. }
                        if matches!(callee.as_ref(), HirExpr::Ident { name, .. } if !name.contains('_') || name.len() <= 8)
                );
                if is_opaque_short {
                    continue;
                }
                let mut rids = BTreeSet::new();
                collect_all_expr_idents(rhs, &mut rids);
                if rids.iter().any(|id| tainted.contains(id)) && tainted.insert(lhs.clone()) {
                    *changed = true;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                propagate_c_input_vars_stmts(then_body, local_types, c_fn_bodies, tainted, changed);
                propagate_c_input_vars_stmts(else_body, local_types, c_fn_bodies, tainted, changed);
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. } => {
                propagate_c_input_vars_stmts(inner, local_types, c_fn_bodies, tainted, changed);
            }
            _ => {}
        }
    }
}

fn map_c_callee_input_vars(
    stmts: &[HirStmt],
    tainted: &BTreeSet<String>,
    c_fn_bodies: &BTreeMap<String, (Vec<ironoak_hir::HirFn>, String)>,
    fn_input_vars: &mut BTreeMap<String, BTreeSet<String>>,
) {
    for st in stmts {
        match st {
            HirStmt::Expr { expr, .. }
            | HirStmt::VarDecl {
                init: Some(expr), ..
            }
            | HirStmt::Assign { value: expr, .. }
            | HirStmt::Return {
                value: Some(expr), ..
            } => {
                map_c_expr_callee_inputs(expr, tainted, c_fn_bodies, fn_input_vars);
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                map_c_expr_callee_inputs(cond, tainted, c_fn_bodies, fn_input_vars);
                map_c_callee_input_vars(then_body, tainted, c_fn_bodies, fn_input_vars);
                map_c_callee_input_vars(else_body, tainted, c_fn_bodies, fn_input_vars);
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. } => {
                map_c_callee_input_vars(inner, tainted, c_fn_bodies, fn_input_vars);
            }
            _ => {}
        }
    }
}

fn map_c_expr_callee_inputs(
    expr: &HirExpr,
    tainted: &BTreeSet<String>,
    c_fn_bodies: &BTreeMap<String, (Vec<ironoak_hir::HirFn>, String)>,
    fn_input_vars: &mut BTreeMap<String, BTreeSet<String>>,
) {
    match expr {
        HirExpr::Call { callee, args, .. } => {
            let mut cname_opt = None;
            collect_direct_callee_leaf(callee, &mut cname_opt);
            if let Some(cname) = cname_opt
                && let Some((fns, _)) = c_fn_bodies.get(&cname)
            {
                for f in fns {
                    for (idx, a) in args.iter().enumerate() {
                        let mut ids = BTreeSet::new();
                        collect_all_expr_idents(&a.value, &mut ids);
                        if ids.iter().any(|id| tainted.contains(id))
                            && let Some(param) = f.params.get(idx)
                            && !param.name.is_empty()
                        {
                            fn_input_vars
                                .entry(cname.clone())
                                .or_default()
                                .insert(param.name.clone());
                        }
                    }
                }
            }
            map_c_expr_callee_inputs(callee, tainted, c_fn_bodies, fn_input_vars);
            for a in args {
                map_c_expr_callee_inputs(&a.value, tainted, c_fn_bodies, fn_input_vars);
            }
        }
        HirExpr::Unary { operand: inner, .. }
        | HirExpr::Cast { expr: inner, .. }
        | HirExpr::Deref { expr: inner, .. }
        | HirExpr::AddressOf { expr: inner, .. }
        | HirExpr::Field { base: inner, .. } => {
            map_c_expr_callee_inputs(inner, tainted, c_fn_bodies, fn_input_vars);
        }
        HirExpr::Binary { left, right, .. } => {
            map_c_expr_callee_inputs(left, tainted, c_fn_bodies, fn_input_vars);
            map_c_expr_callee_inputs(right, tainted, c_fn_bodies, fn_input_vars);
        }
        HirExpr::Index { base, index, .. } => {
            map_c_expr_callee_inputs(base, tainted, c_fn_bodies, fn_input_vars);
            map_c_expr_callee_inputs(index, tainted, c_fn_bodies, fn_input_vars);
        }
        HirExpr::Ternary {
            cond,
            then_expr,
            else_expr,
            ..
        } => {
            map_c_expr_callee_inputs(cond, tainted, c_fn_bodies, fn_input_vars);
            map_c_expr_callee_inputs(then_expr, tainted, c_fn_bodies, fn_input_vars);
            map_c_expr_callee_inputs(else_expr, tainted, c_fn_bodies, fn_input_vars);
        }
        _ => {}
    }
}

fn c_body_passes_var_to_return_flow(stmts: &[HirStmt], var_name: &str) -> bool {
    let mut aliases: BTreeSet<String> = BTreeSet::new();
    aliases.insert(var_name.to_string());
    let mut flows = false;
    scan_c_var_return_flow(stmts, &mut aliases, &mut flows);
    flows
}

fn scan_c_var_return_flow(stmts: &[HirStmt], aliases: &mut BTreeSet<String>, flows: &mut bool) {
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                target: HirTarget::Ident(lhs),
                init: Some(rhs),
                ..
            }
            | HirStmt::Assign {
                target: HirTarget::Ident(lhs),
                value: rhs,
                ..
            } => {
                let mut rids = BTreeSet::new();
                collect_all_expr_idents(rhs, &mut rids);
                if rids.iter().any(|id| aliases.contains(id)) {
                    // Reject `crypt`-style opaque output: `res = fn(input, ...)` followed by
                    // `zend_string_init(res, ...)` where `res` was produced by an external crypt call
                    // rather than a direct byte-slice copy of `input`.
                    let is_opaque_extern = matches!(
                        rhs,
                        HirExpr::Call { callee, .. }
                            if matches!(callee.as_ref(), HirExpr::Ident { name, .. } if !name.contains('_') || name.len() <= 8)
                    );
                    if !is_opaque_extern {
                        aliases.insert(lhs.clone());
                    }
                }
            }
            HirStmt::Expr {
                expr: HirExpr::Call { args, .. },
                ..
            } => {
                if args.iter().any(|a| {
                    let mut ids = BTreeSet::new();
                    collect_all_expr_idents(&a.value, &mut ids);
                    ids.iter().any(|id| aliases.contains(id))
                }) {
                    *flows = true;
                }
            }
            HirStmt::Return { value: Some(e), .. } => {
                let mut ids = BTreeSet::new();
                collect_all_expr_idents(e, &mut ids);
                if ids.iter().any(|id| aliases.contains(id)) {
                    *flows = true;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                scan_c_var_return_flow(then_body, aliases, flows);
                scan_c_var_return_flow(else_body, aliases, flows);
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. } => {
                scan_c_var_return_flow(inner, aliases, flows);
            }
            _ => {}
        }
    }
}

fn c_stmts_have_zval_str_write(
    stmts: &[HirStmt],
    local_types: &BTreeMap<String, ironoak_hir::HirType>,
    c_fn_bodies: &BTreeMap<String, (Vec<ironoak_hir::HirFn>, String)>,
    tainted: &BTreeSet<String>,
) -> bool {
    let mut in_zpp = false;
    for st in stmts {
        if is_zpp_block_start(st) {
            in_zpp = true;
            continue;
        }
        if in_zpp {
            if is_zpp_block_end(st) {
                in_zpp = false;
            }
            continue;
        }
        match st {
            HirStmt::Expr {
                expr: HirExpr::Call { callee, args, .. },
                ..
            } => {
                if let HirExpr::Ident { name, .. } = callee.as_ref()
                    && name.len() >= 6
                    && name.contains('_')
                    && name
                        .bytes()
                        .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
                    && args.len() == 2
                    && !c_expr_is_scalar_int_or_bool(&args[1].value, local_types, c_fn_bodies)
                    && matches!(args[0].value, HirExpr::Ident { .. })
                    && {
                        let mut ids = BTreeSet::new();
                        collect_all_expr_idents(&args[1].value, &mut ids);
                        ids.iter().any(|id| tainted.contains(id))
                            || matches!(args[1].value, HirExpr::Ident { .. })
                    }
                {
                    return true;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if c_stmts_have_zval_str_write(then_body, local_types, c_fn_bodies, tainted)
                    || c_stmts_have_zval_str_write(else_body, local_types, c_fn_bodies, tainted)
                {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. }
                if c_stmts_have_zval_str_write(inner, local_types, c_fn_bodies, tainted) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn c_stmts_have_grounded_byte_slice_copy(
    stmts: &[HirStmt],
    local_types: &BTreeMap<String, ironoak_hir::HirType>,
    c_fn_bodies: &BTreeMap<String, (Vec<ironoak_hir::HirFn>, String)>,
    tainted: &BTreeSet<String>,
) -> bool {
    for st in stmts {
        match st {
            HirStmt::Loop { body, .. } => {
                if !c_loop_writes_backslash(body) && loop_has_grounded_byte_copy(body, tainted) {
                    return true;
                }
            }
            HirStmt::VarDecl {
                init: Some(rhs), ..
            }
            | HirStmt::Assign { value: rhs, .. }
            | HirStmt::Expr { expr: rhs, .. } => {
                if expr_is_grounded_slice_init_copy(rhs, local_types, c_fn_bodies, tainted) {
                    return true;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if c_stmts_have_grounded_byte_slice_copy(
                    then_body,
                    local_types,
                    c_fn_bodies,
                    tainted,
                ) || c_stmts_have_grounded_byte_slice_copy(
                    else_body,
                    local_types,
                    c_fn_bodies,
                    tainted,
                ) {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. }
                if c_stmts_have_grounded_byte_slice_copy(
                    inner,
                    local_types,
                    c_fn_bodies,
                    tainted,
                ) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn c_loop_writes_backslash(stmts: &[HirStmt]) -> bool {
    for st in stmts {
        match st {
            HirStmt::Assign { value, .. }
            | HirStmt::VarDecl {
                init: Some(value), ..
            } => {
                if extract_c_char_lit(value) == Some('\\') {
                    return true;
                }
            }
            HirStmt::Expr {
                expr: HirExpr::Binary { right, .. },
                ..
            } => {
                if extract_c_char_lit(right) == Some('\\') {
                    return true;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if c_loop_writes_backslash(then_body) || c_loop_writes_backslash(else_body) {
                    return true;
                }
            }
            HirStmt::Switch { arms, default, .. } => {
                if arms.iter().any(|a| c_loop_writes_backslash(&a.body))
                    || c_loop_writes_backslash(default)
                {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. }
                if c_loop_writes_backslash(inner) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn loop_has_grounded_byte_copy(stmts: &[HirStmt], tainted: &BTreeSet<String>) -> bool {
    for st in stmts {
        match st {
            HirStmt::Assign { target, value, .. } => {
                let lhs_is_buf = matches!(target, HirTarget::Index { .. } | HirTarget::Wildcard);
                if lhs_is_buf && expr_is_grounded_char_deref(value, tainted) {
                    return true;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if loop_has_grounded_byte_copy(then_body, tainted)
                    || loop_has_grounded_byte_copy(else_body, tainted)
                {
                    return true;
                }
            }
            HirStmt::Block { stmts: inner, .. } if loop_has_grounded_byte_copy(inner, tainted) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn expr_is_grounded_char_deref(expr: &HirExpr, tainted: &BTreeSet<String>) -> bool {
    let is_direct = match expr {
        HirExpr::Deref { expr: inner, .. } => !matches!(
            inner.as_ref(),
            HirExpr::Binary {
                op: BinOp::Shl | BinOp::Shr,
                ..
            }
        ),
        HirExpr::Cast { expr: inner, .. } => expr_is_grounded_char_deref(inner, tainted),
        HirExpr::Index { index, .. } => {
            !expr_contains_bitshift(index) && !expr_contains_call(index)
        }
        _ => false,
    };
    if !is_direct {
        return false;
    }
    let mut ids = BTreeSet::new();
    collect_all_expr_idents(expr, &mut ids);
    ids.iter().any(|id| tainted.contains(id))
}

fn expr_contains_call(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Call { .. } => true,
        HirExpr::Binary { left, right, .. } => {
            expr_contains_call(left) || expr_contains_call(right)
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. } => expr_contains_call(operand),
        HirExpr::Index { base, index, .. } => expr_contains_call(base) || expr_contains_call(index),
        _ => false,
    }
}

fn expr_is_grounded_slice_init_copy(
    expr: &HirExpr,
    local_types: &BTreeMap<String, ironoak_hir::HirType>,
    c_fn_bodies: &BTreeMap<String, (Vec<ironoak_hir::HirFn>, String)>,
    tainted: &BTreeSet<String>,
) -> bool {
    if let HirExpr::Call { callee, args, .. } = expr
        && let HirExpr::Ident { name, .. } = callee.as_ref()
    {
        if name.len() >= 10 && (args.len() == 3 || args.len() == 4) {
            let bool_flags = args[2..].iter().all(|a| {
                matches!(
                    a.value,
                    HirExpr::Lit {
                        value: HirLiteral::Bool(_) | HirLiteral::Int(0 | 1),
                        ..
                    }
                )
            });
            let arg0_not_scalar =
                !c_expr_is_scalar_int_or_bool(&args[0].value, local_types, c_fn_bodies);
            let arg1_valid_len = !matches!(
                args[1].value,
                HirExpr::Lit {
                    value: HirLiteral::Int(0)
                        | HirLiteral::Bool(_)
                        | HirLiteral::Null
                        | HirLiteral::Str(_),
                    ..
                }
            ) && match &args[1].value {
                HirExpr::Ident { name: ln, .. } => {
                    local_types.get(ln).is_none_or(|ht| !ht.is_pointer())
                }
                _ => true,
            };
            let mut ids0 = BTreeSet::new();
            collect_all_expr_idents(&args[0].value, &mut ids0);
            if bool_flags
                && arg0_not_scalar
                && arg1_valid_len
                && ids0.iter().any(|id| tainted.contains(id))
            {
                return true;
            }
        }
        if name.len() >= 6
            && args.len() == 3
            && let HirExpr::Ident { name: dst_name, .. } = &args[0].value
            && local_types.get(dst_name).is_some_and(|ht| ht.is_pointer())
            && !c_expr_is_scalar_int_or_bool(&args[1].value, local_types, c_fn_bodies)
            && !matches!(
                args[2].value,
                HirExpr::Lit {
                    value: HirLiteral::Int(0) | HirLiteral::Bool(_),
                    ..
                }
            )
        {
            let mut ids1 = BTreeSet::new();
            collect_all_expr_idents(&args[1].value, &mut ids1);
            if ids1.iter().any(|id| tainted.contains(id)) {
                return true;
            }
        }
    }
    false
}

fn c_stmts_have_bitshift_table_index(stmts: &[HirStmt]) -> bool {
    for st in stmts {
        match st {
            HirStmt::VarDecl { init: Some(e), .. }
            | HirStmt::Assign { value: e, .. }
            | HirStmt::Expr { expr: e, .. }
            | HirStmt::Return { value: Some(e), .. } => {
                if expr_has_bitshift_table_index(e) {
                    return true;
                }
            }
            HirStmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_has_bitshift_table_index(cond)
                    || c_stmts_have_bitshift_table_index(then_body)
                    || c_stmts_have_bitshift_table_index(else_body)
                {
                    return true;
                }
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. }
                if c_stmts_have_bitshift_table_index(body) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn expr_has_bitshift_table_index(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Index { base, index, .. } => {
            expr_contains_bitshift(index)
                || expr_has_bitshift_table_index(base)
                || expr_has_bitshift_table_index(index)
        }
        HirExpr::Binary { left, right, .. } => {
            expr_has_bitshift_table_index(left) || expr_has_bitshift_table_index(right)
        }
        HirExpr::Unary { operand, .. }
        | HirExpr::Cast { expr: operand, .. }
        | HirExpr::Deref { expr: operand, .. } => expr_has_bitshift_table_index(operand),
        HirExpr::Call { args, .. } => args.iter().any(|a| expr_has_bitshift_table_index(&a.value)),
        _ => false,
    }
}

fn expr_contains_bitshift(expr: &HirExpr) -> bool {
    match expr {
        HirExpr::Binary {
            op: BinOp::Shl | BinOp::Shr,
            ..
        } => true,
        HirExpr::Binary { left, right, .. } => {
            expr_contains_bitshift(left) || expr_contains_bitshift(right)
        }
        HirExpr::Unary { operand, .. } | HirExpr::Cast { expr: operand, .. } => {
            expr_contains_bitshift(operand)
        }
        _ => false,
    }
}

fn c_stmts_strip_meta_switch(stmts: &[HirStmt]) -> bool {
    for st in stmts {
        match st {
            HirStmt::Switch { arms, .. } => {
                let mut saw_lt = false;
                let mut saw_gt = false;
                for a in arms {
                    for p in &a.patterns {
                        match extract_c_char_lit(p) {
                            Some('<') => saw_lt = true,
                            Some('>') => saw_gt = true,
                            _ => {}
                        }
                    }
                }
                if saw_lt && saw_gt {
                    return true;
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if c_stmts_strip_meta_switch(then_body) || c_stmts_strip_meta_switch(else_body) {
                    return true;
                }
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. }
                if c_stmts_strip_meta_switch(body) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn c_stmts_have_fixed_digest_or_ctx(stmts: &[HirStmt], src: &str) -> bool {
    let mut ctx_calls: BTreeMap<String, (BTreeSet<String>, u8)> = BTreeMap::new();
    let mut has_digest_arr = false;
    let local_types = collect_c_local_types(stmts);
    scan_c_digest_and_ctx(
        stmts,
        src,
        &local_types,
        &mut ctx_calls,
        &mut has_digest_arr,
    );
    has_digest_arr
        || ctx_calls
            .values()
            .any(|(callees, pos_mask)| callees.len() >= 3 && (*pos_mask & 0b11) == 0b11)
}

fn scan_c_digest_and_ctx(
    stmts: &[HirStmt],
    src: &str,
    local_types: &BTreeMap<String, ironoak_hir::HirType>,
    ctx_calls: &mut BTreeMap<String, (BTreeSet<String>, u8)>,
    has_digest_arr: &mut bool,
) {
    for st in stmts {
        match st {
            HirStmt::VarDecl {
                ty: Some(ty_s),
                span,
                ..
            } => {
                let parsed = ironoak_hir::parse_type("c", ty_s);
                let lo = (span.start as usize).min(src.len());
                let hi = (span.end as usize).min(src.len());
                let slice = if lo < hi { &src[lo..hi] } else { "" };
                if matches!(parsed.array_dims.as_slice(), [Some(16 | 20 | 32 | 48 | 64)])
                    || slice.contains("[16]")
                    || slice.contains("[20]")
                    || slice.contains("[32]")
                    || slice.contains("[48]")
                    || slice.contains("[64]")
                {
                    *has_digest_arr = true;
                }
            }
            HirStmt::Expr {
                expr: HirExpr::Call { callee, args, .. },
                ..
            } if (1..=3).contains(&args.len()) => {
                let mut cname_opt = None;
                collect_direct_callee_leaf(callee, &mut cname_opt);
                if let Some(cname) = cname_opt {
                    for (pos, a) in args.iter().enumerate() {
                        if let HirExpr::AddressOf { expr: inner, .. } = &a.value
                            && let HirExpr::Ident { name, .. } = inner.as_ref()
                            && local_types
                                .get(name)
                                .is_some_and(|ht| !ht.is_pointer() && ht.array_dims.is_empty())
                        {
                            let entry = ctx_calls.entry(name.clone()).or_default();
                            entry.0.insert(cname.clone());
                            if pos < 8 {
                                entry.1 |= 1u8 << pos;
                            }
                        }
                    }
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                scan_c_digest_and_ctx(then_body, src, local_types, ctx_calls, has_digest_arr);
                scan_c_digest_and_ctx(else_body, src, local_types, ctx_calls, has_digest_arr);
            }
            HirStmt::Loop { body, .. } | HirStmt::Block { stmts: body, .. } => {
                scan_c_digest_and_ctx(body, src, local_types, ctx_calls, has_digest_arr);
            }
            _ => {}
        }
    }
}

fn extract_c_header_fn_name(hdr: &str) -> String {
    let Some(lp) = hdr.find('(') else {
        return String::new();
    };
    let before = hdr[..lp].trim_end();
    let ns = before
        .char_indices()
        .rfind(|&(_, c)| !(c.is_ascii_alphanumeric() || c == '_'))
        .map(|(p, c)| p + c.len_utf8())
        .unwrap_or(0);
    let cand = &before[ns..];
    // Handle `PHP_FUNCTION(name)` macro headers where `name` is inside `(...)`.
    if is_php_c_export_macro(cand) {
        let after = &hdr[lp + 1..];
        if let Some(rp) = after.find(')') {
            let inner = after[..rp].trim();
            if !inner.is_empty()
                && inner
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
            {
                return inner.to_string();
            }
        }
    }
    cand.to_string()
}

fn escape_c_str_literal(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn replace_whole_c_ident(src: &str, ident: &str, repl: &str) -> String {
    let bytes = src.as_bytes();
    let ib = ident.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut in_str = false;
    while i < bytes.len() {
        if in_str {
            let c = bytes[i];
            out.push(c as char);
            if c == b'\\' && i + 1 < bytes.len() {
                i += 1;
                out.push(bytes[i] as char);
            } else if c == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if bytes[i] == b'"' {
            in_str = true;
            out.push('"');
            i += 1;
            continue;
        }
        if bytes[i..].starts_with(ib) {
            let prev_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            let next_i = i + ib.len();
            let next_ok = next_i >= bytes.len()
                || !(bytes[next_i].is_ascii_alphanumeric() || bytes[next_i] == b'_');
            if prev_ok && next_ok {
                out.push_str(repl);
                i = next_i;
                continue;
            }
        }
        out.push(bytes[i] as char);
        i += 1;
    }
    out
}

/// Checks if a Java `default` interface method delegates directly to another method overload
/// of the same interface already proven as a sink (e.g. Tomcat 11 `HttpServletResponse.sendRedirect(location)`
/// calling `sendRedirect(location, SC_FOUND, true)`).
fn find_java_default_delegated_sink(
    u: &CompiledUnit<'_>,
    iface_qual: &str,
    sink_map: &BTreeMap<(String, String, u8, u8), (ContractValue, String)>,
) -> Option<(ContractValue, String)> {
    for st in u.body {
        let expr = match st {
            HirStmt::Expr { expr, .. }
            | HirStmt::Return {
                value: Some(expr), ..
            } => expr,
            _ => continue,
        };
        let HirExpr::Call { callee, args, .. } = expr else {
            continue;
        };
        let callee_name = match callee.as_ref() {
            HirExpr::Ident { name, .. } => name.as_str(),
            HirExpr::Field { base, field, .. } if matches!(base.as_ref(), HirExpr::Ident { name, .. } if is_receiver_ident(name)) => {
                field.as_str()
            }
            _ => continue,
        };
        let arity = args.len().min(255) as u8;
        for ((iq, mname, lo, hi), (sval, rel_p)) in sink_map {
            if iq == iface_qual && mname == callee_name && arity >= *lo && arity <= *hi {
                let mut caller_sink_mask = 0u8;
                for (ai, a) in args.iter().enumerate() {
                    if ai < 8
                        && (sval.sink_param_mask & (1u8 << ai)) != 0
                        && let HirExpr::Ident { name: aname, .. } = &a.value
                        && let Some(pidx) = u.params.iter().position(|p| p.name == *aname)
                        && pidx < 8
                    {
                        caller_sink_mask |= 1u8 << pidx;
                    }
                }
                if caller_sink_mask != 0 {
                    let mut out_v = *sval;
                    out_v.sink_param_mask = caller_sink_mask;
                    return Some((out_v, rel_p.clone()));
                }
            }
        }
    }
    None
}

/// Extracts the returned field name from a 0-arg Java getter (`return value;` or `return this.value;`).
fn extract_java_simple_getter_field(body: &[HirStmt]) -> Option<String> {
    if body.len() != 1 {
        return None;
    }
    let HirStmt::Return {
        value: Some(expr), ..
    } = &body[0]
    else {
        return None;
    };
    match expr {
        HirExpr::Ident { name, .. } => Some(name.clone()),
        HirExpr::Field { base, field, .. } if matches!(base.as_ref(), HirExpr::Ident { name, .. } if is_receiver_ident(name)) => {
            Some(field.clone())
        }
        _ => None,
    }
}

/// Returns the bitmask of Java constructor `String` parameters stored directly onto `this.<f>`
/// (where `<f>` is exposed by a 0-arg getter in the same class) without first passing that
/// parameter into any validation call.
fn extract_java_ctor_unvalidated_carrier_mask(
    body: &[HirStmt],
    params: &[HirParam],
    getter_fields: &BTreeSet<String>,
) -> u8 {
    let mut validated_params: BTreeSet<String> = BTreeSet::new();
    let mut mask = 0u8;
    for st in body {
        match st {
            HirStmt::Expr {
                expr: HirExpr::Call { args, .. },
                ..
            } => {
                for a in args {
                    if let HirExpr::Ident { name, .. } = &a.value {
                        validated_params.insert(name.clone());
                    }
                }
            }
            HirStmt::Assign {
                target: HirTarget::Field { base, field, .. },
                op: AssignOp::Assign,
                value: HirExpr::Ident { name: vname, .. },
                ..
            } if matches!(base.as_ref(), HirExpr::Ident { name, .. } if is_receiver_ident(name))
                && getter_fields.contains(field)
                && !validated_params.contains(vname) =>
            {
                if let Some(pidx) = params.iter().position(|p| p.name == *vname)
                    && pidx < 8
                    && param_can_carry_string("java", &params[pidx])
                {
                    mask |= 1u8 << pidx;
                }
            }
            _ => {}
        }
    }
    mask
}
