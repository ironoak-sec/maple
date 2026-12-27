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
    is_shell_vector_flag,
};
use maple_core::{
    CONTRACT_KIND_CLASS_CTOR, CONTRACT_KIND_MODULE_FN, CONTRACT_KIND_TYPE_METHOD, CodeGraph,
    ContractArchive, ContractKey, ContractSymbolMeta, ContractValue, FLAG_PROVEN_PASSTHROUGH,
    FLAG_PROVEN_SANITIZER, FLAG_PROVEN_SINK, FLAG_RETURNS_ERR_TUPLE, FLAG_STRIP_SLASH, GraphFile,
    SINK_CMDI, SINK_INSECURE_COOKIE, SINK_OPEN_REDIRECT, SINK_PATH_TRAVERSAL, SINK_SSRF,
    SINK_XSS_HTML, ScanConfig, build_from_paths, collect_paths, contract_lang_id,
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
                        if !mod_matches_in_repo {
                            out.wildcard_modules.push(raw_mod.to_string());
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
    let mut cfg = ScanConfig {
        max_workers: workers,
        include_tests: false,
        ..ScanConfig::default()
    };

    for dir in dirs {
        let tree_archive = compile_single_directory(dir, &cfg, Some(&combined))?;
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
    Ok(compile_graph(
        &graph,
        prior,
        go_mod_path.as_deref(),
        npm_pkg_name.as_deref(),
        &tree_label,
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

    // Step 3: 6-pass bottom-up fixed-point extraction over all units + struct-field sinks + cookie secure fields.
    let mut summaries: Vec<UnitSummary> = vec![UnitSummary::default(); units.len()];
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
        {
            return other.clone();
        }
        if other.param_mask == 0
            && other.bool_param_mask == 0
            && other.obj_param_mask == 0
            && !other.coerced_iso_c_file_mode
            && other.recv_field.is_none()
        {
            return self.clone();
        }
        let stripped_chars: BTreeSet<char> = self
            .stripped_chars
            .intersection(&other.stripped_chars)
            .copied()
            .collect();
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
                && u.language == "go"
                && p.ty
                    .as_deref()
                    .is_some_and(|t| t.trim_start().starts_with('*'))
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
                && (rv.effective_keep_may() != CharSet::ALL || rv.hops > 0)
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
        if eff_keep == CharSet::ALL {
            val.flags |= FLAG_PROVEN_PASSTHROUGH;
        } else {
            val.flags |= FLAG_PROVEN_SANITIZER;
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
            HirStmt::Block { stmts: inner, .. }
            | HirStmt::Loop { body: inner, .. }
            | HirStmt::ScopedResource { body: inner, .. }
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
        res.transformed = true;
        return res;
    }

    // 5. Chained 2-arg single-char literal replacement (`s.replace("<", "&lt;")` / `s.replace('+', ' ')`).
    //    If `old_ch` is an injection metacharacter and `new_s` still contains `old_ch` (e.g. `'` -> `\'`
    //    or `'` -> `'"'"'` in `shlex.quote`), do NOT mark it as a passthrough — treat as opaque!
    if let Some(ref rv) = recv_val
        && rv.param_mask != 0
        && arg_vals.len() == 2
        && let (Some(old_s), Some(new_s)) = (&arg_vals[0].const_str, &arg_vals[1].const_str)
        && old_s.chars().count() == 1
        && old_s != new_s
    {
        let old_ch = old_s.chars().next().unwrap_or('\0');
        let is_quote_or_esc_metachar = matches!(
            old_ch,
            '\'' | '"' | '<' | '>' | ';' | '|' | '$' | '`' | '/' | '\\'
        );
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
    let (
        callee_val_opt,
        callee_outbuf_opt,
        callee_rxsub_opt,
        callee_obj_ret_mask,
        callee_obj_ssrf_mask,
    ) = lookup_callee_summary_full(ctx, recv_expr, fn_name, arg_vals.len());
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

    // 8. Single-arg pure type-conversion or opaque-encoder preservation inside a library function
    //    when passed directly into a same-statement RFC 9110 `Location` header
    //    (e.g. `str(url)` in Starlette, `encodeUrl(url)` in Express `res.location` — ONLY preserves
    //    param_mask with `transformed = false` so it NEVER invents a return contract on its own,
    //    while allowing `this.set('Location', encodeUrl(url))` to prove the `Location` sink!).
    if arg_vals.len() == 1
        && (arg_vals[0].param_mask != 0 || arg_vals[0].recv_field.is_some())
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
    for &(old_s, new_s) in pairs {
        if old_s.is_empty() {
            return None;
        }
        if old_s.chars().count() == 1
            && old_s != new_s
            && let Some(c) = old_s.chars().next()
        {
            old_chars.insert(c);
        }
        for nc in new_s.chars() {
            new_chars.insert(nc);
            gen_may = gen_may.union(CharSet::from_char(nc));
        }
    }
    if old_chars.is_empty() {
        return None;
    }
    let stripped: BTreeSet<char> = old_chars.difference(&new_chars).copied().collect();
    let removed_cs = sound_stripped_charset(&stripped);
    if removed_cs == CharSet::EMPTY {
        return None;
    }
    Some(ReplacerEndo {
        keep_may: CharSet::ALL.difference(removed_cs),
        gen_may,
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
