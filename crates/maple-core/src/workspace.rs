//! Ironoak-powered workspace loader for Maple v4 (`DE-WPDS`).
//!
//! Combines Ironoak's pure-assembly CST parsers, `ironoak-hir`, `ironoak-ir::WorkspaceIr`,
//! and the in-repo C/C++ header table (`Gamma_H`) with zero third-party dependencies.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use ironoak::{Language, Limits, ParallelConfig, parse_polyglot_map};
use ironoak_hir::{HirClass, HirFile, HirFn, lower_to_hir};
use ironoak_ir::{FileId, FileIr, WorkspaceIr, lower_tree};

use crate::{contracts::ContractArchive, headers::HeaderTable, preproc};

/// Default directory basenames skipped during recursive repository walks.
pub const DEFAULT_SKIP_DIRS: &[&str] = &[
    ".git",
    "target",
    "node_modules",
    ".venv",
    "venv",
    "__pycache__",
    "dist",
    "build",
    ".next",
    "vendor",
];

/// Configuration for loading and scanning a repository.
#[derive(Clone, Debug)]
pub struct ScanConfig {
    pub max_file_bytes: usize,
    pub max_workers: usize,
    pub include_tests: bool,
    pub strict_oom: bool,
    /// User-supplied directory basenames or relative directory prefixes to exclude
    /// (e.g. `"fixtures"`, `"scripts/WatchProbe"`, `"MyApp.IntegrationTests"`).
    pub exclude_dirs: Vec<String>,
    /// User-supplied path/file exclusion patterns supporting `*` wildcards, path prefixes,
    /// or basenames (e.g. `"*.generated.cs"`, `"tools/*"`, `"mocks"`).
    pub exclude_paths: Vec<String>,
    /// When scanning a huge multi-track directory (> `chunk_threshold` files),
    /// stream directory-grouped chunks of `chunk_size` files to bound peak RSS.
    pub chunk_threshold: usize,
    pub chunk_size: usize,
    /// Optional offline-compiled `MAPC1` algebraic morphism contract archive.
    pub contracts: Option<Arc<ContractArchive>>,
}

impl Default for ScanConfig {
    fn default() -> Self {
        Self {
            max_file_bytes: 4 * 1024 * 1024,
            max_workers: 0,
            include_tests: false,
            strict_oom: false,
            exclude_dirs: Vec::new(),
            exclude_paths: Vec::new(),
            chunk_threshold: 4_000,
            chunk_size: 1_500,
            contracts: None,
        }
    }
}

/// Parsed and HIR-lowered representation of one source file (or inline HTML `<script>`).
#[derive(Clone, Debug)]
pub struct GraphFile {
    pub file_id: usize,
    pub path: String,
    pub language: &'static str,
    pub source: String,
    pub line_offsets: Vec<u32>,
    pub line_base: u32,
    pub pp_branches: Vec<Vec<preproc::PpConstraint>>,
    pub hir: HirFile,
}

impl GraphFile {
    /// Resolves a UTF-8 byte offset to a 1-based original-file line number in `O(log L)`.
    pub fn line_of(&self, byte_offset: u32) -> u32 {
        let local = match self.line_offsets.binary_search(&byte_offset) {
            Ok(idx) => (idx as u32) + 1,
            Err(ins) => ins.max(1) as u32,
        };
        local + self.line_base
    }

    /// Returns the source text of a 1-based original-file line number.
    pub fn line_text(&self, line_1based: u32) -> &str {
        let local = line_1based.saturating_sub(self.line_base);
        let idx = local.saturating_sub(1) as usize;
        let Some(&start) = self.line_offsets.get(idx) else {
            return "";
        };
        let end = self
            .line_offsets
            .get(idx + 1)
            .copied()
            .unwrap_or(self.source.len() as u32);
        let s = (start as usize).min(self.source.len());
        let e = (end as usize).min(self.source.len());
        self.source[s..e].trim_end_matches(['\r', '\n'])
    }

    /// Returns the active C `#ifdef/#else` constraints for a 1-based line number.
    pub fn pp_constraints(&self, line_1based: u32) -> &[preproc::PpConstraint] {
        let local = line_1based.saturating_sub(self.line_base);
        let idx = local.saturating_sub(1) as usize;
        self.pp_branches.get(idx).map(Vec::as_slice).unwrap_or(&[])
    }
}

/// Non-HIR raw source unit for Tier-1 wire-format oracles (Dockerfile, PEM keys in config).
#[derive(Clone, Debug)]
pub struct RawDoc {
    pub path: String,
    pub language: &'static str,
    pub source: String,
}

/// Whole-repository (or chunk) code graph combining Ironoak HIR, `WorkspaceIr`, and `HeaderTable`.
#[derive(Clone, Debug)]
pub struct CodeGraph {
    pub files: Vec<GraphFile>,
    pub raw_docs: Vec<RawDoc>,
    pub workspace: WorkspaceIr,
    pub headers: HeaderTable,
    fn_index: HashMap<String, Vec<(usize, usize)>>,
    class_index: HashMap<String, Vec<(usize, usize)>>,
    method_index: HashMap<String, Vec<(usize, usize, usize)>>,
}

impl CodeGraph {
    /// Looks up a top-level function in `prefer_file`, or unambiguously across the workspace.
    pub fn resolve_fn(&self, prefer_file: usize, name: &str) -> Option<(usize, &HirFn)> {
        if let Some(gf) = self.files.get(prefer_file)
            && let Some(f) = gf.hir.functions.iter().find(|f| f.name == name)
        {
            return Some((prefer_file, f));
        }
        let locs = self.fn_index.get(name)?;
        if locs.len() == 1 {
            let (fid, fidx) = locs[0];
            return self
                .files
                .get(fid)
                .and_then(|gf| gf.hir.functions.get(fidx))
                .map(|f| (fid, f));
        }
        None
    }

    /// Looks up a class by name in `prefer_file`, or unambiguously across the workspace.
    pub fn resolve_class(&self, prefer_file: usize, name: &str) -> Option<(usize, &HirClass)> {
        if let Some(gf) = self.files.get(prefer_file)
            && let Some(c) = gf.hir.classes.iter().find(|c| c.name == name)
        {
            return Some((prefer_file, c));
        }
        let locs = self.class_index.get(name)?;
        if locs.len() == 1 {
            let (fid, cidx) = locs[0];
            return self
                .files
                .get(fid)
                .and_then(|gf| gf.hir.classes.get(cidx))
                .map(|c| (fid, c));
        }
        None
    }

    /// Looks up a method by `(class_hint, method_name)` in `prefer_file`, or unambiguously across the workspace.
    pub fn resolve_method(
        &self,
        prefer_file: usize,
        class_hint: Option<&str>,
        method_name: &str,
    ) -> Option<(usize, String, &HirFn)> {
        if let Some(cls_name) = class_hint
            && let Some((fid, cls)) = self.resolve_class(prefer_file, cls_name)
            && let Some(m) = cls.methods.iter().find(|m| m.name == method_name)
        {
            return Some((fid, cls.name.clone(), m));
        }
        if let Some(gf) = self.files.get(prefer_file) {
            let mut found: Option<(usize, String, &HirFn)> = None;
            for cls in &gf.hir.classes {
                if let Some(m) = cls.methods.iter().find(|m| m.name == method_name) {
                    if found.is_some() {
                        found = None;
                        break;
                    }
                    found = Some((prefer_file, cls.name.clone(), m));
                }
            }
            if found.is_some() {
                return found;
            }
        }
        let locs = self.method_index.get(method_name)?;
        if locs.len() == 1 {
            let (fid, cidx, midx) = locs[0];
            let cls = self.files.get(fid)?.hir.classes.get(cidx)?;
            let m = cls.methods.get(midx)?;
            return Some((fid, cls.name.clone(), m));
        }
        None
    }
}

/// Detects the Ironoak language key from a file path.
pub fn detect_language(path: &Path) -> Option<&'static str> {
    let fname = path.file_name()?.to_str()?.to_ascii_lowercase();
    if fname.ends_with(".html.in") || fname.ends_with(".htm.in") {
        return Some("html");
    }
    Language::name_for_path(path)
}

/// Splits a path segment or file stem into lowercase word tokens on `.`, `_`, `-`, and
/// CamelCase boundaries (e.g. `PathExtensionsTests` -> `["path", "extensions", "tests"]`).
fn split_path_tokens(s: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    let mut cur = String::new();
    let chars: Vec<char> = s.chars().collect();
    for (idx, &ch) in chars.iter().enumerate() {
        if matches!(ch, '.' | '_' | '-' | ' ') {
            if !cur.is_empty() {
                tokens.push(std::mem::take(&mut cur));
            }
            continue;
        }
        let is_camel_split = idx > 0
            && ch.is_ascii_uppercase()
            && (chars[idx - 1].is_ascii_lowercase()
                || chars[idx - 1].is_ascii_digit()
                || (chars[idx - 1].is_ascii_uppercase()
                    && chars.get(idx + 1).is_some_and(char::is_ascii_lowercase)));
        if is_camel_split && !cur.is_empty() {
            tokens.push(std::mem::take(&mut cur));
        }
        cur.push(ch.to_ascii_lowercase());
    }
    if !cur.is_empty() {
        tokens.push(cur);
    }
    tokens
}

/// Returns `true` iff a single directory name looks like a test directory (e.g. `test`,
/// `tests`, `__tests__`, `testing`, `testdata`, `Kavita.Common.Tests`, `unit_tests`, or
/// top-level `spec`/`specs`).
fn is_test_dir_segment(seg: &str, depth: usize) -> bool {
    let trimmed = seg.trim_matches('_').to_ascii_lowercase();
    if matches!(trimmed.as_str(), "test" | "tests" | "testing" | "testdata") {
        return true;
    }
    if depth == 0 && matches!(trimmed.as_str(), "spec" | "specs") {
        return true;
    }
    let toks = split_path_tokens(seg);
    if toks.len() >= 2 {
        let first = toks.first().map(String::as_str).unwrap_or("");
        let last = toks.last().map(String::as_str).unwrap_or("");
        if matches!(first, "test" | "tests") || matches!(last, "test" | "tests" | "specs") {
            return true;
        }
    }
    false
}

/// Returns `true` iff a relative path looks like a unit/integration test file or resides
/// inside a test directory across all supported language conventions (excluded unless `include_tests`).
pub fn is_test_path(rel_path: &str) -> bool {
    let norm = rel_path.replace('\\', "/");
    let trimmed = norm.trim_matches('/');
    if trimmed.is_empty() {
        return false;
    }
    let parts: Vec<&str> = trimmed.split('/').filter(|p| !p.is_empty()).collect();
    if parts.is_empty() {
        return false;
    }
    let (dirs, file_name) = (&parts[..parts.len() - 1], parts[parts.len() - 1]);
    for (depth, dir) in dirs.iter().enumerate() {
        if is_test_dir_segment(dir, depth) {
            return true;
        }
    }

    let lower_file = file_name.to_ascii_lowercase();
    if lower_file.ends_with("_spec.rb") {
        return true;
    }
    let stem = file_name
        .rsplit_once('.')
        .map(|(s, _)| s)
        .unwrap_or(file_name);
    let stem_lo = stem.to_ascii_lowercase();
    if matches!(stem_lo.as_str(), "test" | "tests")
        || stem_lo.ends_with(".spec")
        || stem_lo.ends_with("-spec")
    {
        return true;
    }

    let toks = split_path_tokens(stem);
    if toks.len() >= 2 {
        let first = toks.first().map(String::as_str).unwrap_or("");
        let last = toks.last().map(String::as_str).unwrap_or("");
        if matches!(first, "test" | "tests") || matches!(last, "test" | "tests") {
            return true;
        }
    }
    false
}

/// Simple wildcard matcher supporting `*` (matches any sequence of characters).
fn wildcard_match(pattern: &str, text: &str) -> bool {
    let p: Vec<char> = pattern.chars().collect();
    let t: Vec<char> = text.chars().collect();
    let (mut pi, mut ti) = (0usize, 0usize);
    let (mut star_p, mut star_t) = (None, 0usize);
    while ti < t.len() {
        if pi < p.len() && p[pi] == t[ti] {
            pi += 1;
            ti += 1;
        } else if pi < p.len() && p[pi] == '*' {
            star_p = Some(pi);
            pi += 1;
            star_t = ti;
        } else if let Some(sp) = star_p {
            pi = sp + 1;
            star_t += 1;
            ti = star_t;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == '*' {
        pi += 1;
    }
    pi == p.len()
}

fn normalize_excl(raw: &str) -> String {
    raw.trim()
        .replace('\\', "/")
        .trim_start_matches("./")
        .trim_matches('/')
        .to_string()
}

/// Returns `true` iff a directory (`rel_dir` relative to scan root, basename `dir_name`)
/// matches any user-configured `--exclude-dir` or `--exclude` rule.
pub fn is_excluded_dir(rel_dir: &str, dir_name: &str, cfg: &ScanConfig) -> bool {
    let rel = normalize_excl(rel_dir);
    for raw in &cfg.exclude_dirs {
        let pat = normalize_excl(raw);
        if pat.is_empty() {
            continue;
        }
        if pat.contains('*') {
            if wildcard_match(&pat, dir_name) || wildcard_match(&pat, &rel) {
                return true;
            }
        } else if pat.contains('/') {
            if rel == pat || rel.starts_with(&format!("{pat}/")) {
                return true;
            }
        } else if dir_name == pat || rel == pat {
            return true;
        }
    }
    for raw in &cfg.exclude_paths {
        let pat = normalize_excl(raw);
        if pat.is_empty() {
            continue;
        }
        if pat.contains('*') {
            if wildcard_match(&pat, dir_name) || wildcard_match(&pat, &rel) {
                return true;
            }
        } else if pat.contains('/') {
            if rel == pat || rel.starts_with(&format!("{pat}/")) {
                return true;
            }
        } else if dir_name == pat || rel == pat {
            return true;
        }
    }
    false
}

/// Returns `true` iff a relative file path matches any user-configured `--exclude-dir`
/// or `--exclude` rule.
pub fn is_excluded_path(rel_path: &str, cfg: &ScanConfig) -> bool {
    if cfg.exclude_dirs.is_empty() && cfg.exclude_paths.is_empty() {
        return false;
    }
    let rel = normalize_excl(rel_path);
    let parts: Vec<&str> = rel.split('/').filter(|p| !p.is_empty()).collect();
    if parts.is_empty() {
        return false;
    }
    let file_name = parts[parts.len() - 1];
    let dirs = &parts[..parts.len() - 1];
    let mut prefix = String::new();
    for dir in dirs {
        if !prefix.is_empty() {
            prefix.push('/');
        }
        prefix.push_str(dir);
        if is_excluded_dir(&prefix, dir, cfg) {
            return true;
        }
    }
    for raw in &cfg.exclude_paths {
        let pat = normalize_excl(raw);
        if pat.is_empty() {
            continue;
        }
        if pat.contains('*') {
            if wildcard_match(&pat, &rel) || wildcard_match(&pat, file_name) {
                return true;
            }
        } else if pat.contains('/') {
            if rel == pat || rel.starts_with(&format!("{pat}/")) {
                return true;
            }
        } else if file_name == pat || rel == pat {
            return true;
        }
    }
    false
}

/// Collects all supported file paths under `root`, grouped by parent directory for chunked streaming.
pub fn collect_paths(
    root: &Path,
    cfg: &ScanConfig,
) -> Result<Vec<(String, &'static str, PathBuf)>, String> {
    let mut out = Vec::new();
    if root.is_file() {
        if let Some(lang) = detect_language(root) {
            let meta = fs::metadata(root).map_err(|e| format!("{}: {e}", root.display()))?;
            if (meta.len() as usize) <= cfg.max_file_bytes {
                let label = root
                    .file_name()
                    .map(|n| n.to_string_lossy().into_owned())
                    .unwrap_or_else(|| root.to_string_lossy().into_owned());
                out.push((label, lang, root.to_path_buf()));
            }
        }
        return Ok(out);
    }

    let skip: HashSet<&str> = DEFAULT_SKIP_DIRS.iter().copied().collect();
    let mut stack: Vec<PathBuf> = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let rd = fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|x| x.path())).collect();
        entries.sort();
        for p in entries {
            if p.is_symlink() {
                continue;
            }
            if p.is_dir() {
                if let Some(name) = p.file_name().and_then(|n| n.to_str()) {
                    if skip.contains(name) {
                        continue;
                    }
                    let rel_dir = p
                        .strip_prefix(root)
                        .unwrap_or(&p)
                        .to_string_lossy()
                        .replace('\\', "/");
                    if is_excluded_dir(&rel_dir, name, cfg) {
                        continue;
                    }
                    let depth = rel_dir.matches('/').count();
                    if !cfg.include_tests && is_test_dir_segment(name, depth) {
                        continue;
                    }
                }
                stack.push(p);
            } else if p.is_file()
                && let Some(lang) = detect_language(&p)
                && let Ok(meta) = fs::metadata(&p)
                && (meta.len() as usize) <= cfg.max_file_bytes
            {
                let rel = p
                    .strip_prefix(root)
                    .unwrap_or(&p)
                    .to_string_lossy()
                    .replace('\\', "/");
                if is_excluded_path(&rel, cfg) {
                    continue;
                }
                if !cfg.include_tests && is_test_path(&rel) {
                    continue;
                }
                out.push((rel, lang, p));
            }
        }
    }
    Ok(out)
}

type PathEntry = (String, &'static str, PathBuf);
type LeafDirMap = BTreeMap<String, Vec<PathEntry>>;

/// Groups collected paths into filesystem-tree-coherent chunks of approximately `chunk_size` files.
/// Sibling directories sharing a parent directory (e.g. `pkg/helpers` + `pkg/testcode`) are packed
/// atomically into the same chunk whenever their combined size fits within `chunk_size`, preserving
/// cross-directory class/method resolution across sibling packages.
pub fn chunk_paths(paths: Vec<PathEntry>, chunk_size: usize) -> Vec<Vec<PathEntry>> {
    let mut by_parent: BTreeMap<String, LeafDirMap> = BTreeMap::new();
    for item in paths {
        let dir = item
            .0
            .rsplit_once('/')
            .map(|(d, _)| d.to_string())
            .unwrap_or_default();
        let parent = dir
            .rsplit_once('/')
            .map(|(p, _)| p.to_string())
            .unwrap_or_else(|| dir.clone());
        by_parent
            .entry(parent)
            .or_default()
            .entry(dir)
            .or_default()
            .push(item);
    }

    let cap = chunk_size.max(64);
    let mut chunks = Vec::new();
    let mut current = Vec::new();
    for (_parent, leaf_dirs) in by_parent {
        let parent_total: usize = leaf_dirs.values().map(Vec::len).sum();
        let has_large_leaf = leaf_dirs.values().any(|g| g.len() > cap);
        if parent_total <= cap || (has_large_leaf && parent_total <= cap * 2) {
            if !current.is_empty() && current.len() + parent_total > cap {
                chunks.push(std::mem::take(&mut current));
            }
            for (_dir, group) in leaf_dirs {
                current.extend(group);
            }
            if current.len() >= cap {
                chunks.push(std::mem::take(&mut current));
            }
            continue;
        }
        for (_dir, mut group) in leaf_dirs {
            if group.len() >= cap {
                if !current.is_empty() {
                    chunks.push(std::mem::take(&mut current));
                }
                while group.len() > cap {
                    let tail = group.split_off(cap);
                    chunks.push(group);
                    group = tail;
                }
                if !group.is_empty() {
                    chunks.push(group);
                }
                continue;
            }
            if !current.is_empty() && current.len() + group.len() > cap {
                chunks.push(std::mem::take(&mut current));
            }
            current.extend(group);
        }
    }
    if !current.is_empty() {
        chunks.push(current);
    }
    chunks
}

/// Loads raw source strings for a batch of paths and builds a [`CodeGraph`].
pub fn build_from_paths(paths: &[(String, &'static str, PathBuf)], cfg: &ScanConfig) -> CodeGraph {
    let mut inputs = Vec::with_capacity(paths.len());
    for (rel, lang, p) in paths {
        if let Ok(src) = fs::read_to_string(p) {
            inputs.push((rel.clone(), *lang, src));
        }
    }
    build_from_memory(inputs, cfg)
}

/// Builds a [`CodeGraph`] directly from a path on disk.
pub fn build_from_path(root: &Path, cfg: &ScanConfig) -> Result<CodeGraph, String> {
    let paths = collect_paths(root, cfg)?;
    Ok(build_from_paths(&paths, cfg))
}

/// Builds a [`CodeGraph`] from in-memory `(path, language, source)` triples.
pub fn build_from_memory(
    inputs: Vec<(String, &'static str, String)>,
    cfg: &ScanConfig,
) -> CodeGraph {
    if inputs.is_empty() {
        return CodeGraph {
            files: Vec::new(),
            raw_docs: Vec::new(),
            workspace: WorkspaceIr::default(),
            headers: HeaderTable::default(),
            fn_index: HashMap::new(),
            class_index: HashMap::new(),
            method_index: HashMap::new(),
        };
    }

    let headers = HeaderTable::build(&inputs);

    let mut prepared: Vec<(String, &'static str, String, u32, Language<'static>)> =
        Vec::with_capacity(inputs.len());
    let mut raw_docs: Vec<RawDoc> = Vec::new();

    for (path, mut lang_name, src) in inputs {
        if lang_name == "php" && !src.contains("<?") {
            lang_name = "php_only";
        }
        if lang_name == "html" {
            for (script_src, line_base) in extract_html_scripts(&src) {
                if let Some(js_lang) = Language::by_name("javascript") {
                    prepared.push((path.clone(), "javascript", script_src, line_base, js_lang));
                }
            }
            raw_docs.push(RawDoc {
                path,
                language: lang_name,
                source: src,
            });
            continue;
        }
        if !is_procedural_hir_lang(lang_name) {
            raw_docs.push(RawDoc {
                path,
                language: lang_name,
                source: src,
            });
            continue;
        }
        if let Some(lang) = Language::by_name(lang_name) {
            prepared.push((path, lang_name, src, 0, lang));
        }
    }

    if prepared.is_empty() {
        return CodeGraph {
            files: Vec::new(),
            raw_docs,
            workspace: WorkspaceIr::default(),
            headers,
            fn_index: HashMap::new(),
            class_index: HashMap::new(),
            method_index: HashMap::new(),
        };
    }

    // Partition oversized outlier files (> 256 KiB, e.g. multi-MB generated tables) from normal
    // source files so `Limits::for_source_len(max_len)` does not multiply a 400 MB parser arena
    // across every worker thread when 99.9% of files are tiny.
    const LARGE_FILE_SPLIT_BYTES: usize = 256 * 1024;
    let lower_one = |orig_idx: usize, tree_res: Result<ironoak::Tree, ironoak::Error>| {
        let (ref path, lang_name, ref src, _, _) = prepared[orig_idx];
        match tree_res {
            Ok(tree) => {
                let mut hir = lower_to_hir(lang_name, &tree, src);
                if lang_name == "c"
                    && hir.functions.is_empty()
                    && let Some(recovered) = recover_c_hir(src)
                {
                    hir = recovered;
                } else if lang_name == "cpp"
                    && hir.functions.is_empty()
                    && hir.classes.is_empty()
                    && let Some(recovered) = recover_cpp_namespace_hir(src)
                {
                    hir = recovered;
                }
                let ir = lower_tree(FileId(orig_idx as u32), path.clone(), lang_name, &tree);
                (hir, ir)
            }
            Err(_) => (
                HirFile::new(lang_name),
                FileIr {
                    file: FileId(orig_idx as u32),
                    path: path.clone(),
                    language: lang_name,
                    byte_len: src.len(),
                    parse_errors: 1,
                    scopes: Vec::new(),
                    symbols: Vec::new(),
                    imports: Vec::new(),
                    calls: Vec::new(),
                    bindings: Vec::new(),
                    strings: Vec::new(),
                    cfgs: Vec::new(),
                },
            ),
        }
    };

    let mut normal_indices: Vec<usize> = Vec::with_capacity(prepared.len());
    let mut large_indices: Vec<usize> = Vec::new();
    let mut normal_max_len = 0usize;
    for (idx, (_, _, src, _, _)) in prepared.iter().enumerate() {
        if src.len() > LARGE_FILE_SPLIT_BYTES {
            large_indices.push(idx);
        } else {
            normal_max_len = normal_max_len.max(src.len());
            normal_indices.push(idx);
        }
    }

    let mut lowered_slots: Vec<Option<(HirFile, FileIr)>> =
        (0..prepared.len()).map(|_| None).collect();

    if !normal_indices.is_empty() {
        let normal_inputs: Vec<(Language<'static>, &str)> = normal_indices
            .iter()
            .map(|&idx| (prepared[idx].4, prepared[idx].2.as_str()))
            .collect();
        let pcfg = ParallelConfig {
            max_workers: cfg.max_workers,
            limits: Limits::for_source_len(normal_max_len),
            ..ParallelConfig::default()
        };
        let normal_out = parse_polyglot_map(&normal_inputs, pcfg, |local_idx, tree_res| {
            lower_one(normal_indices[local_idx], tree_res)
        });
        for (orig_idx, item) in normal_indices.into_iter().zip(normal_out) {
            lowered_slots[orig_idx] = Some(item);
        }
    }

    for orig_idx in large_indices {
        let (_, _, ref src, _, lang) = prepared[orig_idx];
        let mut parser = ironoak::Parser::with_limits(lang, Limits::for_source_len(src.len()));
        let tree_res = parser.parse(src);
        lowered_slots[orig_idx] = Some(lower_one(orig_idx, tree_res));
    }

    let lowered: Vec<(HirFile, FileIr)> = lowered_slots
        .into_iter()
        .map(|slot| slot.expect("every prepared file lowered"))
        .collect();

    let mut files = Vec::with_capacity(prepared.len());
    let mut ir_files = Vec::with_capacity(prepared.len());
    let mut fn_index: HashMap<String, Vec<(usize, usize)>> = HashMap::new();
    let mut class_index: HashMap<String, Vec<(usize, usize)>> = HashMap::new();
    let mut method_index: HashMap<String, Vec<(usize, usize, usize)>> = HashMap::new();

    for (file_id, ((path, language, source, line_base, _), (hir, ir))) in
        prepared.into_iter().zip(lowered).enumerate()
    {
        for (fidx, f) in hir.functions.iter().enumerate() {
            if !f.name.is_empty() {
                fn_index
                    .entry(f.name.clone())
                    .or_default()
                    .push((file_id, fidx));
            }
        }
        for (cidx, c) in hir.classes.iter().enumerate() {
            if !c.name.is_empty() {
                class_index
                    .entry(c.name.clone())
                    .or_default()
                    .push((file_id, cidx));
            }
            for (midx, m) in c.methods.iter().enumerate() {
                if !m.name.is_empty() {
                    method_index
                        .entry(m.name.clone())
                        .or_default()
                        .push((file_id, cidx, midx));
                }
            }
        }
        let line_offsets = compute_line_offsets(&source);
        let pp_branches = preproc::compute_pp_branches(language, &source);
        files.push(GraphFile {
            file_id,
            path,
            language,
            source,
            line_offsets,
            line_base,
            pp_branches,
            hir,
        });
        ir_files.push(ir);
    }

    let workspace = WorkspaceIr::new(ir_files);

    CodeGraph {
        files,
        raw_docs,
        workspace,
        headers,
        fn_index,
        class_index,
        method_index,
    }
}

fn is_procedural_hir_lang(lang: &str) -> bool {
    matches!(
        lang,
        "python"
            | "c"
            | "cpp"
            | "javascript"
            | "typescript"
            | "java"
            | "go"
            | "rust"
            | "ruby"
            | "php"
            | "php_only"
            | "csharp"
            | "kotlin"
            | "swift"
    )
}

fn extract_html_scripts(html: &str) -> Vec<(String, u32)> {
    let lower = html.to_ascii_lowercase();
    let mut out = Vec::new();
    let mut pos = 0usize;
    while let Some(rel_open) = lower[pos..].find("<script") {
        let open_start = pos + rel_open;
        let Some(rel_gt) = lower[open_start..].find('>') else {
            break;
        };
        let tag_header = &lower[open_start..open_start + rel_gt];
        let body_start = open_start + rel_gt + 1;
        let Some(rel_close) = lower[body_start..].find("</script") else {
            break;
        };
        let body_end = body_start + rel_close;
        if !tag_header.contains("src=") {
            let body = &html[body_start..body_end];
            if !body.trim().is_empty() {
                let line_base = html[..body_start].bytes().filter(|&b| b == b'\n').count() as u32;
                out.push((body.to_string(), line_base));
            }
        }
        pos = body_end + 9;
    }
    out
}

fn compute_line_offsets(src: &str) -> Vec<u32> {
    let mut out = vec![0u32];
    for (i, b) in src.bytes().enumerate() {
        if b == b'\n' && i + 1 < src.len() {
            out.push((i + 1) as u32);
        }
    }
    out
}

/// Byte-offset-preserving ISO C top-level declaration recovery when an exotic file-scope construct
/// (e.g. function returning pointer-to-array `T (*fn(...))[N]` or C23-keyword `typedef enum { ... = ... } ...;`)
/// triggers CST error recovery and drops all functions in the file. Preserves exact byte offsets and line numbers.
fn recover_c_hir(src: &str) -> Option<HirFile> {
    let lang = Language::by_name("c")?;
    let bytes = src.as_bytes();
    let mut masked = bytes.to_vec();
    let mut changed = false;

    // Walk top-level C items at brace depth 0, skipping comments, strings, chars, and `#` preprocessor lines.
    let n = bytes.len();
    let mut i = 0usize;
    let mut depth = 0i32;
    let mut in_line_c = false;
    let mut in_block_c = false;
    let mut in_str = false;
    let mut in_chr = false;
    let mut esc = false;
    let mut item_start = 0usize;
    let mut item_has_brace = false;
    let mut item_has_eq_in_brace = false;

    while i < n {
        let b = bytes[i];
        if in_line_c {
            if b == b'\n' {
                in_line_c = false;
            }
            i += 1;
            continue;
        }
        if in_block_c {
            if b == b'*' && i + 1 < n && bytes[i + 1] == b'/' {
                in_block_c = false;
                i += 2;
                continue;
            }
            i += 1;
            continue;
        }
        if in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if in_chr {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == b'\'' {
                in_chr = false;
            }
            i += 1;
            continue;
        }
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'/' {
            in_line_c = true;
            i += 2;
            continue;
        }
        if b == b'/' && i + 1 < n && bytes[i + 1] == b'*' {
            in_block_c = true;
            i += 2;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        if b == b'\'' {
            in_chr = true;
            i += 1;
            continue;
        }
        if depth == 0 && b == b'#' {
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
            item_start = (i + 1).min(n);
            item_has_brace = false;
            item_has_eq_in_brace = false;
            continue;
        }
        if b == b'{' {
            if depth == 0 {
                // Check if header `[item_start..i]` contains pointer-to-array function syntax `(*ident(...))[...]`.
                let hdr = &bytes[item_start..i];
                if let Some(sp) = hdr.windows(2).position(|w| w[0] == b'(' && w[1] == b'*')
                    && let Some(rb) = hdr[sp + 2..]
                        .windows(2)
                        .rposition(|w| w[0] == b')' && w[1] == b'[')
                    && let Some(close_br) = hdr[sp + 2 + rb + 2..].iter().position(|&c| c == b']')
                {
                    let abs_lp = item_start + sp;
                    let abs_rp = item_start + sp + 2 + rb;
                    let abs_end = abs_rp + 2 + close_br;
                    masked[abs_lp] = b' ';
                    for slot in &mut masked[abs_rp..=abs_end] {
                        if *slot != b'\n' && *slot != b'\r' {
                            *slot = b' ';
                        }
                    }
                    changed = true;
                }
            }
            depth += 1;
            item_has_brace = true;
        } else if b == b'}' {
            depth = (depth - 1).max(0);
            if depth == 0 {
                // Check whether this top-level `{...}` is followed by a function body end or a `;`-terminated decl.
                let mut k = i + 1;
                while k < n && matches!(bytes[k], b' ' | b'\t' | b'\r' | b'\n') {
                    k += 1;
                }
                let is_decl_tail = k < n
                    && (bytes[k] == b';'
                        || bytes[k].is_ascii_alphabetic()
                        || bytes[k] == b'_'
                        || bytes[k] == b'*');
                if !is_decl_tail {
                    // End of a top-level function definition.
                    // If its body contains an abstract pointer-to-array cast `(*)[...]`, normalize that cast.
                    let mut p = item_start;
                    while p + 4 <= i {
                        if masked[p] == b'('
                            && masked[p + 1] == b'*'
                            && masked[p + 2] == b')'
                            && masked[p + 3] == b'['
                            && let Some(cb) = masked[p + 4..=i].iter().position(|&c| c == b']')
                        {
                            for slot in &mut masked[p..=p + 4 + cb] {
                                if *slot != b'\n' && *slot != b'\r' {
                                    *slot = b' ';
                                }
                            }
                            masked[p] = b'*';
                            changed = true;
                            p += 5 + cb;
                            continue;
                        }
                        p += 1;
                    }
                    item_start = i + 1;
                    item_has_brace = false;
                    item_has_eq_in_brace = false;
                }
            }
        } else if b == b'=' && depth > 0 {
            item_has_eq_in_brace = true;
        } else if b == b';' && depth == 0 {
            if item_has_brace {
                if item_has_eq_in_brace {
                    // Top-level `;`-terminated declaration with `{ ... = ... }` (e.g. `typedef enum { true=1, false=0 } bool;`).
                    for slot in &mut masked[item_start..=i] {
                        if *slot != b'\n' && *slot != b'\r' {
                            *slot = b' ';
                        }
                    }
                    changed = true;
                } else {
                    // Top-level struct/union typedef containing macro-sized array fields (`int arr[MAX];`):
                    // replace `[IDENT]` with `[1  ]` preserving exact byte length so the C parser keeps all functions.
                    let mut p = item_start;
                    while p + 2 <= i {
                        if masked[p] == b'[' {
                            let mut q = p + 1;
                            while q < i && matches!(masked[q], b' ' | b'\t') {
                                q += 1;
                            }
                            if q < i && (masked[q].is_ascii_alphabetic() || masked[q] == b'_') {
                                let id_start = q;
                                while q < i
                                    && (masked[q].is_ascii_alphanumeric() || masked[q] == b'_')
                                {
                                    q += 1;
                                }
                                let id_end = q;
                                while q < i && matches!(masked[q], b' ' | b'\t') {
                                    q += 1;
                                }
                                if q < i && masked[q] == b']' && id_end > id_start {
                                    masked[id_start] = b'1';
                                    for slot in &mut masked[id_start + 1..id_end] {
                                        *slot = b' ';
                                    }
                                    changed = true;
                                    p = q + 1;
                                    continue;
                                }
                            }
                        }
                        p += 1;
                    }
                }
            } else {
                // Top-level `;`-terminated global pointer-to-pointer or function-pointer declaration
                // (e.g. `T * (*fptr_gbl)(T *);`, `long ** gbl;`): mask preserving newlines when file parsed 0 fns.
                let decl = &bytes[item_start..=i];
                let has_problem_ptr = decl
                    .windows(2)
                    .any(|w| (w[0] == b'(' && w[1] == b'*') || (w[0] == b'*' && w[1] == b'*'));
                if has_problem_ptr {
                    for slot in &mut masked[item_start..=i] {
                        if *slot != b'\n' && *slot != b'\r' {
                            *slot = b' ';
                        }
                    }
                    changed = true;
                }
            }
            item_start = i + 1;
            item_has_brace = false;
            item_has_eq_in_brace = false;
        }
        i += 1;
    }

    if !changed {
        return None;
    }
    let masked_str = String::from_utf8(masked).ok()?;
    let mut parser = ironoak::Parser::with_limits(lang, Limits::for_source_len(masked_str.len()));
    let tree2 = parser.parse(&masked_str).ok()?;
    let hir2 = lower_to_hir("c", &tree2, &masked_str);
    (!hir2.functions.is_empty()).then_some(hir2)
}

/// Byte-offset-preserving ISO C++ namespace/static-pointer recovery when uninitialized `static T * g;`
/// declarations inside a `namespace <id> { ... }` block trigger CST error recovery and drop all
/// enclosed functions. Replaces ONLY the `static` storage qualifier (and namespace wrapper if needed)
/// with ASCII spaces so every byte offset and 1-based line number remains exact.
fn recover_cpp_namespace_hir(src: &str) -> Option<HirFile> {
    let lang = Language::by_name("cpp")?;
    let bytes = src.as_bytes();
    // Pass 1: rewrite uninitialized file/namespace-scope `static T * var;` (removing 7-byte `static `
    // and appending 7-byte ` = NULL` right before `;`) so byte length and every line/offset stay 100% exact!
    let mut masked_static = bytes.to_vec();
    let mut stripped_static = false;
    let mut offset = 0usize;
    while offset < bytes.len() {
        let line_end = bytes[offset..]
            .iter()
            .position(|&b| b == b'\n')
            .map(|p| offset + p)
            .unwrap_or(bytes.len());
        let line = std::str::from_utf8(&bytes[offset..line_end]).unwrap_or("");
        let trimmed = line.trim();
        let first_tok = trimmed.split_whitespace().next().unwrap_or("");
        if crate::axioms::is_c_static_or_extern_kw(first_tok)
            && first_tok.len() == 6
            && trimmed.ends_with(';')
            && trimmed.contains('*')
            && !trimmed.contains('(')
            && !trimmed.contains('{')
            && !trimmed.contains('=')
            && let Some(kw_pos) = line.find(first_tok)
            && line.as_bytes().get(kw_pos + 6) == Some(&b' ')
            && let Some(semi_pos) = line.rfind(';')
            && semi_pos > kw_pos + 7
        {
            let middle = &bytes[offset + kw_pos + 7..offset + semi_pos];
            let mut repl = Vec::with_capacity(semi_pos - kw_pos + 1);
            repl.extend_from_slice(middle);
            repl.extend_from_slice(b" = 0   ;");
            if repl.len() == semi_pos - kw_pos + 1 {
                masked_static[offset + kw_pos..=offset + semi_pos].copy_from_slice(&repl);
                stripped_static = true;
            }
        }
        offset = (line_end + 1).min(bytes.len());
    }
    if stripped_static && let Ok(ms) = String::from_utf8(masked_static.clone()) {
        let mut parser = ironoak::Parser::with_limits(lang, Limits::for_source_len(ms.len()));
        if let Ok(tree2) = parser.parse(&ms) {
            let hir2 = lower_to_hir("cpp", &tree2, &ms);
            if !hir2.functions.is_empty() || !hir2.classes.is_empty() {
                return Some(hir2);
            }
        }
    }
    // Pass 2: also unwrap top-level `<9-char-kw> <Ident> { ... }` namespace wrapper on the static-cleaned buffer.
    let mut masked = masked_static;
    offset = 0usize;
    let mut unwrapped_any = false;
    while offset < bytes.len() {
        let line_end = bytes[offset..]
            .iter()
            .position(|&b| b == b'\n')
            .map(|p| offset + p)
            .unwrap_or(bytes.len());
        let line = std::str::from_utf8(&bytes[offset..line_end]).unwrap_or("");
        let trimmed = line.trim();
        let parts: Vec<&str> = trimmed.split_whitespace().collect();
        let is_ns_hdr = (parts.len() == 2 || (parts.len() == 3 && parts[2] == "{"))
            && parts[0].len() == 9
            && parts[0].bytes().all(|b| b.is_ascii_lowercase())
            && parts[1]
                .bytes()
                .next()
                .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
            && parts[1]
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_');
        if is_ns_hdr {
            let mut search_pos = if parts.len() == 3 {
                offset + line.find('{').unwrap_or(line.len())
            } else {
                line_end
            };
            while search_pos < bytes.len()
                && matches!(bytes[search_pos], b' ' | b'\t' | b'\r' | b'\n')
            {
                search_pos += 1;
            }
            if search_pos < bytes.len() && bytes[search_pos] == b'{' {
                let mut depth = 0i32;
                let mut close_pos = None;
                let mut i = search_pos;
                let mut in_line_c = false;
                let mut in_block_c = false;
                let mut in_str = false;
                let mut esc = false;
                while i < bytes.len() {
                    let b = bytes[i];
                    if in_line_c {
                        if b == b'\n' {
                            in_line_c = false;
                        }
                        i += 1;
                        continue;
                    }
                    if in_block_c {
                        if b == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                            in_block_c = false;
                            i += 2;
                            continue;
                        }
                        i += 1;
                        continue;
                    }
                    if in_str {
                        if esc {
                            esc = false;
                        } else if b == b'\\' {
                            esc = true;
                        } else if b == b'"' {
                            in_str = false;
                        }
                        i += 1;
                        continue;
                    }
                    if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                        in_line_c = true;
                        i += 2;
                        continue;
                    }
                    if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                        in_block_c = true;
                        i += 2;
                        continue;
                    }
                    if b == b'"' {
                        in_str = true;
                        i += 1;
                        continue;
                    }
                    if b == b'{' {
                        depth += 1;
                    } else if b == b'}' {
                        depth -= 1;
                        if depth == 0 {
                            close_pos = Some(i);
                            break;
                        }
                    }
                    i += 1;
                }
                if let Some(cp) = close_pos {
                    for slot in &mut masked[offset..=search_pos] {
                        if *slot != b'\n' && *slot != b'\r' {
                            *slot = b' ';
                        }
                    }
                    masked[cp] = b' ';
                    unwrapped_any = true;
                    offset = cp + 1;
                    continue;
                }
            }
        }
        offset = (line_end + 1).min(bytes.len());
    }
    if !unwrapped_any {
        return None;
    }
    let masked_str = String::from_utf8(masked).ok()?;
    let mut parser = ironoak::Parser::with_limits(lang, Limits::for_source_len(masked_str.len()));
    let tree2 = parser.parse(&masked_str).ok()?;
    let hir2 = lower_to_hir("cpp", &tree2, &masked_str);
    (!hir2.functions.is_empty() || !hir2.classes.is_empty()).then_some(hir2)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn polyglot_test_path_auto_detection_positive_and_negative() {
        // Positive: directories & filenames across ecosystems
        for p in [
            "tests/foo.rs",
            "src/tests/bar.py",
            "pkg/test/baz.go",
            "UI/Web/__tests__/app.ts",
            "Kavita.Common.Tests/Extensions/PathExtensionsTests.cs",
            "Kavita.Server.Tests/Middleware/ClientInfoMiddlewareTests.cs",
            "MyApp.UnitTests/Auth.cs",
            "pkg/testdata/fixture.go",
            "spec/models/user_spec.rb",
            "src/foo_test.go",
            "src/foo_test.rs",
            "src/foo_test.py",
            "src/test_auth.py",
            "src/UserControllerTest.java",
            "src/AuthTests.swift",
            "src/ParserTest.php",
            "src/ServiceTest.kt",
            "src/parser_test.cpp",
            "UI/app.spec.ts",
            "UI/app.e2e-spec.ts",
            "UI/app.test.tsx",
            "app/tests.py",
            "src/TestHelper.java",
        ] {
            assert!(
                is_test_path(p),
                "expected `{p}` to be detected as a test path"
            );
        }

        // Negative: production source files that contain "test" or "spec" as substrings/specs
        for p in [
            "src/latest.rs",
            "src/contest.py",
            "pkg/attestation.go",
            "src/inspector.ts",
            "src/spec.ts",
            "src/openapi_spec.py",
            "src/api_spec.go",
            "src/spec/protocol.rs",
            "src/main.rs",
            "Kavita.Services/BookService.cs",
            "UI/Web/src/app/admin/manage-users.component.ts",
        ] {
            assert!(
                !is_test_path(p),
                "expected production path `{p}` NOT to be excluded as a test path"
            );
        }
    }

    #[test]
    fn exclude_dir_and_exclude_pattern_matching() {
        let cfg = ScanConfig {
            exclude_dirs: vec![
                "fixtures".to_string(),
                "scripts/WatchProbe".to_string(),
                "*Integration*".to_string(),
            ],
            exclude_paths: vec!["*.generated.cs".to_string(), "tools/*".to_string()],
            ..ScanConfig::default()
        };

        assert!(is_excluded_dir("fixtures", "fixtures", &cfg));
        assert!(is_excluded_dir("a/b/fixtures", "fixtures", &cfg));
        assert!(is_excluded_dir("scripts/WatchProbe", "WatchProbe", &cfg));
        assert!(is_excluded_dir(
            "MyIntegrationSuite",
            "MyIntegrationSuite",
            &cfg
        ));
        assert!(!is_excluded_dir("src/core", "core", &cfg));

        assert!(is_excluded_path("a/fixtures/data.json", &cfg));
        assert!(is_excluded_path("scripts/WatchProbe/Models.cs", &cfg));
        assert!(is_excluded_path("src/Models.generated.cs", &cfg));
        assert!(is_excluded_path("tools/coverage_report.py", &cfg));
        assert!(!is_excluded_path("src/Models.cs", &cfg));
        assert!(!is_excluded_path("scripts/other/run.cs", &cfg));
    }
}
