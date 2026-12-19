//! Ironoak-powered whole-repository code graph and structural entry discovery.
//!
//! Combines Ironoak's pure-assembly CST parsers, `ironoak-hir` (executable syntax
//! tree), and `ironoak-ir` (`WorkspaceIr` symbol/import/call graph) to build a
//! uniform, framework-agnostic code graph with ZERO framework name lists.

#![forbid(unsafe_code)]

pub mod entries;
pub mod preproc;

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use ironoak::{Language, Limits, ParallelConfig, parse_polyglot_map};
use ironoak_hir::{HirClass, HirFile, HirFn, HirStmt, lower_to_hir};
use ironoak_ir::{FileId, FileIr, WorkspaceIr, lower_tree};
use maple_core::{EntryKind, EntryPoint};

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

/// Parsed and HIR-lowered representation of one source file (or inline HTML `<script>`).
#[derive(Clone, Debug)]
pub struct GraphFile {
    pub file_id: usize,
    pub path: String,
    pub language: &'static str,
    pub source: String,
    pub line_offsets: Vec<u32>,
    /// Optional 0-based line delta when extracted from an embedded block (e.g. HTML `<script>`).
    pub line_base: u32,
    /// Active C/C++ `#ifdef/#else` constraints per 0-based local line.
    pub pp_branches: Vec<Vec<preproc::PpConstraint>>,
    pub hir: HirFile,
}

impl GraphFile {
    /// Resolves a UTF-8 byte offset to a 1-based original-file line number in O(log L).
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

/// A verified structural entry point paired with its enclosing file and function handle.
#[derive(Clone, Debug)]
pub struct ResolvedEntry {
    pub file_id: usize,
    pub entry: EntryPoint,
    /// Enclosing function/method name (empty for top-level script `top_stmts`).
    pub fn_name: String,
    pub class_name: Option<String>,
    /// Optional nested `HirStmt::LocalFn` inside `fn_name`.
    pub local_fn: Option<String>,
}

/// Whole-repository code graph combining `ironoak-hir` and `ironoak-ir::WorkspaceIr`.
#[derive(Clone, Debug)]
pub struct CodeGraph {
    pub files: Vec<GraphFile>,
    pub workspace: WorkspaceIr,
    pub entries: Vec<ResolvedEntry>,
    /// Fast lookup from top-level function name -> `(file_id, fn_index)` for cross-file Kernel replay.
    fn_index: HashMap<String, Vec<(usize, usize)>>,
    /// Fast lookup from class name -> `(file_id, class_index)` for cross-file OOP dispatch.
    class_index: HashMap<String, Vec<(usize, usize)>>,
    /// Fast lookup from method name -> `(file_id, class_index, method_index)` for cross-file OOP dispatch.
    method_index: HashMap<String, Vec<(usize, usize, usize)>>,
}

impl CodeGraph {
    /// Looks up a function by name in `prefer_file` first, then across the workspace.
    pub fn resolve_fn(&self, prefer_file: usize, name: &str) -> Option<(usize, &HirFn)> {
        if let Some(gf) = self.files.get(prefer_file)
            && let Some(f) = gf.hir.functions.iter().find(|f| f.name == name)
        {
            return Some((prefer_file, f));
        }
        let locs = self.fn_index.get(name)?;
        // Only resolve cross-file when unambiguous (1 definition) to uphold zero-guessing!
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

    /// Looks up a class by name in `prefer_file` first, then unambiguously across the workspace.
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

    /// Looks up a method by `(class_hint, method_name)` in `prefer_file` first, then unambiguously across the workspace.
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

    /// Looks up an exact `(file_id, class_name, fn_name, local_fn)` function handle.
    pub fn get_fn(
        &self,
        file_id: usize,
        class_name: Option<&str>,
        fn_name: &str,
        local_fn: Option<&str>,
    ) -> Option<&HirFn> {
        let gf = self.files.get(file_id)?;
        let outer = match class_name {
            Some(cls) => gf
                .hir
                .classes
                .iter()
                .find(|c| c.name == cls)
                .and_then(|c| c.methods.iter().find(|m| m.name == fn_name)),
            None => gf.hir.functions.iter().find(|f| f.name == fn_name),
        }?;
        match local_fn {
            None => Some(outer),
            Some(lfn) => find_local_fn(&outer.body, lfn),
        }
    }

    /// Resolves the executable statement body for either a function/method/nested-fn or a top-level script.
    pub fn get_entry_body(
        &self,
        file_id: usize,
        class_name: Option<&str>,
        fn_name: &str,
        local_fn: Option<&str>,
    ) -> Option<(Option<&HirFn>, &[HirStmt])> {
        let gf = self.files.get(file_id)?;
        if fn_name.is_empty() && class_name.is_none() && local_fn.is_none() {
            return Some((None, gf.hir.top_stmts.as_slice()));
        }
        let f = self.get_fn(file_id, class_name, fn_name, local_fn)?;
        Some((Some(f), f.body.as_slice()))
    }
}

fn find_local_fn<'a>(stmts: &'a [HirStmt], name: &str) -> Option<&'a HirFn> {
    for s in stmts {
        match s {
            HirStmt::LocalFn(f) => {
                if f.name == name {
                    return Some(f);
                }
                if let Some(inner) = find_local_fn(&f.body, name) {
                    return Some(inner);
                }
            }
            HirStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if let Some(f) =
                    find_local_fn(then_body, name).or_else(|| find_local_fn(else_body, name))
                {
                    return Some(f);
                }
            }
            HirStmt::Block { stmts: inner, .. } | HirStmt::Loop { body: inner, .. } => {
                if let Some(f) = find_local_fn(inner, name) {
                    return Some(f);
                }
            }
            _ => {}
        }
    }
    None
}

/// Configuration for building a [`CodeGraph`].
#[derive(Clone, Debug)]
pub struct GraphConfig {
    pub max_file_bytes: usize,
    pub max_workers: usize,
    pub include_tests: bool,
    pub include_cli_entries: bool,
}

impl Default for GraphConfig {
    fn default() -> Self {
        Self {
            max_file_bytes: 4 * 1024 * 1024,
            max_workers: 0,
            include_tests: false,
            include_cli_entries: false,
        }
    }
}

/// Detects the Ironoak language name from a file path extension.
pub fn detect_language(path: &Path) -> Option<&'static str> {
    let fname = path.file_name()?.to_str()?.to_ascii_lowercase();
    if fname.ends_with(".html.in") || fname.ends_with(".htm.in") {
        return Some("html");
    }
    Language::name_for_path(path)
}

/// Builds a [`CodeGraph`] from a file or directory on disk.
pub fn build_from_path(root: &Path, cfg: &GraphConfig) -> Result<CodeGraph, String> {
    let mut raw = Vec::new();
    collect_files(root, root, cfg, &mut raw)?;
    Ok(build_from_memory(raw, cfg))
}

/// Builds a [`CodeGraph`] from in-memory `(path, language, source)` triples.
pub fn build_from_memory(
    inputs: Vec<(String, &'static str, String)>,
    cfg: &GraphConfig,
) -> CodeGraph {
    if inputs.is_empty() {
        return CodeGraph {
            files: Vec::new(),
            workspace: WorkspaceIr::default(),
            entries: Vec::new(),
            fn_index: HashMap::new(),
            class_index: HashMap::new(),
            method_index: HashMap::new(),
        };
    }

    // Expand HTML files into inline `<script>` JavaScript units preserving exact line numbers.
    let mut prepared: Vec<(String, &'static str, String, u32, Language<'static>)> =
        Vec::with_capacity(inputs.len());
    for (path, lang_name, src) in inputs {
        if lang_name == "html" {
            for (script_src, line_base) in extract_html_scripts(&src) {
                if let Some(js_lang) = Language::by_name("javascript") {
                    prepared.push((path.clone(), "javascript", script_src, line_base, js_lang));
                }
            }
            continue;
        }
        // Only lower executable programming languages into HIR/IR.
        if !matches!(
            lang_name,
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
                | "bash"
        ) {
            continue;
        }
        if let Some(lang) = Language::by_name(lang_name) {
            prepared.push((path, lang_name, src, 0, lang));
        }
    }

    if prepared.is_empty() {
        return CodeGraph {
            files: Vec::new(),
            workspace: WorkspaceIr::default(),
            entries: Vec::new(),
            fn_index: HashMap::new(),
            class_index: HashMap::new(),
            method_index: HashMap::new(),
        };
    }

    let parse_inputs: Vec<(Language<'static>, &str)> = prepared
        .iter()
        .map(|(_, _, s, _, l)| (*l, s.as_str()))
        .collect();
    let max_len = parse_inputs.iter().map(|(_, s)| s.len()).max().unwrap_or(0);
    let pcfg = ParallelConfig {
        max_workers: cfg.max_workers,
        limits: Limits::for_source_len(max_len),
        ..ParallelConfig::default()
    };

    let lowered: Vec<(HirFile, FileIr)> =
        parse_polyglot_map(&parse_inputs, pcfg, |idx, tree_res| {
            let (ref path, lang_name, ref src, _, _) = prepared[idx];
            match tree_res {
                Ok(tree) => {
                    let hir = lower_to_hir(lang_name, &tree, src);
                    let ir = lower_tree(FileId(idx as u32), path.clone(), lang_name, &tree);
                    (hir, ir)
                }
                Err(_) => (
                    HirFile::new(lang_name),
                    FileIr {
                        file: FileId(idx as u32),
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
        });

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
    let resolved = entries::discover_entries(&files, &workspace, cfg);

    CodeGraph {
        files,
        workspace,
        entries: resolved,
        fn_index,
        class_index,
        method_index,
    }
}

/// Extracts inline `<script>...</script>` JavaScript bodies from HTML with 0-based starting line offsets.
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

/// Returns whether an entry kind is enabled under `cfg`.
pub fn entry_kind_enabled(kind: EntryKind, cfg: &GraphConfig) -> bool {
    match kind {
        EntryKind::CliEntry => cfg.include_cli_entries,
        EntryKind::HttpHandler | EntryKind::CEntryPoint | EntryKind::NetworkHandler => true,
    }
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

fn collect_files(
    root: &Path,
    cur: &Path,
    cfg: &GraphConfig,
    out: &mut Vec<(String, &'static str, String)>,
) -> Result<(), String> {
    if cur.is_file() {
        if let Some(lang) = detect_language(cur) {
            let meta = fs::metadata(cur).map_err(|e| format!("{}: {e}", cur.display()))?;
            if (meta.len() as usize) <= cfg.max_file_bytes
                && let Ok(src) = fs::read_to_string(cur)
            {
                let rel = cur
                    .strip_prefix(root)
                    .unwrap_or(cur)
                    .to_string_lossy()
                    .replace('\\', "/");
                let label = if rel.is_empty() {
                    cur.file_name()
                        .map(|n| n.to_string_lossy().into_owned())
                        .unwrap_or_else(|| cur.to_string_lossy().into_owned())
                } else {
                    rel
                };
                out.push((label, lang, src));
            }
        }
        return Ok(());
    }

    let skip: HashSet<&str> = DEFAULT_SKIP_DIRS.iter().copied().collect();
    let mut stack: Vec<PathBuf> = vec![cur.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let rd = fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let mut entries: Vec<PathBuf> = rd.filter_map(|e| e.ok().map(|x| x.path())).collect();
        entries.sort();
        for p in entries {
            if p.is_symlink() {
                continue;
            }
            if p.is_dir() {
                if let Some(name) = p.file_name().and_then(|n| n.to_str())
                    && skip.contains(name)
                {
                    continue;
                }
                stack.push(p);
            } else if p.is_file()
                && let Some(lang) = detect_language(&p)
                && let Ok(meta) = fs::metadata(&p)
                && (meta.len() as usize) <= cfg.max_file_bytes
                && let Ok(src) = fs::read_to_string(&p)
            {
                let rel = p
                    .strip_prefix(root)
                    .unwrap_or(&p)
                    .to_string_lossy()
                    .replace('\\', "/");
                out.push((rel, lang, src));
            }
        }
    }
    Ok(())
}
