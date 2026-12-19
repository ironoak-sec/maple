//! Ironoak-powered whole-repository code graph and strict entry-point discovery.
//!
//! Uses Ironoak's pure-assembly CST parsers and `ironoak-hir` to build a clean,
//! uniform representation of source files, functions, classes, and verified
//! external entry points `E`.

#![forbid(unsafe_code)]

pub mod entries;

use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};

use ironoak::{Language, Limits, ParallelConfig, parse_polyglot_map};
use ironoak_hir::{HirFile, HirFn, lower_to_hir};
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

/// Parsed and HIR-lowered representation of one source file.
#[derive(Clone, Debug)]
pub struct GraphFile {
    pub file_id: usize,
    pub path: String,
    pub language: &'static str,
    pub source: String,
    pub line_offsets: Vec<u32>,
    pub hir: HirFile,
}

impl GraphFile {
    /// Resolves a UTF-8 byte offset to a 1-based line number in O(log L).
    pub fn line_of(&self, byte_offset: u32) -> u32 {
        match self.line_offsets.binary_search(&byte_offset) {
            Ok(idx) => (idx as u32) + 1,
            Err(ins) => ins.max(1) as u32,
        }
    }

    /// Returns the source text of a 1-based line number.
    pub fn line_text(&self, line_1based: u32) -> &str {
        let idx = line_1based.saturating_sub(1) as usize;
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
}

/// A verified entry point paired with its enclosing file and function handle.
#[derive(Clone, Debug)]
pub struct ResolvedEntry {
    pub file_id: usize,
    pub entry: EntryPoint,
    pub fn_name: String,
    pub class_name: Option<String>,
    pub http_param: Option<String>,
}

/// Whole-repository code graph built from Ironoak CSTs and `ironoak-hir`.
#[derive(Clone, Debug)]
pub struct CodeGraph {
    pub files: Vec<GraphFile>,
    pub entries: Vec<ResolvedEntry>,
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
    let ext = path.extension()?.to_str()?.to_ascii_lowercase();
    match ext.as_str() {
        "py" => Some("python"),
        "c" | "h" => Some("c"),
        "cc" | "cpp" | "cxx" | "hpp" | "hh" => Some("cpp"),
        "js" | "mjs" | "cjs" | "jsx" => Some("javascript"),
        "ts" | "tsx" => Some("typescript"),
        "java" => Some("java"),
        "go" => Some("go"),
        "rs" => Some("rust"),
        "rb" => Some("ruby"),
        "php" => Some("php"),
        "cs" => Some("csharp"),
        "kt" | "kts" => Some("kotlin"),
        "swift" => Some("swift"),
        "sh" | "bash" => Some("bash"),
        _ => None,
    }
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
            entries: Vec::new(),
        };
    }

    let mut prepared: Vec<(String, &'static str, String, Language<'static>)> =
        Vec::with_capacity(inputs.len());
    for (path, lang_name, src) in inputs {
        if let Some(lang) = Language::by_name(lang_name) {
            prepared.push((path, lang_name, src, lang));
        }
    }

    let parse_inputs: Vec<(Language<'static>, &str)> = prepared
        .iter()
        .map(|(_, _, s, l)| (*l, s.as_str()))
        .collect();
    let max_len = parse_inputs.iter().map(|(_, s)| s.len()).max().unwrap_or(0);
    let pcfg = ParallelConfig {
        max_workers: cfg.max_workers,
        limits: Limits::for_source_len(max_len),
        ..ParallelConfig::default()
    };

    let hirs: Vec<HirFile> = parse_polyglot_map(&parse_inputs, pcfg, |idx, tree_res| {
        let (_, lang_name, ref src, _) = prepared[idx];
        match tree_res {
            Ok(tree) => lower_to_hir(lang_name, &tree, src),
            Err(_) => HirFile::new(lang_name),
        }
    });

    let mut files = Vec::with_capacity(prepared.len());
    for (file_id, ((path, language, source, _), hir)) in prepared.into_iter().zip(hirs).enumerate()
    {
        let line_offsets = compute_line_offsets(&source);
        files.push(GraphFile {
            file_id,
            path,
            language,
            source,
            line_offsets,
            hir,
        });
    }

    let routed_names = entries::collect_routed_handler_names(&files);
    let mut resolved = Vec::new();
    for gf in &files {
        entries::discover_file_entries(gf, &routed_names, cfg, &mut resolved);
    }

    CodeGraph {
        files,
        entries: resolved,
    }
}

/// Iterates every function and class method in a [`HirFile`].
pub fn all_functions(hir: &HirFile) -> Vec<(Option<&str>, &HirFn)> {
    let mut out = Vec::new();
    for f in &hir.functions {
        out.push((None, f));
    }
    for cls in &hir.classes {
        for m in &cls.methods {
            out.push((Some(cls.name.as_str()), m));
        }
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
