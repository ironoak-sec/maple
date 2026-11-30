//! Parallel polyglot scanning engine built on `ironoak` and `ironoak-ir`.

use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use ironoak::{Language, Limits, ParallelConfig, Parser, parse_polyglot_map};
use ironoak_ir::{DEFAULT_SKIP_DIRS, FileId, FileIr, WorkspaceIr, lower_tree};

use crate::rules::{self, FileContext, RulePack, builtin_rules, ioq};
use crate::{Finding, RuleMeta, Severity};

/// Configuration for a Maple scan run.
#[derive(Clone, Debug)]
pub struct ScanConfig {
    pub skip_dirs: Vec<String>,
    pub languages: Option<Vec<String>>,
    pub rule_packs: Vec<RulePack>,
    pub min_severity: Severity,
    pub max_file_bytes: usize,
    pub ioq_rule_paths: Vec<PathBuf>,
}

impl Default for ScanConfig {
    fn default() -> Self {
        Self {
            skip_dirs: DEFAULT_SKIP_DIRS.iter().map(|s| (*s).to_string()).collect(),
            languages: None,
            rule_packs: vec![RulePack::AppSast, RulePack::AwsCdk, RulePack::Dockerfile],
            min_severity: Severity::Info,
            max_file_bytes: 8 * 1024 * 1024,
            ioq_rule_paths: Vec::new(),
        }
    }
}

/// Summary telemetry for a scan run.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ScanStats {
    pub files_scanned: usize,
    pub parse_errors: usize,
    pub elapsed_ms: u128,
}

struct FileScanOutcome {
    findings: Vec<Finding>,
    had_parse_error: bool,
    saved_ir: Option<FileIr>,
}

/// Complete result of scanning a file, source string, or repository directory.
#[derive(Clone, Debug)]
pub struct ScanReport {
    pub rules: Vec<RuleMeta>,
    pub findings: Vec<Finding>,
    pub stats: ScanStats,
}

/// Main Maple scanner entry point.
#[derive(Clone, Debug, Default)]
pub struct Scanner {
    config: ScanConfig,
}

impl Scanner {
    pub fn new(config: ScanConfig) -> Self {
        Self { config }
    }

    pub fn config(&self) -> &ScanConfig {
        &self.config
    }

    /// Scans a single in-memory source file using Ironoak + Maple rules.
    pub fn scan_source(
        &self,
        rel_path: &str,
        language_name: &'static str,
        source: &str,
    ) -> Result<ScanReport, String> {
        let start = Instant::now();
        let lang = Language::by_name(language_name)
            .ok_or_else(|| format!("unsupported language: {language_name}"))?;
        let mut parser = Parser::with_limits(lang, limits_for_source(source.len()));
        let tree = parser
            .parse(source)
            .map_err(|e| format!("parse error in {rel_path}: {e}"))?;
        let ir = lower_tree(FileId(0), rel_path, language_name, &tree);

        let ctx = FileContext {
            rel_path,
            language: language_name,
            source,
            tree: &tree,
            ir: &ir,
        };
        let mut findings = rules::analyze_file(&ctx, &self.config.rule_packs);
        let mut all_rules = builtin_rules();

        if !self.config.ioq_rule_paths.is_empty() {
            let ws = WorkspaceIr::new(vec![ir.clone()]);
            self.run_ioq_packs(&ws, &mut all_rules, &mut findings)?;
        }

        finalize_findings(&mut findings, self.config.min_severity);

        Ok(ScanReport {
            rules: all_rules,
            findings,
            stats: ScanStats {
                files_scanned: 1,
                parse_errors: usize::from(ir.parse_errors > 0),
                elapsed_ms: start.elapsed().as_millis(),
            },
        })
    }

    /// Walks `target` (a file or directory), parses all supported files in parallel via
    /// Ironoak's polyglot thread scheduler, lowers to `ironoak-ir`, and runs all enabled rules.
    pub fn scan_path(&self, target: impl AsRef<Path>) -> Result<ScanReport, String> {
        let start = Instant::now();
        let root = target.as_ref();
        if !root.exists() {
            return Err(format!("path does not exist: {}", root.display()));
        }

        let mut paths = Vec::new();
        collect_files(root, &self.config.skip_dirs, &mut paths)?;
        paths.sort();

        let mut entries: Vec<(String, &'static str, String)> = Vec::with_capacity(paths.len());
        for p in paths {
            let Some(lang_name) = Language::name_for_path(&p) else {
                continue;
            };
            if let Some(ref allow) = self.config.languages
                && !allow.iter().any(|a| a.eq_ignore_ascii_case(lang_name))
            {
                continue;
            }
            let Ok(meta) = fs::metadata(&p) else {
                continue;
            };
            if meta.len() as usize > self.config.max_file_bytes {
                continue;
            }
            let Ok(content) = fs::read_to_string(&p) else {
                continue;
            };
            let display_path = if root.is_relative() {
                p.strip_prefix(".")
                    .unwrap_or(&p)
                    .to_string_lossy()
                    .into_owned()
            } else if root.is_dir() {
                p.strip_prefix(root)
                    .ok()
                    .filter(|rel| !rel.as_os_str().is_empty())
                    .unwrap_or(&p)
                    .to_string_lossy()
                    .into_owned()
            } else {
                p.file_name()
                    .map(|n| n.to_string_lossy().into_owned())
                    .unwrap_or_else(|| p.to_string_lossy().into_owned())
            };
            entries.push((display_path, lang_name, content));
        }

        let jobs: Vec<(Language<'static>, &str)> = entries
            .iter()
            .map(|(_, lang_name, src)| {
                (
                    Language::by_name(lang_name).expect("valid Ironoak language"),
                    src.as_str(),
                )
            })
            .collect();

        let max_len = entries.iter().map(|(_, _, s)| s.len()).max().unwrap_or(0);
        let parallel_cfg = ParallelConfig {
            limits: limits_for_source(max_len),
            ..ParallelConfig::default()
        };

        let need_workspace = !self.config.ioq_rule_paths.is_empty();
        let enabled_packs = &self.config.rule_packs;

        let per_file: Vec<Option<FileScanOutcome>> =
            parse_polyglot_map(&jobs, parallel_cfg, |idx, res| {
                let (ref rel_path, lang_name, ref src) = entries[idx];
                match res {
                    Ok(tree) => {
                        let ir = lower_tree(FileId(idx as u32), rel_path.clone(), lang_name, &tree);
                        let has_err = ir.parse_errors > 0;
                        let ctx = FileContext {
                            rel_path,
                            language: lang_name,
                            source: src,
                            tree: &tree,
                            ir: &ir,
                        };
                        let found = rules::analyze_file(&ctx, enabled_packs);
                        let saved_ir = if need_workspace { Some(ir) } else { None };
                        Some(FileScanOutcome {
                            findings: found,
                            had_parse_error: has_err,
                            saved_ir,
                        })
                    }
                    Err(_) => Some(FileScanOutcome {
                        findings: Vec::new(),
                        had_parse_error: true,
                        saved_ir: None,
                    }),
                }
            });

        let mut findings = Vec::new();
        let mut parse_errors = 0usize;
        let mut workspace_files = Vec::new();

        for item in per_file.into_iter().flatten() {
            findings.extend(item.findings);
            if item.had_parse_error {
                parse_errors += 1;
            }
            if let Some(ir) = item.saved_ir {
                workspace_files.push(ir);
            }
        }

        let mut all_rules = builtin_rules();
        if need_workspace {
            let ws = WorkspaceIr::new(workspace_files);
            self.run_ioq_packs(&ws, &mut all_rules, &mut findings)?;
        }

        finalize_findings(&mut findings, self.config.min_severity);

        Ok(ScanReport {
            rules: all_rules,
            findings,
            stats: ScanStats {
                files_scanned: entries.len(),
                parse_errors,
                elapsed_ms: start.elapsed().as_millis(),
            },
        })
    }

    fn run_ioq_packs(
        &self,
        workspace: &WorkspaceIr,
        all_rules: &mut Vec<RuleMeta>,
        findings: &mut Vec<Finding>,
    ) -> Result<(), String> {
        for rule_path in &self.config.ioq_rule_paths {
            let src = fs::read_to_string(rule_path)
                .map_err(|e| format!("failed to read rule file {}: {e}", rule_path.display()))?;
            let (metas, mut ioq_findings) = ioq::evaluate_ioq_rules(workspace, &src)?;
            all_rules.extend(metas);
            findings.append(&mut ioq_findings);
        }
        Ok(())
    }
}

fn finalize_findings(findings: &mut Vec<Finding>, min_severity: Severity) {
    findings.retain(|f| f.severity >= min_severity);

    // Deterministic ordering + deduplication by (rule_id, path, start_line)
    findings.sort_by(|a, b| {
        a.location
            .path
            .cmp(&b.location.path)
            .then_with(|| a.location.start_line.cmp(&b.location.start_line))
            .then_with(|| a.rule_id.cmp(&b.rule_id))
    });

    let mut seen: HashSet<(String, String, u32)> = HashSet::new();
    findings.retain(|f| {
        seen.insert((
            f.rule_id.clone(),
            f.location.path.clone(),
            f.location.start_line,
        ))
    });
}

fn limits_for_source(len: usize) -> Limits {
    let default = Limits::default();
    if len <= 32_768 {
        return default;
    }
    Limits {
        nodes: len
            .saturating_mul(3)
            .clamp(default.nodes as usize, 16_777_216) as u32,
        stack: (len / 2).clamp(default.stack as usize, 1_048_576) as u32,
        tokens: len.clamp(default.tokens as usize, 8_388_608) as u32,
    }
}

fn collect_files(path: &Path, skip_dirs: &[String], out: &mut Vec<PathBuf>) -> Result<(), String> {
    if path.is_file() {
        out.push(path.to_path_buf());
        return Ok(());
    }
    let read_dir = fs::read_dir(path)
        .map_err(|e| format!("failed to read directory {}: {e}", path.display()))?;
    for entry in read_dir {
        let entry = entry.map_err(|e| e.to_string())?;
        let p = entry.path();
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if p.is_dir() {
            if skip_dirs.iter().any(|s| s == name_str.as_ref()) {
                continue;
            }
            collect_files(&p, skip_dirs, out)?;
        } else if p.is_file() {
            out.push(p);
        }
    }
    Ok(())
}
