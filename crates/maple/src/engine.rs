//! Maple V2 polyglot SAST & IaC orchestration engine.
//!
//! Pipeline architecture:
//! 1. Recursive file discovery + parallel file reading on 8 MiB worker threads.
//! 2. Parallel Ironoak CST parsing (`Parser::with_limits`, per-worker reuse),
//!    assembly SIMD line indexing (`maple_runtime::index_lines`), assembly SIMD
//!    prefiltering (`maple_runtime::scan_bytes`), unified `maple-mir` lowering
//!    (`ironoak-hir` -> `MirModule`), unified IaC/CDK evaluation
//!    (`maple_posture::analyze_iac_file` + `maple_posture::evaluate_declarative_world`),
//!    polyglot static checks (`maple_posture::analyze_polyglot_static_file`), and
//!    optional `.ioq` rule evaluation (`ironoak-ir`).
//! 3. Single unified Maple MIR workspace verification (`maple_mir::analyze_workspace_mir`)
//!    for intra- and inter-procedural taint, CharSet128, interval, memory-safety,
//!    typestate, SMT, and differential AST noninterference verification.

use std::collections::HashMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use ironoak::{
    Error as ParseError, Language, Limits, ParallelConfig, Parser, Tree, choose_workers_for_lengths,
};
use ironoak_ir::{FileId, FileIr, WorkspaceIr, lower_tree};
use maple_abi::MapleNeedle;
use maple_lower::host_context::HtmlHostContextMap;
use maple_lower::rule_by_id;
use maple_mir::ir::MirModule;
use maple_mir::{MirFinding, analyze_workspace_mir, lower_file_to_mir};
use maple_posture::{
    IacFinding, all_iac_rules, all_polyglot_static_rules, analyze_iac_file,
    analyze_polyglot_static_file,
};
use maple_runtime::{index_lines, scan_bytes};

use crate::ioq::evaluate_ioq_rules;
use crate::{
    Confidence, Finding, Location, RulePack, ScanConfig, ScanReport, ScanStats, Severity,
    TaintStepRecord, sast_remediation,
};

// -----------------------------------------------------------------------------
// Worker Stack & SIMD Prefilter Constants
// -----------------------------------------------------------------------------

/// Explicit 8 MiB worker stack matching macOS/Linux main-thread defaults so
/// deeply nested ASTs never overflow default 2 MiB worker stacks.
const WORKER_STACK_BYTES: usize = 8 * 1024 * 1024;

const PF_BIT_CDK: u8 = 0;
const PF_MASK_CDK: u64 = 1u64 << PF_BIT_CDK;

const PREFILTER_NEEDLES: &[MapleNeedle] = &[
    MapleNeedle::new(b"aws-cdk", PF_BIT_CDK, false),
    MapleNeedle::new(b"aws_cdk", PF_BIT_CDK, false),
];

// -----------------------------------------------------------------------------
// Public Entrypoints
// -----------------------------------------------------------------------------

/// Scans a file or directory tree on disk and returns a deterministic [`ScanReport`].
pub fn scan_path(target: &Path, config: &ScanConfig) -> Result<ScanReport, String> {
    if !target.exists() {
        return Err(format!("scan target does not exist: {}", target.display()));
    }

    let mut paths = Vec::new();
    collect_files(target, config, &mut paths)?;
    paths.sort();

    let candidates: Vec<(PathBuf, &'static str)> = paths
        .into_iter()
        .filter_map(|p| {
            let lang_name = detect_language_from_path(&p)?;
            if !language_allowed(config, lang_name) {
                return None;
            }
            Some((p, lang_name))
        })
        .collect();

    let read_one =
        |(p, lang_name): &(PathBuf, &'static str)| -> Option<(String, &'static str, String)> {
            let meta = fs::metadata(p).ok()?;
            if meta.len() as usize > config.max_file_bytes {
                return None;
            }
            let content = fs::read_to_string(p).ok()?;
            let effective_lang = resolve_effective_language(lang_name, &content);
            let display_path = format_display_path(target, p);
            Some((display_path, effective_lang, content))
        };

    let read_workers = effective_workers(config.max_workers, candidates.len());
    let inputs: Vec<(String, &'static str, String)> = if candidates.len() >= 128 && read_workers > 1
    {
        let chunk_size = candidates.len().div_ceil(read_workers);
        let chunks: Vec<Vec<(String, &'static str, String)>> = std::thread::scope(|scope| {
            let handles: Vec<_> = candidates
                .chunks(chunk_size)
                .map(|chunk| {
                    spawn_worker_scoped(scope, "maple-reader", move || {
                        let mut local = Vec::with_capacity(chunk.len());
                        for item in chunk {
                            if let Some(entry) = read_one(item) {
                                local.push(entry);
                            }
                        }
                        local
                    })
                })
                .collect();
            handles
                .into_iter()
                .map(|h| h.join().expect("file reader worker panicked"))
                .collect()
        });
        let total: usize = chunks.iter().map(Vec::len).sum();
        let mut merged = Vec::with_capacity(total);
        for chunk in chunks {
            merged.extend(chunk);
        }
        merged
    } else {
        let mut seq = Vec::with_capacity(candidates.len());
        for item in &candidates {
            if let Some(entry) = read_one(item) {
                seq.push(entry);
            }
        }
        seq
    };

    let target_display = normalize_uri_path(&target.to_string_lossy());
    run_pipeline(&target_display, inputs, config)
}

/// Scans an in-memory collection of `(path, language_name, source)` triples.
pub fn scan_in_memory(
    target_label: &str,
    files: &[(String, &'static str, String)],
    config: &ScanConfig,
) -> Result<ScanReport, String> {
    let mut filtered = Vec::with_capacity(files.len());
    for (path, lang_name, src) in files {
        if Language::by_name(lang_name).is_none() {
            return Err(format!("unknown Ironoak language '{lang_name}'"));
        }
        if !language_allowed(config, lang_name) {
            continue;
        }
        if src.len() > config.max_file_bytes {
            continue;
        }
        let effective_lang = resolve_effective_language(lang_name, src);
        filtered.push((normalize_uri_path(path), effective_lang, src.clone()));
    }
    run_pipeline(target_label, filtered, config)
}

/// Detects the canonical Ironoak language name for `path` and `source`, covering
/// all 23 Ironoak modes plus tagless PHP (`php_only`), Dockerfile, Terraform HCL,
/// YAML, JSON, TOML, HTML, SQL, and Assembly.
pub fn detect_language(path: &Path, source: &str) -> Option<&'static str> {
    let base = detect_language_from_path(path).or_else(|| detect_language_from_shebang(source))?;
    Some(resolve_effective_language(base, source))
}

/// Extracts a trimmed single-line source snippet for 1-based `line_1based` in O(1)
/// directly from the assembly-indexed `line_offsets` table.
pub fn extract_snippet(src: &str, line_offsets: &[u32], line_1based: u32) -> String {
    if src.is_empty() || line_offsets.is_empty() {
        return String::new();
    }
    let idx = (line_1based as usize)
        .saturating_sub(1)
        .min(line_offsets.len() - 1);
    let start = (line_offsets[idx] as usize).min(src.len());
    let end = if idx + 1 < line_offsets.len() {
        (line_offsets[idx + 1] as usize).min(src.len())
    } else {
        src.len()
    };
    if start >= end || !src.is_char_boundary(start) || !src.is_char_boundary(end) {
        return String::new();
    }
    let trimmed = src[start..end].trim_end_matches(['\r', '\n']).trim();
    const MAX_CHARS: usize = 220;
    if trimmed.chars().count() <= MAX_CHARS {
        trimmed.to_string()
    } else {
        let mut s: String = trimmed.chars().take(MAX_CHARS - 3).collect();
        s.push_str("...");
        s
    }
}

/// Formats a SARIF-clean relative URI path for `file_path` relative to `target`.
pub fn format_display_path(target: &Path, file_path: &Path) -> String {
    let raw = if !target.is_absolute() && !target.has_root() {
        file_path.to_string_lossy().into_owned()
    } else if let Ok(rel) = file_path.strip_prefix(target)
        && !rel.as_os_str().is_empty()
    {
        rel.to_string_lossy().into_owned()
    } else {
        file_path
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_else(|| file_path.to_string_lossy().into_owned())
    };
    normalize_uri_path(&raw)
}

// -----------------------------------------------------------------------------
// Core Pipeline Orchestration
// -----------------------------------------------------------------------------

pub(crate) struct FileRecord {
    pub(crate) path: String,
    pub(crate) lang: &'static str,
    pub(crate) src: String,
    pub(crate) line_offsets: Vec<u32>,
}

struct ParsedWork {
    file_idx: usize,
    line_offsets: Vec<u32>,
    parse_ok: bool,
    mir_module: Option<MirModule>,
    host_ctx: Option<HtmlHostContextMap>,
    iac_findings: Vec<IacFinding>,
    static_findings: Vec<IacFinding>,
    ir_file: Option<FileIr>,
}

fn run_pipeline(
    target_label: &str,
    raw_files: Vec<(String, &'static str, String)>,
    config: &ScanConfig,
) -> Result<ScanReport, String> {
    let started = Instant::now();
    let mut stats = ScanStats {
        files_scanned: raw_files.len(),
        ..ScanStats::default()
    };

    if raw_files.is_empty() {
        stats.elapsed_ms = started.elapsed().as_millis() as u64;
        return Ok(ScanReport {
            target: target_label.to_string(),
            findings: Vec::new(),
            stats,
        });
    }

    let run_sast = config.pack_enabled(RulePack::Sast);
    let run_cdk = config.pack_enabled(RulePack::AwsCdk);
    let run_docker = config.pack_enabled(RulePack::Dockerfile);
    let run_iac = config.pack_enabled(RulePack::Iac);
    let run_any_iac = config.any_iac_pack_enabled();
    let run_ioq = config.pack_enabled(RulePack::Ioq);

    // Prepare normalized sources (tagless PHP + Python leading-tab expansion)
    let mut prepared: Vec<(String, &'static str, String, Language<'static>)> =
        Vec::with_capacity(raw_files.len());
    for (path, lang_name, src) in raw_files {
        let eff_lang = resolve_effective_language(lang_name, &src);
        let eff_src = maybe_expand_python_tabs(eff_lang, &src).unwrap_or(src);
        stats.bytes_scanned += eff_src.len();
        *stats
            .language_counts
            .entry(eff_lang.to_string())
            .or_insert(0) += 1;
        let lang = Language::by_name(eff_lang)
            .ok_or_else(|| format!("unknown Ironoak language '{eff_lang}'"))?;
        prepared.push((path, eff_lang, eff_src, lang));
    }

    // -------------------------------------------------------------------------
    // Phase 1: Parallel Ironoak CST Parse + Line Index + Lowering + IaC + Static
    // -------------------------------------------------------------------------
    let parse_inputs: Vec<(&'static str, Language<'static>, &str)> = prepared
        .iter()
        .map(|(_, lang_name, src, lang)| (*lang_name, *lang, src.as_str()))
        .collect();
    let max_len = parse_inputs
        .iter()
        .map(|(_, _, s)| s.len())
        .max()
        .unwrap_or(0);
    let pcfg = ParallelConfig {
        max_workers: config.max_workers,
        limits: Limits::for_source_len(max_len),
        ..ParallelConfig::default()
    };

    let parsed_items: Vec<ParsedWork> =
        parallel_parse_polyglot_map(&parse_inputs, pcfg, |idx, tree_res| {
            let (ref path, lang_name, ref src, _) = prepared[idx];
            let mut line_offsets = Vec::new();
            let _ = index_lines(src.as_bytes(), &mut line_offsets);
            if line_offsets.is_empty() {
                line_offsets.push(0);
            }

            let prefilter_mask = scan_bytes(src.as_bytes(), PREFILTER_NEEDLES).unwrap_or(0);

            let Ok(tree) = tree_res else {
                return ParsedWork {
                    file_idx: idx,
                    line_offsets,
                    parse_ok: false,
                    mir_module: None,
                    host_ctx: None,
                    iac_findings: Vec::new(),
                    static_findings: Vec::new(),
                    ir_file: None,
                };
            };

            let (mir_module, host_ctx) = if run_sast && is_sast_language(lang_name) {
                let mir_mod = lower_file_to_mir(idx as u32, lang_name, path, &tree, src);
                let host = if lang_name == "php" {
                    HtmlHostContextMap::parse_php(src)
                } else {
                    None
                };
                (Some(mir_mod), host)
            } else {
                (None, None)
            };

            let mut iac_findings = if run_any_iac
                && should_run_iac(lang_name, prefilter_mask, run_cdk, run_docker, run_iac)
            {
                analyze_iac_file(lang_name, &tree, src)
            } else {
                Vec::new()
            };
            if run_iac && matches!(lang_name, "yaml" | "json" | "hcl") {
                for wf in maple_posture::evaluate_declarative_world(lang_name, src) {
                    if let Some(meta) = all_iac_rules().iter().find(|r| r.id == wf.rule_id) {
                        let (line, _) = byte_to_line_col(&line_offsets, wf.span.0);
                        iac_findings.push(IacFinding {
                            rule_id: meta.id,
                            cwe: wf.cwe.unwrap_or(meta.cwe),
                            severity: meta.severity,
                            message: wf.message,
                            resource_kind: lang_name.to_string(),
                            resource_name: String::new(),
                            provider: "declarative-vm".to_string(),
                            byte_span: (wf.span.0 as usize, wf.span.1 as usize),
                            line: line as usize,
                        });
                    }
                }
            }

            let mut static_findings = if run_sast && is_polyglot_static_language(lang_name) {
                analyze_polyglot_static_file(lang_name, &tree)
            } else {
                Vec::new()
            };
            if run_sast
                && lang_name == "sql"
                && let Some(vf) = maple_dataflow::analyze_raw_sql_payload(src)
            {
                let (line, _) = byte_to_line_col(&line_offsets, vf.span.0);
                static_findings.push(IacFinding {
                    rule_id: "maple/sqli",
                    cwe: "CWE-89",
                    severity: maple_posture::Severity::Critical,
                    message: vf.message,
                    resource_kind: "sql".to_string(),
                    resource_name: String::new(),
                    provider: "maple-vm".to_string(),
                    byte_span: (vf.span.0 as usize, vf.span.1 as usize),
                    line: line as usize,
                });
            }
            if run_sast
                && lang_name == "html"
                && let Some(vf) = maple_dataflow::analyze_raw_html_payload(src)
            {
                let (line, _) = byte_to_line_col(&line_offsets, vf.span.0);
                static_findings.push(IacFinding {
                    rule_id: "maple/xss",
                    cwe: "CWE-79",
                    severity: maple_posture::Severity::High,
                    message: vf.message,
                    resource_kind: "html".to_string(),
                    resource_name: String::new(),
                    provider: "maple-vm".to_string(),
                    byte_span: (vf.span.0 as usize, vf.span.1 as usize),
                    line: line as usize,
                });
            }

            let ir_file = if run_ioq {
                Some(lower_tree(FileId(idx as u32), path, lang_name, &tree))
            } else {
                None
            };

            ParsedWork {
                file_idx: idx,
                line_offsets,
                parse_ok: true,
                mir_module,
                host_ctx,
                iac_findings,
                static_findings,
                ir_file,
            }
        });

    let mut files: Vec<FileRecord> = prepared
        .into_iter()
        .map(|(path, lang, src, _)| FileRecord {
            path,
            lang,
            src,
            line_offsets: vec![0],
        })
        .collect();

    let mut mir_modules: Vec<MirModule> = Vec::new();
    let mut host_contexts: Vec<Option<HtmlHostContextMap>> = Vec::new();
    let mut ir_files: Vec<FileIr> = Vec::new();
    let mut findings: Vec<Finding> = Vec::new();

    for work in parsed_items {
        let fidx = work.file_idx;
        files[fidx].line_offsets = work.line_offsets;
        if work.parse_ok {
            stats.files_parsed += 1;
        } else {
            stats.parse_errors += 1;
        }

        let frec = &files[fidx];
        for iac in &work.iac_findings {
            let pack = iac_rule_pack(iac.rule_id);
            if config.pack_enabled(pack) {
                findings.push(convert_iac_finding(iac, pack, frec));
            }
        }
        for st in &work.static_findings {
            if run_sast {
                findings.push(convert_iac_finding(st, RulePack::Sast, frec));
            }
        }
        if let Some(mir_mod) = work.mir_module {
            mir_modules.push(mir_mod);
            host_contexts.push(work.host_ctx);
        }
        if let Some(ir) = work.ir_file {
            ir_files.push(ir);
        }
    }

    // -------------------------------------------------------------------------
    // Phase 2: Single Unified Maple MIR Workspace Verification
    // -------------------------------------------------------------------------
    if run_sast && !mir_modules.is_empty() {
        let mir_out = analyze_workspace_mir(&mir_modules, &host_contexts, config.max_workers);
        stats.functions_analyzed = mir_out.functions_analyzed;
        stats.cross_file_edges = mir_out.resolved_edges;
        stats.secondary_verified = mir_out.verified_count;
        stats.secondary_suppressed = mir_out.refuted_count;

        for mf in &mir_out.findings {
            if let Some(finding) = mir_to_finding(mf, &files) {
                findings.push(finding);
            }
        }
    }

    // -------------------------------------------------------------------------
    // Phase 3: Optional Custom `.ioq` Rules (`ironoak_ir::eval_dsl`)
    // -------------------------------------------------------------------------
    if run_ioq {
        let mut remapped_ir = Vec::with_capacity(ir_files.len());
        for mut f in ir_files {
            let new_id = FileId(remapped_ir.len() as u32);
            f.file = new_id;
            for s in &mut f.scopes {
                s.span.file = new_id;
            }
            for s in &mut f.symbols {
                s.span.file = new_id;
                s.name_span.file = new_id;
            }
            for imp in &mut f.imports {
                imp.span.file = new_id;
            }
            for c in &mut f.calls {
                c.span.file = new_id;
                for a in &mut c.args {
                    a.span.file = new_id;
                }
            }
            for b in &mut f.bindings {
                b.span.file = new_id;
            }
            for s in &mut f.strings {
                s.span.file = new_id;
            }
            remapped_ir.push(f);
        }
        let workspace = WorkspaceIr::new(remapped_ir);
        let mut file_sources: HashMap<&str, (&str, &[u32])> = HashMap::with_capacity(files.len());
        for f in &files {
            file_sources.insert(f.path.as_str(), (f.src.as_str(), f.line_offsets.as_slice()));
        }
        let ioq_findings = evaluate_ioq_rules(
            &workspace,
            &config.ioq_rules,
            &config.ioq_inline,
            &file_sources,
        )?;
        findings.extend(ioq_findings);
    }

    // -------------------------------------------------------------------------
    // Phase 4: Severity Filtering, Deduplication & Deterministic Sorting
    // -------------------------------------------------------------------------
    findings.retain(|f| f.severity >= config.min_severity);
    findings.sort_by(|a, b| {
        a.location
            .path
            .cmp(&b.location.path)
            .then(a.location.start_line.cmp(&b.location.start_line))
            .then(a.location.start_col.cmp(&b.location.start_col))
            .then(a.rule_id.cmp(&b.rule_id))
            .then(b.trace.len().cmp(&a.trace.len()))
            .then(a.message.cmp(&b.message))
    });
    findings.dedup_by(|a, b| {
        a.rule_id == b.rule_id
            && a.location.path == b.location.path
            && a.location.start_line == b.location.start_line
            && a.location.start_col == b.location.start_col
            && a.location.end_line == b.location.end_line
            && a.location.end_col == b.location.end_col
    });

    crate::nn_triage::apply_to_files(&mut findings, &files, config, &mut stats)?;

    stats.elapsed_ms = started.elapsed().as_millis() as u64;
    Ok(ScanReport {
        target: target_label.to_string(),
        findings,
        stats,
    })
}

// -----------------------------------------------------------------------------
// Finding & Trace Construction
// -----------------------------------------------------------------------------

fn mir_to_finding(mf: &MirFinding, files: &[FileRecord]) -> Option<Finding> {
    let frec = files.get(mf.file_id as usize)?;
    let meta = rule_by_id(mf.rule_id);
    let rule_id = meta.map_or_else(
        || format!("maple/rule-{}", mf.rule_id),
        |m| m.id.to_string(),
    );
    let rule_name = meta.map_or("Security Violation", |m| m.name).to_string();
    let cwe = meta.map_or("", |m| m.cwe).to_string();
    let severity = meta.map_or(Severity::High, |m| Severity::from_sast_str(m.severity));
    let confidence = if mf.verified {
        Confidence::High
    } else {
        Confidence::Medium
    };

    let src_len = frec.src.len() as u32;
    let start_b = mf.span.0.min(src_len);
    let end_b = mf.span.1.min(src_len).max(start_b);
    let loc = resolve_span(&frec.path, &frec.line_offsets, start_b, end_b);
    let snippet = extract_snippet(&frec.src, &frec.line_offsets, loc.start_line);

    let mut message = mf.message.clone();
    if !mf.witness.is_empty() && !message.contains(&mf.witness) {
        if !message.is_empty() && !message.ends_with(' ') {
            message.push(' ');
        }
        message.push_str(&mf.witness);
    }

    let mut trace = Vec::with_capacity(mf.trace.len());
    for step in &mf.trace {
        if let Some(sfrec) = files.get(step.file_id as usize) {
            let slen = sfrec.src.len() as u32;
            let s0 = step.span.0.min(slen);
            let s1 = step.span.1.min(slen).max(s0);
            let sloc = resolve_span(&sfrec.path, &sfrec.line_offsets, s0, s1);
            let ssnip = extract_snippet(&sfrec.src, &sfrec.line_offsets, sloc.start_line);
            trace.push(TaintStepRecord {
                location: sloc,
                message: step.label.clone(),
                snippet: (!ssnip.is_empty()).then_some(ssnip),
            });
        }
    }

    Some(Finding {
        rule_id,
        rule_name,
        cwe,
        severity,
        confidence,
        pack: RulePack::Sast,
        language: frec.lang,
        location: loc,
        message,
        remediation: sast_remediation(mf.rule_id).to_string(),
        snippet,
        trace,
    })
}

fn convert_iac_finding(iac: &IacFinding, pack: RulePack, frec: &FileRecord) -> Finding {
    let meta = all_iac_rules()
        .iter()
        .chain(all_polyglot_static_rules().iter())
        .find(|r| r.id == iac.rule_id);
    let rule_name = meta.map_or(iac.rule_id, |m| m.title);
    let remediation = meta.map_or(
        "Harden the cloud, container, or static resource configuration.",
        |m| m.remediation,
    );

    let start_b = iac.byte_span.0.min(frec.src.len()) as u32;
    let end_b = iac.byte_span.1.min(frec.src.len()).max(iac.byte_span.0) as u32;
    let loc = resolve_span(&frec.path, &frec.line_offsets, start_b, end_b);
    let snippet = extract_snippet(&frec.src, &frec.line_offsets, loc.start_line);

    Finding {
        rule_id: iac.rule_id.to_string(),
        rule_name: rule_name.to_string(),
        cwe: iac.cwe.to_string(),
        severity: Severity::from_iac(iac.severity),
        confidence: Confidence::High,
        pack,
        language: frec.lang,
        location: loc,
        message: iac.message.clone(),
        remediation: remediation.to_string(),
        snippet,
        trace: Vec::new(),
    }
}

// -----------------------------------------------------------------------------
// Parallel Worker Pool (8 MiB Stacks + LPT Work Stealing)
// -----------------------------------------------------------------------------

fn effective_workers(max_workers: usize, total_items: usize) -> usize {
    if total_items < 2 {
        return 1;
    }
    let hw = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let requested = if max_workers == 0 {
        if total_items < 8 {
            return 1;
        }
        hw
    } else {
        max_workers
    };
    requested.max(1).min(total_items)
}

fn spawn_worker_scoped<'scope, 'env, F, T>(
    scope: &'scope std::thread::Scope<'scope, 'env>,
    name: &str,
    f: F,
) -> std::thread::ScopedJoinHandle<'scope, T>
where
    F: FnOnce() -> T + Send + 'scope,
    T: Send + 'scope,
{
    std::thread::Builder::new()
        .name(name.to_string())
        .stack_size(WORKER_STACK_BYTES)
        .spawn_scoped(scope, f)
        .expect("spawn maple worker thread")
}

fn parallel_parse_polyglot_map<T, F>(
    inputs: &[(&'static str, Language<'static>, &str)],
    config: ParallelConfig,
    f: F,
) -> Vec<T>
where
    T: Send,
    F: Fn(usize, Result<Tree<'static>, ParseError>) -> T + Sync,
{
    if inputs.is_empty() {
        return Vec::new();
    }
    let lengths: Vec<usize> = inputs.iter().map(|(_, _, s)| s.len()).collect();
    let workers =
        choose_workers_for_lengths(&lengths, config.max_workers, config.min_bytes_per_worker);

    if workers <= 1 {
        let mut cache: HashMap<&'static str, Parser<'static>> = HashMap::new();
        return inputs
            .iter()
            .enumerate()
            .map(|(idx, &(lang_name, lang, src))| {
                let parser = cache
                    .entry(lang_name)
                    .or_insert_with(|| Parser::with_limits(lang, config.limits));
                f(idx, parser.parse(src))
            })
            .collect();
    }

    const LARGE_FILE_BYTES: usize = 8 * 1024;
    const MAX_SMALL_BATCH: usize = 4;

    let mut order: Vec<usize> = (0..lengths.len()).collect();
    order.sort_unstable_by(|&a, &b| lengths[b].cmp(&lengths[a]));
    let cursor = AtomicUsize::new(0);
    let n = order.len();
    let f_ref = &f;
    let order_ref = &order;
    let lengths_ref = &lengths;

    let buckets: Vec<Vec<(usize, T)>> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(workers);
        for _ in 0..workers {
            let cursor_ref = &cursor;
            handles.push(spawn_worker_scoped(scope, "maple-parse-lower", move || {
                let mut cache: HashMap<&'static str, Parser<'static>> = HashMap::new();
                let mut local = Vec::with_capacity(n / workers + 4);
                loop {
                    let cur = cursor_ref.load(Ordering::Relaxed);
                    if cur >= n {
                        break;
                    }
                    let head_len = lengths_ref[order_ref[cur]];
                    let batch = if head_len >= LARGE_FILE_BYTES {
                        1
                    } else {
                        ((n - cur) / (workers * 2)).clamp(1, MAX_SMALL_BATCH)
                    };
                    let start = cursor_ref.fetch_add(batch, Ordering::Relaxed);
                    if start >= n {
                        break;
                    }
                    let end = (start + batch).min(n);
                    for &idx in &order_ref[start..end] {
                        let (lang_name, lang, src) = inputs[idx];
                        let parser = cache
                            .entry(lang_name)
                            .or_insert_with(|| Parser::with_limits(lang, config.limits));
                        local.push((idx, f_ref(idx, parser.parse(src))));
                    }
                }
                local
            }));
        }
        handles
            .into_iter()
            .map(|h| h.join().expect("parse/lower worker panicked"))
            .collect()
    });

    let mut slots: Vec<Option<T>> = (0..n).map(|_| None).collect();
    for bucket in buckets {
        for (idx, item) in bucket {
            slots[idx] = Some(item);
        }
    }
    slots
        .into_iter()
        .map(|o| o.expect("every input item processed"))
        .collect()
}

// -----------------------------------------------------------------------------
// Language Detection, Path Walking & Span Resolution Helpers
// -----------------------------------------------------------------------------

fn collect_files(path: &Path, config: &ScanConfig, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if path.is_file() {
        out.push(path.to_path_buf());
        return Ok(());
    }
    let read_dir = fs::read_dir(path)
        .map_err(|e| format!("failed to read directory '{}': {e}", path.display()))?;
    for entry in read_dir {
        let entry = entry.map_err(|e| e.to_string())?;
        let p = entry.path();
        let file_name = entry.file_name();
        let name = file_name.to_string_lossy();
        if p.is_dir() {
            if config.skip_dirs.iter().any(|s| s == name.as_ref()) {
                continue;
            }
            collect_files(&p, config, out)?;
        } else if p.is_file() {
            out.push(p);
        }
    }
    Ok(())
}

fn detect_language_from_path(path: &Path) -> Option<&'static str> {
    if let Some(lang) = Language::name_for_path(path) {
        return Some(lang);
    }
    let fname = path.file_name()?.to_string_lossy();
    let lower_name = fname.to_ascii_lowercase();
    if lower_name == "dockerfile"
        || lower_name.starts_with("dockerfile.")
        || lower_name.ends_with(".dockerfile")
    {
        return Some("dockerfile");
    }
    let ext = path.extension()?.to_string_lossy().to_ascii_lowercase();
    match ext.as_str() {
        "py" | "pyw" | "pyi" => Some("python"),
        "js" | "mjs" | "cjs" | "jsx" => Some("javascript"),
        "ts" | "mts" | "cts" | "tsx" => Some("typescript"),
        "java" => Some("java"),
        "cs" => Some("csharp"),
        "go" => Some("go"),
        "rs" => Some("rust"),
        "c" | "h" => Some("c"),
        "cc" | "cpp" | "cxx" | "hpp" | "hh" | "hxx" => Some("cpp"),
        "php" | "phtml" => Some("php"),
        "sh" | "bash" | "zsh" => Some("bash"),
        "rb" | "rake" => Some("ruby"),
        "kt" | "kts" => Some("kotlin"),
        "swift" => Some("swift"),
        "tf" | "tfvars" | "hcl" => Some("hcl"),
        "yml" | "yaml" => Some("yaml"),
        "json" => Some("json"),
        "toml" => Some("toml"),
        "html" | "htm" => Some("html"),
        "sql" => Some("sql"),
        "s" | "asm" => Some("asm"),
        _ => None,
    }
}

fn detect_language_from_shebang(source: &str) -> Option<&'static str> {
    let first = source.lines().next()?;
    let rest = first.strip_prefix("#!")?.trim();
    if rest.contains("python") {
        Some("python")
    } else if rest.contains("bash") || rest.ends_with("/sh") || rest.contains(" sh") {
        Some("bash")
    } else if rest.contains("node") {
        Some("javascript")
    } else if rest.contains("ruby") {
        Some("ruby")
    } else if rest.contains("php") {
        Some("php")
    } else {
        None
    }
}

#[inline]
fn resolve_effective_language(lang_name: &'static str, src: &str) -> &'static str {
    if lang_name == "php" && !src.contains("<?") {
        "php_only"
    } else {
        lang_name
    }
}

fn language_allowed(config: &ScanConfig, lang_name: &str) -> bool {
    match &config.languages {
        None => true,
        Some(allow) => allow
            .iter()
            .any(|a| a.eq_ignore_ascii_case(lang_name) || matches_lang_alias(a, lang_name)),
    }
}

fn matches_lang_alias(user_lang: &str, canonical: &str) -> bool {
    match user_lang.trim().to_ascii_lowercase().as_str() {
        "ts" | "tsx" => canonical == "typescript",
        "js" | "jsx" => canonical == "javascript",
        "py" => canonical == "python",
        "rb" => canonical == "ruby",
        "rs" => canonical == "rust",
        "cs" | "c#" => canonical == "csharp",
        "kt" => canonical == "kotlin",
        "sh" | "shell" => canonical == "bash",
        "tf" | "terraform" => canonical == "hcl",
        "yml" => canonical == "yaml",
        "docker" => canonical == "dockerfile",
        "php" => canonical == "php_only",
        "php_only" => canonical == "php",
        _ => false,
    }
}

fn is_sast_language(lang_name: &str) -> bool {
    matches!(
        lang_name,
        "python"
            | "javascript"
            | "typescript"
            | "java"
            | "csharp"
            | "go"
            | "rust"
            | "c"
            | "cpp"
            | "php"
            | "php_only"
            | "bash"
            | "ruby"
            | "kotlin"
            | "swift"
    )
}

fn is_polyglot_static_language(lang_name: &str) -> bool {
    matches!(lang_name, "html" | "sql" | "toml" | "json" | "asm")
}

fn should_run_iac(
    lang_name: &str,
    prefilter_mask: u64,
    run_cdk: bool,
    run_docker: bool,
    run_iac: bool,
) -> bool {
    match lang_name {
        "typescript" | "javascript" | "python" => run_cdk && (prefilter_mask & PF_MASK_CDK) != 0,
        "dockerfile" => run_docker,
        "hcl" | "yaml" | "json" => run_iac,
        _ => false,
    }
}

fn iac_rule_pack(rule_id: &str) -> RulePack {
    if rule_id.starts_with("MAPLE-CDK-") {
        RulePack::AwsCdk
    } else if rule_id.starts_with("MAPLE-DOCKER-") {
        RulePack::Dockerfile
    } else if rule_id.starts_with("MAPLE-ASM-")
        || rule_id.starts_with("MAPLE-HTML-")
        || rule_id.starts_with("MAPLE-SQL-")
        || rule_id.starts_with("MAPLE-CFG-")
    {
        RulePack::Sast
    } else {
        RulePack::Iac
    }
}

fn resolve_span(path: &str, line_offsets: &[u32], start_byte: u32, end_byte: u32) -> Location {
    let clamped_end = end_byte.max(start_byte);
    let (start_line, start_col) = byte_to_line_col(line_offsets, start_byte);
    let (end_line, end_col) = byte_to_line_col(line_offsets, clamped_end);
    Location {
        path: path.to_string(),
        start_line,
        start_col,
        end_line: end_line.max(start_line),
        end_col: if end_line == start_line {
            end_col.max(start_col)
        } else {
            end_col
        },
        start_byte,
        end_byte: clamped_end,
    }
}

fn byte_to_line_col(line_offsets: &[u32], byte_offset: u32) -> (u32, u32) {
    if line_offsets.is_empty() {
        return (1, 1);
    }
    let idx = match line_offsets.binary_search(&byte_offset) {
        Ok(i) => i,
        Err(ins) => ins.saturating_sub(1),
    };
    let line_start = line_offsets[idx];
    let line_1based = (idx as u32) + 1;
    let col_1based = byte_offset.saturating_sub(line_start) + 1;
    (line_1based, col_1based)
}

fn normalize_uri_path(raw: &str) -> String {
    let mut s = raw.replace('\\', "/");
    while let Some(stripped) = s.strip_prefix("./") {
        s = stripped.to_string();
    }
    s
}

fn maybe_expand_python_tabs(lang_name: &str, src: &str) -> Option<String> {
    if lang_name != "python" {
        return None;
    }
    let mut has_tab = false;
    let mut at_line_start = true;
    for &b in src.as_bytes() {
        if at_line_start {
            if b == b'\t' {
                has_tab = true;
                break;
            }
            if b != b' ' {
                at_line_start = false;
            }
        }
        if b == b'\n' {
            at_line_start = true;
        }
    }
    if !has_tab {
        return None;
    }
    let mut out = String::with_capacity(src.len() + src.len() / 8);
    let mut ls = true;
    for ch in src.chars() {
        if ls {
            if ch == '\t' {
                out.push_str("    ");
                continue;
            }
            if ch != ' ' {
                ls = false;
            }
        }
        if ch == '\n' {
            ls = true;
        }
        out.push(ch);
    }
    Some(out)
}
