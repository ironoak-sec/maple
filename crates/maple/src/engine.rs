//! Maple V2 polyglot SAST & IaC orchestration engine.
//!
//! Pipeline architecture:
//! 1. Recursive file discovery + parallel file reading on 8 MiB worker threads.
//! 2. Parallel Ironoak CST parsing (`Parser::with_limits`, per-worker reuse),
//!    assembly SIMD line indexing (`maple_runtime::index_lines`), assembly SIMD
//!    prefiltering (`maple_runtime::scan_bytes`), `ironoak-hir` + `maple-lower`
//!    Micro-IR compilation, unified IaC/CDK evaluation (`maple_verify::analyze_iac_file`),
//!    polyglot static checks (`maple_verify::analyze_polyglot_static_file`), and
//!    optional `.ioq` rule evaluation (`ironoak-ir`).
//! 3. Closed-world cross-file linking (`maple_lower::link_workspace`) + 3-pass
//!    assembly solver (`maple_runtime::{solve_cfg_summary_only_with_masks,
//!    compose_summaries, solve_cfg_with_masks}`):
//!    - Pass 1 (bottom-up topological order): leaf/local summary synthesis.
//!    - Pass 2 (assembly Kleene closure): transitive inter-procedural composition.
//!    - Pass 3 (parallel 8 MiB workers): final taint, CharSet128, typestate,
//!      bounds, memory-leak, and `maple-verify` grammar/path/URL verification.

use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use ironoak::{
    Error as ParseError, Language, Limits, ParallelConfig, Parser, Tree, choose_workers_for_lengths,
};
use ironoak_ir::{FileId, FileIr, WorkspaceIr, lower_tree};
use maple_abi::{
    ALL_SOURCE_BITS, HAZ_XSS, MAPLE_ERR_HIT_CAP, MAPLE_ERR_KEY_CAP, MAPLE_MAX_PARAMS,
    MAPLE_NO_BLOCK, MAPLE_NO_ORIGIN, MapleCharSet128, MapleFuncSummary, MapleHit, MapleNeedle,
    MapleSummaryEdge, OP_CALL_SUMMARY, OP_CHARSET_SINK, OP_INT_CHECK, OP_SINK, OP_TYPESTATE,
    TS_ALLOCATED, TS_FREED,
};
use maple_lower::{
    DirectFinding, LinkedWorkspace, LoweredFile, LoweredFunction, SinkMeta, link_workspace,
    lower_file, rule_by_id,
};
use maple_runtime::{
    SolverScratch, compose_summaries, index_lines, scan_bytes, solve_cfg_summary_only_with_masks,
    solve_cfg_with_masks,
};
use maple_verify::{
    DifferentialVerdict, EmbeddedLang, HoleConstraint, IacFinding, PathVerdict, UrlVerdict,
    all_iac_rules, all_polyglot_static_rules, analyze_iac_file, analyze_polyglot_static_file,
    detect_and_prove_embedded_shape, format_witness_chars, prove_differential_ast,
    prove_path_containment, prove_url_origin_invariance,
};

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

struct FileRecord {
    path: String,
    lang: &'static str,
    src: String,
    line_offsets: Vec<u32>,
}

struct ParsedWork {
    file_idx: usize,
    line_offsets: Vec<u32>,
    parse_ok: bool,
    lowered: Option<LoweredFile>,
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
                    lowered: None,
                    iac_findings: Vec::new(),
                    static_findings: Vec::new(),
                    ir_file: None,
                };
            };

            let lowered = if run_sast && is_sast_language(lang_name) {
                Some(lower_file(idx as u32, lang_name, path, &tree, src))
            } else {
                None
            };

            let mut iac_findings = if run_any_iac
                && should_run_iac(lang_name, prefilter_mask, run_cdk, run_docker, run_iac)
            {
                analyze_iac_file(lang_name, &tree, src)
            } else {
                Vec::new()
            };
            if run_iac && matches!(lang_name, "yaml" | "json" | "hcl") {
                for wf in maple_vm::evaluate_declarative_world(lang_name, src) {
                    if let Some(meta) = all_iac_rules().iter().find(|r| r.id == wf.rule_id) {
                        let (line, _) = byte_to_line_col(&line_offsets, wf.span.0);
                        iac_findings.push(IacFinding {
                            rule_id: meta.id,
                            cwe: meta.cwe,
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
                && let Some(vf) = maple_vm::analyze_raw_sql_payload(src)
            {
                let (line, _) = byte_to_line_col(&line_offsets, vf.span.0);
                static_findings.push(IacFinding {
                    rule_id: "maple/sqli",
                    cwe: "CWE-89",
                    severity: maple_verify::Severity::Critical,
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
                && let Some(vf) = maple_vm::analyze_raw_html_payload(src)
            {
                let (line, _) = byte_to_line_col(&line_offsets, vf.span.0);
                static_findings.push(IacFinding {
                    rule_id: "maple/xss",
                    cwe: "CWE-79",
                    severity: maple_verify::Severity::High,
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
                lowered,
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

    let mut lowered_files: Vec<LoweredFile> = Vec::new();
    let mut file_direct_findings: Vec<(usize, DirectFinding)> = Vec::new();
    let mut certified_safe_lines: HashSet<(String, &'static str, u32)> = HashSet::new();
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
        if let Some(mut lf) = work.lowered {
            for df in lf.direct_findings.drain(..) {
                file_direct_findings.push((fidx, df));
            }
            for (rid, (s0, _)) in lf.certified_safe.drain(..) {
                if let Some(rule) = rule_by_id(rid) {
                    let (line, _) = byte_to_line_col(&frec.line_offsets, s0);
                    certified_safe_lines.insert((frec.path.clone(), rule.id, line));
                }
            }
            lowered_files.push(lf);
        }
        if let Some(ir) = work.ir_file {
            ir_files.push(ir);
        }
    }

    // -------------------------------------------------------------------------
    // Phase 2: Whole-Repo Bi-Abductive IPC + Closed-World Linking & 3-Pass Solver
    // -------------------------------------------------------------------------
    if run_sast {
        for (fidx, df) in file_direct_findings {
            findings.push(direct_to_finding(&df, &files[fidx]));
        }

        // Collect compact Maple-MVM file summaries BEFORE `link_workspace` consumes `lowered_files`.
        let mut vm_summaries: Vec<maple_vm::VmFileSummary> =
            Vec::with_capacity(lowered_files.len());
        for lf in &mut lowered_files {
            if let Some(summary) = lf.vm_summary.take() {
                vm_summaries.push(summary);
            }
        }

        let mut ipc_edges = 0usize;
        if vm_summaries.len() >= 2 {
            let ipc_out = maple_vm::analyze_workspace_ipc(&vm_summaries);
            ipc_edges = ipc_out.resolved_edges;
            let mut ipc_finding_keys: HashSet<(String, &'static str, u32)> = HashSet::new();
            for ipcf in &ipc_out.findings {
                if let Some(finding) = ipc_to_finding(ipcf, &files) {
                    if let Some(rule) = rule_by_id(ipcf.rule_id) {
                        ipc_finding_keys.insert((
                            finding.location.path.clone(),
                            rule.id,
                            finding.location.start_line,
                        ));
                    }
                    findings.push(finding);
                }
            }
            for (fid, rid, (s0, _)) in ipc_out.certified_safe {
                if let Some(frec) = files.get(fid as usize)
                    && let Some(rule) = rule_by_id(rid)
                {
                    let (line, _) = byte_to_line_col(&frec.line_offsets, s0);
                    let key = (frec.path.clone(), rule.id, line);
                    if !ipc_finding_keys.contains(&key) {
                        certified_safe_lines.insert(key);
                    }
                }
            }
        }

        let linked = link_workspace(lowered_files);
        stats.functions_analyzed = linked.functions.len();
        stats.cross_file_edges = linked.edges.len() + ipc_edges;

        let (sast_findings, sec_suppressed, sec_verified) =
            run_three_pass_solver(&linked, &files, config.max_workers);
        stats.secondary_suppressed += sec_suppressed;
        stats.secondary_verified += sec_verified;
        for f in sast_findings {
            if !certified_safe_lines.is_empty()
                && certified_safe_lines.contains(&(
                    f.location.path.clone(),
                    f.rule_id.as_str(),
                    f.location.start_line,
                ))
            {
                stats.secondary_suppressed += 1;
                continue;
            }
            findings.push(f);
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

    stats.elapsed_ms = started.elapsed().as_millis() as u64;
    Ok(ScanReport {
        target: target_label.to_string(),
        findings,
        stats,
    })
}

// -----------------------------------------------------------------------------
// 3-Pass Assembly Inter-Procedural Solver + `maple-verify` Provers
// -----------------------------------------------------------------------------

fn run_three_pass_solver(
    linked: &LinkedWorkspace,
    files: &[FileRecord],
    max_workers: usize,
) -> (Vec<Finding>, usize, usize) {
    let n_funcs = linked.functions.len();
    if n_funcs == 0 {
        return (Vec::new(), 0, 0);
    }

    let mut summaries: Vec<MapleFuncSummary> = linked
        .functions
        .iter()
        .map(|f| MapleFuncSummary {
            num_params: f.num_params.min(MAPLE_MAX_PARAMS as u32),
            ..MapleFuncSummary::default()
        })
        .collect();

    // Pass 1: Bottom-up topological summary extraction (callees before callers)
    let topo_order = compute_bottom_up_order(n_funcs, &linked.edges);
    let mut scratch = SolverScratch::new();
    for fn_idx in topo_order {
        let func = &linked.functions[fn_idx];
        if func.blocks.is_empty() || func.num_vars == 0 {
            continue;
        }
        let mut out_sum = summaries[fn_idx];
        if solve_summary_with_retry(func, &summaries, &mut scratch, &mut out_sum).is_ok() {
            summaries[fn_idx] = out_sum;
        }
    }

    // Pass 2: Assembly Kleene transitive inter-procedural summary composition
    let _ = compose_summaries(&linked.edges, &mut summaries);

    // Pass 3: Final verification (parallel over non-test functions on 8 MiB workers)
    let work_indices: Vec<usize> = (0..n_funcs)
        .filter(|&i| !linked.functions[i].is_test)
        .collect();
    if work_indices.is_empty() {
        return (Vec::new(), 0, 0);
    }

    let workers = effective_workers(max_workers, work_indices.len());
    if workers <= 1 || work_indices.len() < 16 {
        let mut out = Vec::new();
        let mut sup = 0usize;
        let mut ver = 0usize;
        for fn_idx in work_indices {
            analyze_function_final(
                fn_idx,
                linked,
                &summaries,
                files,
                &mut scratch,
                &mut out,
                &mut sup,
                &mut ver,
            );
        }
        return (out, sup, ver);
    }

    let chunk_size = work_indices.len().div_ceil(workers);
    let summaries_ref = &summaries;
    let partials: Vec<(Vec<Finding>, usize, usize)> = std::thread::scope(|scope| {
        let handles: Vec<_> = work_indices
            .chunks(chunk_size)
            .map(|chunk| {
                spawn_worker_scoped(scope, "maple-solve-pass3", move || {
                    let mut local_scratch = SolverScratch::new();
                    let mut local_findings = Vec::new();
                    let mut local_sup = 0usize;
                    let mut local_ver = 0usize;
                    for &fn_idx in chunk {
                        analyze_function_final(
                            fn_idx,
                            linked,
                            summaries_ref,
                            files,
                            &mut local_scratch,
                            &mut local_findings,
                            &mut local_sup,
                            &mut local_ver,
                        );
                    }
                    (local_findings, local_sup, local_ver)
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("pass-3 solver worker panicked"))
            .collect()
    });

    let mut all_findings = Vec::new();
    let mut total_sup = 0usize;
    let mut total_ver = 0usize;
    for (f, s, v) in partials {
        all_findings.extend(f);
        total_sup += s;
        total_ver += v;
    }
    (all_findings, total_sup, total_ver)
}

/// Computes a bottom-up postorder traversal (callees before callers) over the
/// call graph so Pass 1 summarizes leaf functions before their callers.
fn compute_bottom_up_order(n_funcs: usize, edges: &[MapleSummaryEdge]) -> Vec<usize> {
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n_funcs];
    for e in edges {
        let caller = e.caller_idx as usize;
        let callee = e.callee_idx as usize;
        if caller < n_funcs && callee < n_funcs && caller != callee {
            adj[caller].push(callee);
        }
    }

    let mut visited = vec![false; n_funcs];
    let mut order = Vec::with_capacity(n_funcs);
    let mut stack: Vec<(usize, usize)> = Vec::new();

    for start in 0..n_funcs {
        if visited[start] {
            continue;
        }
        visited[start] = true;
        stack.push((start, 0));
        while let Some((node, next_edge)) = stack.last_mut() {
            let u = *node;
            if *next_edge < adj[u].len() {
                let v = adj[u][*next_edge];
                *next_edge += 1;
                if !visited[v] {
                    visited[v] = true;
                    stack.push((v, 0));
                }
            } else {
                stack.pop();
                order.push(u);
            }
        }
    }
    order
}

fn solve_summary_with_retry(
    func: &LoweredFunction,
    summaries: &[MapleFuncSummary],
    scratch: &mut SolverScratch,
    out_summary: &mut MapleFuncSummary,
) -> Result<(), i32> {
    let mut key_cap = scratch.key_table().len().max(256);
    loop {
        match solve_cfg_summary_only_with_masks(
            &func.blocks,
            &func.insts,
            func.num_vars as usize,
            summaries,
            &func.charset_masks,
            0,
            scratch,
            Some(out_summary),
        ) {
            Ok(_) => return Ok(()),
            Err(MAPLE_ERR_KEY_CAP) if key_cap < 4096 => {
                key_cap *= 2;
                scratch.set_key_cap(key_cap);
            }
            Err(code) => return Err(code),
        }
    }
}

fn solve_final_with_retry(
    func: &LoweredFunction,
    summaries: &[MapleFuncSummary],
    scratch: &mut SolverScratch,
) -> Result<(), i32> {
    let mut key_cap = scratch.key_table().len().max(256);
    let mut hit_cap = 1024usize;
    loop {
        match solve_cfg_with_masks(
            &func.blocks,
            &func.insts,
            func.num_vars as usize,
            summaries,
            &func.charset_masks,
            0,
            scratch,
            None,
        ) {
            Ok(_) => return Ok(()),
            Err(MAPLE_ERR_KEY_CAP) if key_cap < 4096 => {
                key_cap *= 2;
                scratch.set_key_cap(key_cap);
            }
            Err(MAPLE_ERR_HIT_CAP) if hit_cap < 65536 => {
                hit_cap *= 2;
                scratch.set_hit_cap(hit_cap);
            }
            Err(code) => return Err(code),
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_function_final(
    fn_idx: usize,
    linked: &LinkedWorkspace,
    summaries: &[MapleFuncSummary],
    files: &[FileRecord],
    scratch: &mut SolverScratch,
    out: &mut Vec<Finding>,
    suppressed: &mut usize,
    verified: &mut usize,
) {
    let func = &linked.functions[fn_idx];
    let Some(frec) = files.get(func.file_id as usize) else {
        return;
    };

    // Emit direct posture/crypto/secret/template findings for this function
    for df in &func.direct_findings {
        out.push(direct_to_finding(df, frec));
    }

    if func.blocks.is_empty() || func.num_vars == 0 {
        return;
    }

    if solve_final_with_retry(func, summaries, scratch).is_err() {
        return;
    }

    // Copy hits out so we can query `scratch` freely during verification
    let hits: Vec<MapleHit> = scratch.hits().to_vec();
    let mut hit_insts: HashSet<u32> = HashSet::with_capacity(hits.len());

    for hit in &hits {
        let Some(inst) = func.insts.get(hit.inst_idx as usize) else {
            continue;
        };

        // Filter non-source parameter-summary placeholders on dataflow sinks
        if matches!(inst.op, OP_SINK | OP_CHARSET_SINK | OP_CALL_SUMMARY)
            && (hit.taint_mask & ALL_SOURCE_BITS) == 0
        {
            continue;
        }

        hit_insts.insert(hit.inst_idx);

        // Secondary verification via `maple-verify` when `SinkMeta` is present
        let mut extra_detail: Option<String> = None;
        let mut confidence = Confidence::High;

        if let Some(meta) = func.sink_meta.get(&hit.inst_idx) {
            match verify_sink_meta(func, meta, Some(hit), scratch) {
                VerifyDecision::Suppress => {
                    *suppressed += 1;
                    continue;
                }
                VerifyDecision::Confirm(detail) => {
                    *verified += 1;
                    extra_detail = Some(detail);
                    confidence = Confidence::High;
                }
                VerifyDecision::KeepUnverified => {
                    confidence = Confidence::Medium;
                }
            }
        } else if matches!(inst.op, OP_TYPESTATE | OP_INT_CHECK) {
            confidence = Confidence::High;
        }

        if let Some(finding) = hit_to_finding(
            fn_idx,
            func,
            hit,
            inst.op,
            linked,
            files,
            frec,
            confidence,
            extra_detail.as_deref(),
        ) {
            out.push(finding);
        }
    }

    // Wrong-slot HTML sanitizer bypass check: even if `html.escape` cleared `HAZ_XSS`
    // so `OP_SINK` did not fire, check whether a tainted HTML-escaped value landed in
    // an executable nested JS/URI slot (e.g. `<a href="html.escape(x)">` or `<script>`).
    for (&inst_idx, meta) in &func.sink_meta {
        if hit_insts.contains(&inst_idx)
            || meta.rule_id != 3
            || meta.secondary_lang != Some("html")
            || meta.holes.is_empty()
        {
            continue;
        }
        let Some(tpl) = meta.template.as_deref() else {
            continue;
        };
        let Some(b_idx) = block_containing_inst(func, inst_idx) else {
            continue;
        };
        if scratch.block_reach().get(b_idx).copied().unwrap_or(0) == 0 {
            continue;
        }

        let mut holes = Vec::with_capacity(meta.holes.len());
        let mut origin_inst = MAPLE_NO_ORIGIN;
        let mut sample_taint = 0u64;
        for &(hole_id, var_id) in &meta.holes {
            let Some(slot) = scratch.block_out_slot(b_idx, var_id) else {
                continue;
            };
            if (slot.taint & ALL_SOURCE_BITS) != 0 && !slot.charset.is_empty() {
                if origin_inst == MAPLE_NO_ORIGIN {
                    origin_inst = scratch
                        .origins()
                        .get(var_id as usize)
                        .copied()
                        .unwrap_or(MAPLE_NO_ORIGIN);
                    sample_taint = slot.taint;
                }
                holes.push(HoleConstraint {
                    hole_id,
                    var_id,
                    taint_mask: slot.taint | HAZ_XSS,
                    charset: slot.charset,
                    trailing_only_nl: meta.trailing_only_nl,
                });
            }
        }
        if holes.is_empty() {
            continue;
        }

        if let DifferentialVerdict::AstMutated {
            slot_description,
            witness_chars,
            ..
        } = prove_differential_ast(EmbeddedLang::Html, tpl, &holes)
        {
            *verified += 1;
            let detail = format!(
                "HTML Differential AST prover confirmed wrong-slot XSS bypass in {slot_description} (surviving chars: {})",
                format_witness_chars(witness_chars)
            );
            let synth_hit = MapleHit {
                rule_id: 3,
                inst_idx,
                var_id: holes[0].var_id as u32,
                origin_inst,
                taint_mask: sample_taint | HAZ_XSS,
                sink_mask: HAZ_XSS,
                charset_lo: holes[0].charset.lo,
                charset_hi: holes[0].charset.hi,
            };
            if let Some(finding) = hit_to_finding(
                fn_idx,
                func,
                &synth_hit,
                OP_SINK,
                linked,
                files,
                frec,
                Confidence::High,
                Some(&detail),
            ) {
                out.push(finding);
            }
        }
    }

    // Theorem 2: Zero-catalog embedded-sink verification via Ironoak differential AST provers
    // (`detect_and_prove_embedded_shape`) on unresolved external calls carrying dynamic SQL/HTML/Bash templates.
    for zs in &func.zero_catalog_sinks {
        if hit_insts.contains(&zs.call_inst_idx) || zs.holes.is_empty() {
            continue;
        }
        let Some(b_idx) = block_containing_inst(func, zs.call_inst_idx) else {
            continue;
        };
        if scratch.block_reach().get(b_idx).copied().unwrap_or(0) == 0 {
            continue;
        }

        let mut holes = Vec::with_capacity(zs.holes.len());
        let mut any_tainted = false;
        for &(hole_id, var_id) in &zs.holes {
            let Some(slot) = scratch.block_out_slot(b_idx, var_id) else {
                continue;
            };
            if (slot.taint & ALL_SOURCE_BITS) != 0 && !slot.charset.is_empty() {
                any_tainted = true;
                holes.push(HoleConstraint {
                    hole_id,
                    var_id,
                    taint_mask: slot.taint,
                    charset: slot.charset,
                    trailing_only_nl: zs.trailing_only_nl,
                });
            }
        }
        if !any_tainted {
            continue;
        }

        if let Some(DifferentialVerdict::AstMutated {
            lang,
            var_id,
            slot_description,
            witness_chars,
            ..
        }) = detect_and_prove_embedded_shape(&zs.template, &zs.const_skeleton, &holes)
        {
            *verified += 1;
            let origin_inst = scratch
                .origins()
                .get(var_id as usize)
                .copied()
                .unwrap_or(MAPLE_NO_ORIGIN);
            let hole_slot = scratch.block_out_slot(b_idx, var_id);
            let sample_taint = hole_slot.map_or(0, |s| s.taint);
            let sample_cs = hole_slot.map_or(MapleCharSet128::ALL, |s| s.charset);
            let detail = format!(
                "{} Zero-Catalog Differential AST prover confirmed breakout in {slot_description} (surviving chars: {})",
                lang.lang_name().to_ascii_uppercase(),
                format_witness_chars(witness_chars)
            );
            let synth_hit = MapleHit {
                rule_id: lang.rule_id(),
                inst_idx: zs.call_inst_idx,
                var_id: var_id as u32,
                origin_inst,
                taint_mask: sample_taint,
                sink_mask: lang.hazard_bit(),
                charset_lo: sample_cs.lo,
                charset_hi: sample_cs.hi,
            };
            if let Some(finding) = hit_to_finding(
                fn_idx,
                func,
                &synth_hit,
                OP_SINK,
                linked,
                files,
                frec,
                Confidence::High,
                Some(&detail),
            ) {
                out.push(finding);
            }
        }
    }

    // Memory leak check (`rule_id = 29`): check `TS_ALLOCATED` surviving to any
    // reachable exit block without `TS_FREED`.
    if !func.has_leak_check_vars.is_empty() {
        let reach = scratch.block_reach();
        let exit_blocks: Vec<usize> = func
            .blocks
            .iter()
            .enumerate()
            .filter(|&(b, blk)| {
                reach.get(b).copied().unwrap_or(0) != 0
                    && blk.succ_true == MAPLE_NO_BLOCK
                    && blk.succ_false == MAPLE_NO_BLOCK
            })
            .map(|(b, _)| b)
            .collect();

        for &(var_id, alloc_span) in &func.has_leak_check_vars {
            let leaked = exit_blocks.iter().any(|&b| {
                scratch.block_out_slot(b, var_id).is_some_and(|slot| {
                    (slot.taint & TS_ALLOCATED) != 0 && (slot.taint & TS_FREED) == 0
                })
            });
            if leaked {
                let df = DirectFinding {
                    rule_id: 29,
                    span: alloc_span,
                    message: format!(
                        "Heap allocation in `{}` can reach function exit without being freed.",
                        func.qualified_name
                    ),
                };
                out.push(direct_to_finding(&df, frec));
            }
        }
    }
}

enum VerifyDecision {
    Suppress,
    Confirm(String),
    KeepUnverified,
}

fn verify_sink_meta(
    func: &LoweredFunction,
    meta: &SinkMeta,
    hit: Option<&MapleHit>,
    scratch: &SolverScratch,
) -> VerifyDecision {
    let Some(tpl) = meta.template.as_deref() else {
        return VerifyDecision::KeepUnverified;
    };
    if meta.holes.is_empty() {
        return VerifyDecision::KeepUnverified;
    }
    let Some(hit) = hit else {
        return VerifyDecision::KeepUnverified;
    };
    let Some(b_idx) = block_containing_inst(func, hit.inst_idx) else {
        return VerifyDecision::KeepUnverified;
    };

    let holes = build_hole_constraints(meta, b_idx, hit, scratch);
    if holes.is_empty() {
        return VerifyDecision::KeepUnverified;
    }

    if meta.rule_id == 4 {
        return match prove_path_containment(tpl, &holes) {
            PathVerdict::PathInvariant { .. } => VerifyDecision::Suppress,
            PathVerdict::PathEscapable { detail, .. } => VerifyDecision::Confirm(detail),
            PathVerdict::Inconclusive => VerifyDecision::KeepUnverified,
        };
    }

    if meta.rule_id == 5 || meta.rule_id == 11 {
        return match prove_url_origin_invariance(tpl, &holes, meta.rule_id) {
            UrlVerdict::OriginInvariant { .. } => VerifyDecision::Suppress,
            UrlVerdict::OriginMutable { detail, .. } => VerifyDecision::Confirm(detail),
            UrlVerdict::Inconclusive => VerifyDecision::KeepUnverified,
        };
    }

    if meta.rule_id == 9 {
        return verify_xpath_quoted_slots(tpl, &holes);
    }

    if let Some(sl) = meta.secondary_lang
        && let Some(elang) = EmbeddedLang::from_name(sl)
    {
        return match prove_differential_ast(elang, tpl, &holes) {
            DifferentialVerdict::AstInvariant { .. } => VerifyDecision::Suppress,
            DifferentialVerdict::AstMutated {
                slot_description,
                witness_chars,
                ..
            } => VerifyDecision::Confirm(format!(
                "{} Differential AST prover confirmed breakout in {slot_description} (surviving chars: {})",
                elang.lang_name().to_ascii_uppercase(),
                format_witness_chars(witness_chars)
            )),
            DifferentialVerdict::Inconclusive => VerifyDecision::KeepUnverified,
        };
    }

    VerifyDecision::KeepUnverified
}

/// W3C XPath 1.0/2.0/3.1 quoted string literal verifier: XPath string literals (`'...'` and
/// `"..."`) have NO backslash escape sequences, so a hole strictly inside a closed `'...'`
/// (respectively `"..."`) is syntax-invariant iff its solved `MapleCharSet128` excludes `'`
/// (respectively `"`). Unquoted slots (e.g. `[@id=__MAPLE_H0__]`) or mismatched quotes ALWAYS fire.
fn verify_xpath_quoted_slots(tpl: &str, holes: &[HoleConstraint]) -> VerifyDecision {
    let bytes = tpl.as_bytes();
    let mut i = 0usize;
    let mut quote: Option<u8> = None;
    let mut seen_holes = 0usize;
    let mut saw_tainted = false;

    while i < bytes.len() {
        if bytes[i..].starts_with(b"__MAPLE_H") {
            let mut j = i + 9;
            let num_start = j;
            while j < bytes.len() && bytes[j].is_ascii_digit() {
                j += 1;
            }
            if j > num_start
                && j + 2 <= bytes.len()
                && &bytes[j..j + 2] == b"__"
                && let Ok(hid) = tpl[num_start..j].parse::<u8>()
            {
                if let Some(hole) = holes.iter().find(|h| h.hole_id == hid) {
                    seen_holes += 1;
                    if (hole.taint_mask & ALL_SOURCE_BITS) != 0 {
                        saw_tainted = true;
                        match quote {
                            Some(q) if !hole.charset.contains_byte(q) => {}
                            _ => return VerifyDecision::KeepUnverified,
                        }
                    }
                }
                i = j + 2;
                continue;
            }
        }
        let b = bytes[i];
        if b == b'\'' || b == b'"' {
            match quote {
                None => quote = Some(b),
                Some(q) if q == b => quote = None,
                Some(_) => {}
            }
        }
        i += 1;
    }

    if quote.is_none() && saw_tainted && seen_holes >= holes.len() {
        VerifyDecision::Suppress
    } else {
        VerifyDecision::KeepUnverified
    }
}

fn build_hole_constraints(
    meta: &SinkMeta,
    b_idx: usize,
    hit: &MapleHit,
    scratch: &SolverScratch,
) -> Vec<HoleConstraint> {
    let mut holes = Vec::with_capacity(meta.holes.len());
    for &(hole_id, var_id) in &meta.holes {
        let (taint_mask, charset) = if hit.var_id == var_id as u32 {
            (
                hit.taint_mask,
                MapleCharSet128 {
                    lo: hit.charset_lo,
                    hi: hit.charset_hi,
                },
            )
        } else if let Some(slot) = scratch.block_out_slot(b_idx, var_id) {
            (slot.taint, slot.charset)
        } else {
            continue;
        };
        holes.push(HoleConstraint {
            hole_id,
            var_id,
            taint_mask,
            charset,
            trailing_only_nl: meta.trailing_only_nl,
        });
    }
    holes
}

fn block_containing_inst(func: &LoweredFunction, inst_idx: u32) -> Option<usize> {
    func.blocks
        .iter()
        .position(|b| inst_idx >= b.inst_start && inst_idx < b.inst_start + b.inst_len)
}

// -----------------------------------------------------------------------------
// Finding & Trace Construction
// -----------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
fn hit_to_finding(
    fn_idx: usize,
    func: &LoweredFunction,
    hit: &MapleHit,
    op: u8,
    linked: &LinkedWorkspace,
    files: &[FileRecord],
    frec: &FileRecord,
    confidence: Confidence,
    extra_detail: Option<&str>,
) -> Option<Finding> {
    let meta = rule_by_id(hit.rule_id)?;
    let (sb, eb) = func
        .inst_spans
        .get(hit.inst_idx as usize)
        .copied()
        .unwrap_or(func.span);
    let loc = resolve_span(&frec.path, &frec.line_offsets, sb, eb);
    let snippet = extract_snippet(&frec.src, &frec.line_offsets, loc.start_line);

    let mut trace = Vec::new();
    if hit.origin_inst != MAPLE_NO_ORIGIN
        && hit.origin_inst != hit.inst_idx
        && let Some(&(osb, oeb)) = func.inst_spans.get(hit.origin_inst as usize)
    {
        let oloc = resolve_span(&frec.path, &frec.line_offsets, osb, oeb);
        let osnip = extract_snippet(&frec.src, &frec.line_offsets, oloc.start_line);
        trace.push(TaintStepRecord {
            location: oloc,
            message: format!(
                "{} originates in `{}`",
                describe_source_bits(hit.taint_mask),
                func.qualified_name
            ),
            snippet: (!osnip.is_empty()).then_some(osnip),
        });
    }

    let mut message = match op {
        OP_TYPESTATE => format!(
            "{} detected in `{}`.",
            meta.description.trim_end_matches('.'),
            func.qualified_name
        ),
        OP_INT_CHECK => format!(
            "{} detected in `{}`.",
            meta.description.trim_end_matches('.'),
            func.qualified_name
        ),
        OP_CALL_SUMMARY => {
            if let Some(&callee_idx) = linked.resolved_calls.get(&(fn_idx as u32, hit.inst_idx))
                && let Some(callee) = linked.functions.get(callee_idx as usize)
            {
                trace.push(TaintStepRecord {
                    location: loc.clone(),
                    message: format!(
                        "tainted {} passed to `{}`",
                        describe_source_bits(hit.taint_mask),
                        callee.qualified_name
                    ),
                    snippet: (!snippet.is_empty()).then_some(snippet.clone()),
                });
                if let Some(cfrec) = files.get(callee.file_id as usize) {
                    let cloc = resolve_span(
                        &cfrec.path,
                        &cfrec.line_offsets,
                        callee.span.0,
                        callee.span.1,
                    );
                    let csnip = extract_snippet(&cfrec.src, &cfrec.line_offsets, cloc.start_line);
                    trace.push(TaintStepRecord {
                        location: cloc,
                        message: format!(
                            "flows into {} sink inside `{}`",
                            meta.name, callee.qualified_name
                        ),
                        snippet: (!csnip.is_empty()).then_some(csnip),
                    });
                }
                format!(
                    "Untrusted {} flows from `{}` into `{}` ({}).",
                    describe_source_bits(hit.taint_mask),
                    func.qualified_name,
                    callee.qualified_name,
                    meta.name
                )
            } else {
                format!(
                    "Untrusted {} reaches {} sink via inter-procedural call in `{}`.",
                    describe_source_bits(hit.taint_mask),
                    meta.name,
                    func.qualified_name
                )
            }
        }
        _ => format!(
            "Untrusted {} reaches {} sink in `{}`.",
            describe_source_bits(hit.taint_mask),
            meta.name,
            func.qualified_name
        ),
    };

    if let Some(detail) = extra_detail {
        message.push(' ');
        message.push_str(detail);
    }

    if !trace.is_empty() && op != OP_CALL_SUMMARY {
        trace.push(TaintStepRecord {
            location: loc.clone(),
            message: format!("reaches {} sink in `{}`", meta.name, func.qualified_name),
            snippet: (!snippet.is_empty()).then_some(snippet.clone()),
        });
    }

    Some(Finding {
        rule_id: meta.id.to_string(),
        rule_name: meta.name.to_string(),
        cwe: meta.cwe.to_string(),
        severity: Severity::from_sast_str(meta.severity),
        confidence,
        pack: RulePack::Sast,
        language: func.language,
        location: loc,
        message,
        remediation: sast_remediation(meta.rule_id).to_string(),
        snippet,
        trace,
    })
}

fn direct_to_finding(df: &DirectFinding, frec: &FileRecord) -> Finding {
    let meta = rule_by_id(df.rule_id);
    let rule_id = meta.map_or_else(
        || format!("maple/rule-{}", df.rule_id),
        |m| m.id.to_string(),
    );
    let rule_name = meta.map_or("Security Violation", |m| m.name).to_string();
    let cwe = meta.map_or("", |m| m.cwe).to_string();
    let severity = meta.map_or(Severity::Medium, |m| Severity::from_sast_str(m.severity));
    let loc = resolve_span(&frec.path, &frec.line_offsets, df.span.0, df.span.1);
    let snippet = extract_snippet(&frec.src, &frec.line_offsets, loc.start_line);

    Finding {
        rule_id,
        rule_name,
        cwe,
        severity,
        confidence: Confidence::High,
        pack: RulePack::Sast,
        language: frec.lang,
        location: loc,
        message: df.message.clone(),
        remediation: sast_remediation(df.rule_id).to_string(),
        snippet,
        trace: Vec::new(),
    }
}

fn ipc_to_finding(ipcf: &maple_vm::IpcFinding, files: &[FileRecord]) -> Option<Finding> {
    let frec = files.get(ipcf.file_id as usize)?;
    let meta = rule_by_id(ipcf.rule_id);
    let rule_id = meta.map_or_else(
        || format!("maple/rule-{}", ipcf.rule_id),
        |m| m.id.to_string(),
    );
    let rule_name = meta
        .map_or("Cross-File Security Violation", |m| m.name)
        .to_string();
    let cwe = meta.map_or("", |m| m.cwe).to_string();
    let severity = meta.map_or(Severity::High, |m| Severity::from_sast_str(m.severity));
    let loc = resolve_span(&frec.path, &frec.line_offsets, ipcf.span.0, ipcf.span.1);
    let snippet = extract_snippet(&frec.src, &frec.line_offsets, loc.start_line);

    let mut trace = Vec::with_capacity(ipcf.trace.len());
    for (step_fid, (s0, s1), desc) in &ipcf.trace {
        if let Some(sfrec) = files.get(*step_fid as usize) {
            let sloc = resolve_span(&sfrec.path, &sfrec.line_offsets, *s0, *s1);
            let ssnip = extract_snippet(&sfrec.src, &sfrec.line_offsets, sloc.start_line);
            trace.push(TaintStepRecord {
                location: sloc,
                message: desc.clone(),
                snippet: (!ssnip.is_empty()).then_some(ssnip),
            });
        }
    }

    Some(Finding {
        rule_id,
        rule_name,
        cwe,
        severity,
        confidence: Confidence::High,
        pack: RulePack::Sast,
        language: frec.lang,
        location: loc,
        message: ipcf.message.clone(),
        remediation: sast_remediation(ipcf.rule_id).to_string(),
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

fn describe_source_bits(taint: u64) -> &'static str {
    if (taint & maple_abi::BIT_HTTP_PARAM) != 0 {
        "HTTP parameter"
    } else if (taint & maple_abi::BIT_HTTP_HEADER) != 0 {
        "HTTP header"
    } else if (taint & maple_abi::BIT_HTTP_BODY) != 0 {
        "HTTP body"
    } else if (taint & maple_abi::BIT_HTTP_COOKIE) != 0 {
        "HTTP cookie"
    } else if (taint & maple_abi::BIT_CLI_ARG) != 0 {
        "CLI argument"
    } else if (taint & maple_abi::BIT_ENV_VAR) != 0 {
        "environment variable"
    } else if (taint & maple_abi::BIT_FILE_INPUT) != 0 {
        "file input"
    } else if (taint & maple_abi::BIT_IPC_NET) != 0 {
        "network input"
    } else {
        "external input"
    }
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
