//! Core Maple polyglot SAST orchestration engine.
//!
//! Pipeline architecture:
//! 1. Recursive file discovery with deterministic ordering and SARIF-clean relative URIs.
//! 2. Single-pass parallel Ironoak CST parsing (`ironoak::parse_polyglot_map`) combined with:
//!    - Hand-written NEON/SSE2 assembly line indexing (`maple_runtime::index_lines`)
//!    - Hand-written NEON/SSE2 SIMD multi-needle prefiltering (`maple_runtime::scan_bytes`)
//!    - Polyglot Micro-IR lowering (`maple_lower::lower_file`)
//!    - Unified imperative + declarative IaC property-graph evaluation (`maple_verify::analyze_iac_file`)
//!    - Optional `ironoak-ir` lowering for user `.ioq` rules
//! 3. Zero-build cross-file call-graph linking (`maple_lower::link_workspace`).
//! 4. 3-pass assembly inter-procedural taint & constant-folding solver:
//!    - Pass 1 (bottom-up over Tarjan SCC `topo_order`): `maple_runtime::solve_cfg` summary extraction
//!    - Pass 2: `maple_runtime::compose_summaries` transitive Kleene bit-matrix closure
//!    - Pass 3: `maple_runtime::solve_cfg` final hit collection with reusable `SolverScratch`
//! 5. Secondary Ironoak assembly AST sink verification (`maple_verify::secondary::{verify_sql_sink, verify_html_sink, verify_bash_sink}`)
//!    for false-positive suppression and HTML escape-bypass detection.

use std::cmp::Reverse;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use ironoak::{Language, Limits, ParallelConfig, parse_polyglot_map};
use ironoak_ir::{FileId, FileIr, WorkspaceIr, lower_tree};
use maple_abi::{
    ALL_SOURCE_BITS, ALL_TYPESTATE_BITS, MAPLE_ERR_HIT_CAP, MAPLE_ERR_KEY_CAP, MAPLE_MAX_PARAMS,
    MAPLE_NO_ORIGIN, MapleBlock, MapleCharSet128, MapleFuncSummary, MapleInst, MapleNeedle,
    OP_CALL_SUMMARY, OP_SINK,
};
use maple_lower::{
    LinkedWorkspace, LoweredFile, LoweredFunction, link_workspace, lower_file_with_properties,
    rule_by_id,
};
use maple_runtime::{
    SolverScratch, compose_summaries, index_lines, scan_bytes, solve_cfg_summary_only_with_masks,
    solve_cfg_with_masks,
};
use maple_verify::{
    IacFinding, SinkVerdict, all_iac_rules, all_polyglot_static_rules, analyze_iac_file,
    analyze_polyglot_static_file, default_required_charset_for_rule, format_witness_chars,
    verify_bash_sink, verify_html_sink, verify_sql_sink,
};

use crate::ioq::evaluate_ioq_rules;
use crate::{
    Confidence, Finding, Location, RulePack, ScanConfig, ScanReport, ScanStats, Severity,
    TaintStepRecord, sast_remediation,
};

// -----------------------------------------------------------------------------
// SIMD Multi-Needle Prefilter Table (`maple_runtime::scan_bytes`)
// -----------------------------------------------------------------------------

const PF_BIT_CDK: u8 = 0;
const PF_BIT_DOCKER: u8 = 1;
const PF_BIT_HCL: u8 = 2;
const PF_BIT_K8S_CFN: u8 = 3;
const PF_BIT_SECRET_CRYPTO: u8 = 4;
const PF_BIT_SINKS: u8 = 5;

const PF_MASK_CDK: u64 = 1u64 << PF_BIT_CDK;

const PREFILTER_NEEDLES: &[MapleNeedle] = &[
    // AWS CDK v2 (TypeScript / JavaScript / Python)
    MapleNeedle::new(b"aws-cdk", PF_BIT_CDK, false),
    MapleNeedle::new(b"aws_cdk", PF_BIT_CDK, false),
    // Dockerfile directives
    MapleNeedle::new(b"FROM ", PF_BIT_DOCKER, true),
    MapleNeedle::new(b"RUN ", PF_BIT_DOCKER, true),
    MapleNeedle::new(b"USER ", PF_BIT_DOCKER, true),
    MapleNeedle::new(b"ENV ", PF_BIT_DOCKER, true),
    MapleNeedle::new(b"ADD ", PF_BIT_DOCKER, true),
    // Terraform HCL anchors
    MapleNeedle::new(b"resource", PF_BIT_HCL, false),
    MapleNeedle::new(b"provider", PF_BIT_HCL, false),
    MapleNeedle::new(b"module ", PF_BIT_HCL, false),
    // Kubernetes & CloudFormation YAML/JSON anchors
    MapleNeedle::new(b"apiVersi", PF_BIT_K8S_CFN, false),
    MapleNeedle::new(b"AWSTempl", PF_BIT_K8S_CFN, false),
    MapleNeedle::new(b"Resource", PF_BIT_K8S_CFN, false),
    MapleNeedle::new(b"kind:", PF_BIT_K8S_CFN, false),
    // Secret / weak crypto / TLS bypass anchors
    MapleNeedle::new(b"AKIA", PF_BIT_SECRET_CRYPTO, false),
    MapleNeedle::new(b"BEGIN ", PF_BIT_SECRET_CRYPTO, false),
    MapleNeedle::new(b"MD5", PF_BIT_SECRET_CRYPTO, true),
    MapleNeedle::new(b"DES", PF_BIT_SECRET_CRYPTO, false),
    MapleNeedle::new(b"ECB", PF_BIT_SECRET_CRYPTO, false),
    MapleNeedle::new(b"insecure", PF_BIT_SECRET_CRYPTO, true),
    // Common SQL / shell / HTML sink anchors
    MapleNeedle::new(b"SELECT ", PF_BIT_SINKS, true),
    MapleNeedle::new(b"execute", PF_BIT_SINKS, true),
    MapleNeedle::new(b"system(", PF_BIT_SINKS, false),
    MapleNeedle::new(b"exec(", PF_BIT_SINKS, false),
    MapleNeedle::new(b"<script", PF_BIT_SINKS, true),
    MapleNeedle::new(b"innerHTM", PF_BIT_SINKS, false),
];

// -----------------------------------------------------------------------------
// Public Entrypoints & Sibling Context Hooks
// -----------------------------------------------------------------------------

/// Key-value configuration properties parsed from sibling `.properties` / `.ini`
/// resource files (e.g., `src/main/resources/*.properties`, `config/*.ini`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ResourceProperties(pub HashMap<String, String>);

impl ResourceProperties {
    /// Parses simple `key = value` / `key: value` pairs from a `.properties` or
    /// `.ini` document, ignoring blank lines and `#`/`;`/`!` comments.
    pub fn parse_into(&mut self, content: &str) {
        let stripped = content.strip_prefix('\u{feff}').unwrap_or(content);
        let mut current_section = String::new();
        for raw_line in stripped.lines() {
            let line = raw_line.trim();
            if line.is_empty()
                || line.starts_with('#')
                || line.starts_with(';')
                || line.starts_with('!')
            {
                continue;
            }
            if line.starts_with('[') && line.ends_with(']') && line.len() >= 2 {
                current_section = line[1..line.len() - 1].trim().to_string();
                continue;
            }
            let sep_idx = line.find(['=', ':']);
            let Some(idx) = sep_idx else {
                continue;
            };
            let key = line[..idx].trim();
            if key.is_empty() {
                continue;
            }
            let mut val = line[idx + 1..].trim();
            if val.len() >= 2
                && ((val.starts_with('"') && val.ends_with('"'))
                    || (val.starts_with('\'') && val.ends_with('\'')))
            {
                val = &val[1..val.len() - 1];
            }
            self.0.insert(key.to_string(), val.to_string());
            if !current_section.is_empty() {
                self.0
                    .insert(format!("{current_section}.{key}"), val.to_string());
            }
        }
    }

    /// Looks up a parsed property value by key.
    pub fn get(&self, key: &str) -> Option<&str> {
        self.0.get(key).map(String::as_str)
    }

    /// Returns the number of stored property entries.
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Returns `true` if no properties were parsed.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// Discovered sibling context files and configuration properties loaded strictly
/// for cross-directory inter-procedural summary resolution (`context_only = true`).
#[derive(Clone, Debug, Default)]
pub struct SiblingContext {
    /// Context-only sibling source files `(display_path, language_name, source)`.
    pub source_files: Vec<(String, &'static str, String)>,
    /// Key-value properties parsed from sibling `.properties` / `.ini` files.
    pub properties: ResourceProperties,
}

/// Scans a file or directory on disk using Maple's full assembly-powered pipeline.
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
            let lang_name = Language::name_for_path(&p)?;
            if let Some(ref allow) = config.languages
                && !allow
                    .iter()
                    .any(|a| a.eq_ignore_ascii_case(lang_name) || matches_lang_alias(a, lang_name))
            {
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
        let chunk_results: Vec<Vec<(String, &'static str, String)>> = std::thread::scope(|s| {
            let handles: Vec<_> = candidates
                .chunks(chunk_size)
                .map(|chunk| {
                    s.spawn(move || {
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
        let total: usize = chunk_results.iter().map(Vec::len).sum();
        let mut merged = Vec::with_capacity(total);
        for chunk in chunk_results {
            merged.extend(chunk);
        }
        merged
    } else {
        let mut sequential = Vec::with_capacity(candidates.len());
        for item in &candidates {
            if let Some(entry) = read_one(item) {
                sequential.push(entry);
            }
        }
        sequential
    };

    let target_display = normalize_uri_path(&target.to_string_lossy());
    run_pipeline(&target_display, Some(target), inputs, config)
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
        if let Some(ref allow) = config.languages
            && !allow
                .iter()
                .any(|a| a.eq_ignore_ascii_case(lang_name) || matches_lang_alias(a, lang_name))
        {
            continue;
        }
        if src.len() > config.max_file_bytes {
            continue;
        }
        let effective_lang = resolve_effective_language(lang_name, src);
        filtered.push((normalize_uri_path(path), effective_lang, src.clone()));
    }
    run_pipeline(target_label, None, filtered, config)
}

// -----------------------------------------------------------------------------
// Core Analysis Pipeline
// -----------------------------------------------------------------------------

struct ParsedFileWork {
    file_idx: usize,
    line_offsets: Vec<u32>,
    #[allow(dead_code)]
    prefilter_mask: u64,
    parse_ok: bool,
    lowered: Option<LoweredFile>,
    iac_findings: Vec<IacFinding>,
    ir_file: Option<FileIr>,
}

struct ParsedSiblingWork {
    file_idx: usize,
    line_offsets: Vec<u32>,
    lowered: Option<LoweredFile>,
}

#[inline]
fn resolve_effective_language(lang_name: &'static str, src: &str) -> &'static str {
    if lang_name == "php" && !src.contains("<?") {
        "php_only"
    } else {
        lang_name
    }
}

#[inline]
fn effective_source<'a>(orig: &'a str, expanded: &'a Option<String>) -> &'a str {
    expanded.as_deref().unwrap_or(orig)
}

fn maybe_expand_python_tabs(lang_name: &str, src: &str) -> Option<String> {
    if lang_name == "python" && has_leading_tab(src) {
        Some(expand_leading_tabs(src))
    } else {
        None
    }
}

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

fn run_pipeline(
    target_label: &str,
    target_disk_path: Option<&Path>,
    mut all_inputs: Vec<(String, &'static str, String)>,
    config: &ScanConfig,
) -> Result<ScanReport, String> {
    let started = Instant::now();

    // Ensure tagless PHP files always switch to `php_only` even on direct pipeline entry.
    for (_, lang_name, src) in &mut all_inputs {
        *lang_name = resolve_effective_language(lang_name, src);
    }

    let target_count = all_inputs.len();
    let mut stats = ScanStats {
        files_scanned: target_count,
        ..ScanStats::default()
    };

    let mut language_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut max_len = 0usize;
    for (_, lang_name, src) in &all_inputs {
        stats.bytes_scanned += src.len();
        max_len = max_len.max(src.len());
        *language_counts.entry((*lang_name).to_string()).or_insert(0) += 1;
    }
    stats.language_counts = language_counts;

    let run_sast = config.pack_enabled(RulePack::Sast);
    let run_cdk = config.pack_enabled(RulePack::AwsCdk);
    let run_docker = config.pack_enabled(RulePack::Dockerfile);
    let run_iac = config.pack_enabled(RulePack::Iac);
    let run_ioq = config.pack_enabled(RulePack::Ioq);

    // Normalize leading tab indentation in Python sources (preserving 1:1 line count)
    // so tab-indented Python files parse cleanly into full CST suites.
    let mut expanded_sources: Vec<Option<String>> = all_inputs
        .iter()
        .map(|(_, lang_name, src)| maybe_expand_python_tabs(lang_name, src))
        .collect();
    let parse_max_len = all_inputs
        .iter()
        .enumerate()
        .map(|(idx, (_, _, src))| effective_source(src, &expanded_sources[idx]).len())
        .max()
        .unwrap_or(max_len);

    let mut resource_properties = if run_sast && let Some(target_path) = target_disk_path {
        discover_resource_properties(target_path, config)
    } else {
        ResourceProperties::default()
    };

    // -------------------------------------------------------------------------
    // Phase 1: Parallel CST Parsing + Assembly Line Indexing + SIMD Prefilter
    //          + Micro-IR Lowering + Unified IaC Property Graph + Optional IR
    // -------------------------------------------------------------------------
    let parsed_items: Vec<ParsedFileWork> = {
        let props_opt = (!resource_properties.is_empty()).then_some(&resource_properties.0);
        let jobs: Vec<(Language<'static>, &str)> = all_inputs
            .iter()
            .enumerate()
            .map(|(idx, (_, lang_name, src))| {
                (
                    Language::by_name(lang_name).expect("validated Ironoak language"),
                    effective_source(src, &expanded_sources[idx]),
                )
            })
            .collect();

        let parallel_cfg = ParallelConfig {
            max_workers: config.max_workers,
            limits: limits_for_source(parse_max_len),
            ..ParallelConfig::default()
        };

        parse_polyglot_map(&jobs, parallel_cfg, |idx, res| {
            let (ref path, lang_name, ref orig_src) = all_inputs[idx];
            let src = effective_source(orig_src, &expanded_sources[idx]);

            // Assembly NEON/SSE2 newline offset indexing (never manual `.lines()` scanning).
            let mut line_offsets = Vec::new();
            if index_lines(src.as_bytes(), &mut line_offsets).is_err() {
                line_offsets.clear();
                line_offsets.push(0);
            }

            // Assembly NEON/SSE2 SIMD multi-needle prefilter.
            let prefilter_mask = scan_bytes(src.as_bytes(), PREFILTER_NEEDLES).unwrap_or(u64::MAX);

            match res {
                Ok(tree) => {
                    let lowered = if run_sast && is_sast_language(lang_name) {
                        Some(lower_file_with_properties(
                            idx as u32,
                            path.clone(),
                            lang_name,
                            &tree,
                            props_opt,
                        ))
                    } else {
                        None
                    };

                    let mut iac_findings = if should_run_iac(
                        lang_name,
                        prefilter_mask,
                        run_cdk,
                        run_docker,
                        run_iac,
                    ) {
                        analyze_iac_file(lang_name, &tree, src)
                    } else {
                        Vec::new()
                    };

                    if (run_sast || run_iac)
                        && matches!(lang_name, "asm" | "html" | "sql" | "toml" | "json")
                    {
                        iac_findings.extend(analyze_polyglot_static_file(lang_name, &tree));
                    }

                    let ir_file = if run_ioq {
                        Some(lower_tree(
                            FileId(idx as u32),
                            path.clone(),
                            lang_name,
                            &tree,
                        ))
                    } else {
                        None
                    };

                    ParsedFileWork {
                        file_idx: idx,
                        line_offsets,
                        prefilter_mask,
                        parse_ok: true,
                        lowered,
                        iac_findings,
                        ir_file,
                    }
                }
                Err(_) => ParsedFileWork {
                    file_idx: idx,
                    line_offsets,
                    prefilter_mask,
                    parse_ok: false,
                    lowered: None,
                    iac_findings: Vec::new(),
                    ir_file: None,
                },
            }
        })
    };

    // Collect per-file metadata, lowered files, IaC findings, and optional IR files.
    let mut line_tables: Vec<Vec<u32>> = vec![Vec::new(); target_count];
    let mut lowered_files: Vec<LoweredFile> = Vec::new();
    let mut ir_files: Vec<FileIr> = Vec::new();
    let mut findings: Vec<Finding> = Vec::new();

    for item in parsed_items {
        let idx = item.file_idx;
        line_tables[idx] = item.line_offsets;
        if item.parse_ok {
            stats.files_parsed += 1;
        } else {
            stats.parse_errors += 1;
        }
        if let Some(lf) = item.lowered {
            lowered_files.push(lf);
        }
        if let Some(ir) = item.ir_file {
            ir_files.push(ir);
        }

        // Map IaC / CDK / Dockerfile findings using assembly line table binary search.
        let (ref path, lang_name, ref orig_src) = all_inputs[idx];
        let src = effective_source(orig_src, &expanded_sources[idx]);
        for iac_f in item.iac_findings {
            let pack = iac_rule_pack(iac_f.rule_id);
            if !config.pack_enabled(pack) {
                continue;
            }
            findings.push(convert_iac_finding(
                &iac_f,
                pack,
                path,
                lang_name,
                src,
                &line_tables[idx],
            ));
        }
    }

    // -------------------------------------------------------------------------
    // Phase 1b: Import-Driven Summary-Only Sibling Context Loading
    // -------------------------------------------------------------------------
    let mut is_context_only: Vec<bool> = vec![false; target_count];
    if run_sast
        && !lowered_files.is_empty()
        && let Some(target_path) = target_disk_path
    {
        let sibling_ctx = discover_sibling_context_files(target_path, &lowered_files, config);
        for (k, v) in sibling_ctx.properties.0 {
            resource_properties.0.entry(k).or_insert(v);
        }

        if !sibling_ctx.source_files.is_empty() {
            let props_opt = (!resource_properties.is_empty()).then_some(&resource_properties.0);
            let sib_start = all_inputs.len();
            let sib_count = sibling_ctx.source_files.len();
            for (sib_path, sib_lang, sib_src) in sibling_ctx.source_files {
                let eff_lang = resolve_effective_language(sib_lang, &sib_src);
                expanded_sources.push(maybe_expand_python_tabs(eff_lang, &sib_src));
                all_inputs.push((sib_path, eff_lang, sib_src));
                is_context_only.push(true);
                line_tables.push(Vec::new());
            }

            let sib_max_len = (sib_start..sib_start + sib_count)
                .map(|idx| effective_source(&all_inputs[idx].2, &expanded_sources[idx]).len())
                .max()
                .unwrap_or(0);

            let sib_parsed: Vec<ParsedSiblingWork> = {
                let sib_jobs: Vec<(Language<'static>, &str)> = (sib_start..sib_start + sib_count)
                    .map(|idx| {
                        let (_, lang_name, ref orig_src) = all_inputs[idx];
                        (
                            Language::by_name(lang_name).expect("validated Ironoak language"),
                            effective_source(orig_src, &expanded_sources[idx]),
                        )
                    })
                    .collect();

                let sib_parallel_cfg = ParallelConfig {
                    max_workers: config.max_workers,
                    limits: limits_for_source(sib_max_len),
                    ..ParallelConfig::default()
                };

                parse_polyglot_map(&sib_jobs, sib_parallel_cfg, |rel_idx, res| {
                    let idx = sib_start + rel_idx;
                    let (ref path, lang_name, ref orig_src) = all_inputs[idx];
                    let src = effective_source(orig_src, &expanded_sources[idx]);

                    let mut line_offsets = Vec::new();
                    if index_lines(src.as_bytes(), &mut line_offsets).is_err() {
                        line_offsets.clear();
                        line_offsets.push(0);
                    }

                    let lowered = res.ok().map(|tree| {
                        lower_file_with_properties(
                            idx as u32,
                            path.clone(),
                            lang_name,
                            &tree,
                            props_opt,
                        )
                    });

                    ParsedSiblingWork {
                        file_idx: idx,
                        line_offsets,
                        lowered,
                    }
                })
            };

            for item in sib_parsed {
                line_tables[item.file_idx] = item.line_offsets;
                if let Some(lf) = item.lowered {
                    lowered_files.push(lf);
                }
            }
        }
    }

    // -------------------------------------------------------------------------
    // Phase 2: Cross-File Linking + 3-Pass Assembly CFG & Summary Engine
    // -------------------------------------------------------------------------
    if run_sast && !lowered_files.is_empty() {
        let linked = link_workspace(&mut lowered_files);
        stats.functions_analyzed = linked.total_functions;
        stats.cross_file_edges = linked.summary_edges.len();

        let mut summaries = vec![MapleFuncSummary::default(); linked.total_functions];
        let mut scratch = SolverScratch::new();

        // Compute workspace call-graph out-degree (leaf detection for parallel Pass 1)
        // and in-degree (standalone public library API detection for Pass 3).
        let mut has_callee = vec![false; linked.total_functions];
        let mut has_caller = vec![false; linked.total_functions];
        for edge in &linked.summary_edges {
            if (edge.caller_idx as usize) < linked.total_functions {
                has_callee[edge.caller_idx as usize] = true;
            }
            if (edge.callee_idx as usize) < linked.total_functions {
                has_caller[edge.callee_idx as usize] = true;
            }
        }

        let mut leaf_gids: Vec<usize> = Vec::with_capacity(linked.total_functions);
        let mut non_leaf_gids: Vec<usize> = Vec::new();
        for &gid in &linked.topo_order {
            if has_callee[gid] {
                non_leaf_gids.push(gid);
            } else {
                leaf_gids.push(gid);
            }
        }

        // Pass 1a: Extract summaries for all leaf functions (zero outgoing call edges)
        // in parallel across `config.max_workers` threads. Every leaf reads zero entries
        // from `summaries` and writes exclusively to its own `summaries[gid]` slot.
        let p1_workers = effective_workers(config.max_workers, leaf_gids.len());
        if p1_workers <= 1 {
            for &gid in &leaf_gids {
                if let Some(summary) =
                    solve_pass1_summary(gid, &linked, &lowered_files, &summaries, &mut scratch)
                {
                    summaries[gid] = summary;
                }
            }
        } else {
            let chunk_size = leaf_gids.len().div_ceil(p1_workers);
            let summaries_ref: &[MapleFuncSummary] = &summaries;
            let linked_ref = &linked;
            let lowered_ref = &lowered_files;
            let chunk_results: Vec<Vec<(usize, MapleFuncSummary)>> = std::thread::scope(|s| {
                let handles: Vec<_> = leaf_gids
                    .chunks(chunk_size)
                    .map(|chunk| {
                        s.spawn(move || {
                            let mut local_scratch = SolverScratch::new();
                            let mut local_out = Vec::with_capacity(chunk.len());
                            for &gid in chunk {
                                if let Some(summary) = solve_pass1_summary(
                                    gid,
                                    linked_ref,
                                    lowered_ref,
                                    summaries_ref,
                                    &mut local_scratch,
                                ) {
                                    local_out.push((gid, summary));
                                }
                            }
                            local_out
                        })
                    })
                    .collect();
                handles
                    .into_iter()
                    .map(|h| h.join().expect("Pass 1 leaf worker panicked"))
                    .collect()
            });
            for batch in chunk_results {
                for (gid, summary) in batch {
                    summaries[gid] = summary;
                }
            }
        }

        // Pass 1b (Bottom-Up over Tarjan SCC topo_order for non-leaf functions):
        // All leaf callees are already populated in `summaries`, and non-leaf functions
        // run sequentially in exact bottom-up `topo_order` (bit-for-bit identical).
        for &gid in &non_leaf_gids {
            if let Some(summary) =
                solve_pass1_summary(gid, &linked, &lowered_files, &summaries, &mut scratch)
            {
                summaries[gid] = summary;
            }
        }

        // Pass 2: Full transitive Kleene bit-matrix closure across arbitrary call depths
        // and mutual recursion via `maple_runtime::compose_summaries`.
        if !linked.summary_edges.is_empty() {
            let _ = compose_summaries(&linked.summary_edges, &mut summaries);
        }

        let mut file_has_explicit_entrypoint = vec![false; all_inputs.len()];
        for lf in &lowered_files {
            if lf.functions.iter().any(|f| f.is_entrypoint)
                && (lf.file_id as usize) < file_has_explicit_entrypoint.len()
            {
                file_has_explicit_entrypoint[lf.file_id as usize] = true;
            }
        }

        // Pass 3: Multi-core parallel hit collection across target functions using
        // converged summaries + thread-local secondary Ironoak SQL/HTML/Bash AST
        // verification. Context-only sibling files are skipped so findings are emitted
        // exclusively for the user's requested target.
        let pass3_gids: Vec<usize> = (0..linked.total_functions)
            .filter(|&gid| {
                let (lf_idx, fn_idx) = linked.func_locations[gid];
                let lf = &lowered_files[lf_idx];
                let file_idx = lf.file_id as usize;
                let func = &lf.functions[fn_idx];
                !is_context_only[file_idx] && !func.blocks.is_empty() && func.num_vars > 0
            })
            .collect();

        let p3_ctx = Pass3Context {
            linked: &linked,
            lowered_files: &lowered_files,
            all_inputs: &all_inputs,
            expanded_sources: &expanded_sources,
            line_tables: &line_tables,
            summaries: &summaries,
            has_caller: &has_caller,
            file_has_explicit_entrypoint: &file_has_explicit_entrypoint,
        };

        let p3_workers = effective_workers(config.max_workers, pass3_gids.len());
        if p3_workers <= 1 {
            let mut sec_verified = 0usize;
            let mut sec_suppressed = 0usize;
            for &gid in &pass3_gids {
                analyze_function_pass3(
                    &p3_ctx,
                    gid,
                    &mut scratch,
                    &mut findings,
                    &mut sec_verified,
                    &mut sec_suppressed,
                );
            }
            stats.secondary_verified += sec_verified;
            stats.secondary_suppressed += sec_suppressed;
        } else {
            let chunk_size = pass3_gids.len().div_ceil(p3_workers);
            let p3_ctx_ref = &p3_ctx;
            let chunk_outputs: Vec<(Vec<Finding>, usize, usize)> = std::thread::scope(|s| {
                let handles: Vec<_> = pass3_gids
                    .chunks(chunk_size)
                    .map(|chunk| {
                        s.spawn(move || {
                            let mut local_scratch = SolverScratch::new();
                            let mut local_findings = Vec::new();
                            let mut local_sec_verified = 0usize;
                            let mut local_sec_suppressed = 0usize;
                            for &gid in chunk {
                                analyze_function_pass3(
                                    p3_ctx_ref,
                                    gid,
                                    &mut local_scratch,
                                    &mut local_findings,
                                    &mut local_sec_verified,
                                    &mut local_sec_suppressed,
                                );
                            }
                            (local_findings, local_sec_verified, local_sec_suppressed)
                        })
                    })
                    .collect();
                handles
                    .into_iter()
                    .map(|h| h.join().expect("Pass 3 worker panicked"))
                    .collect()
            });
            for (local_findings, local_verified, local_suppressed) in chunk_outputs {
                findings.extend(local_findings);
                stats.secondary_verified += local_verified;
                stats.secondary_suppressed += local_suppressed;
            }
        }

        // Convert direct semantic AST findings (weak cipher/hash/PRNG, TLS bypass, insecure cookie,
        // hardcoded secret, etc.) for target files only (never `context_only` siblings).
        for lf in &lowered_files {
            let file_idx = lf.file_id as usize;
            if is_context_only[file_idx] {
                continue;
            }
            let (ref path, lang_name, ref orig_src) = all_inputs[file_idx];
            let src = effective_source(orig_src, &expanded_sources[file_idx]);
            let line_offsets = &line_tables[file_idx];
            for df in &lf.direct_findings {
                let Some(rule) = rule_by_id(df.rule_id) else {
                    continue;
                };
                let loc = resolve_span(path, line_offsets, df.start_byte, df.end_byte);
                let snippet = extract_snippet(src, line_offsets, loc.start_line);
                findings.push(Finding {
                    rule_id: rule.id.to_string(),
                    rule_name: rule.name.to_string(),
                    cwe: rule.cwe.to_string(),
                    severity: Severity::from_sast_str(rule.severity),
                    confidence: Confidence::High,
                    pack: RulePack::Sast,
                    language: lang_name,
                    location: loc,
                    message: df.message.clone(),
                    remediation: sast_remediation(rule.rule_id).to_string(),
                    snippet,
                    trace: Vec::new(),
                });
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
        let mut file_sources: HashMap<&str, (&str, &[u32])> = HashMap::with_capacity(target_count);
        for (idx, (path, _, src)) in all_inputs.iter().take(target_count).enumerate() {
            file_sources.insert(path.as_str(), (src.as_str(), line_tables[idx].as_slice()));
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
    // Phase 4: Severity Filtering, Deduplication, and Deterministic Sorting
    // -------------------------------------------------------------------------
    findings.retain(|f| f.severity >= config.min_severity);
    let findings = deduplicate_and_sort(findings);

    stats.elapsed_ms = started.elapsed().as_millis() as u64;

    Ok(ScanReport {
        target: target_label.to_string(),
        findings,
        stats,
    })
}

struct Pass3Context<'a> {
    linked: &'a LinkedWorkspace,
    lowered_files: &'a [LoweredFile],
    all_inputs: &'a [(String, &'static str, String)],
    expanded_sources: &'a [Option<String>],
    line_tables: &'a [Vec<u32>],
    summaries: &'a [MapleFuncSummary],
    has_caller: &'a [bool],
    file_has_explicit_entrypoint: &'a [bool],
}

fn solve_pass1_summary(
    gid: usize,
    linked: &LinkedWorkspace,
    lowered_files: &[LoweredFile],
    summaries: &[MapleFuncSummary],
    scratch: &mut SolverScratch,
) -> Option<MapleFuncSummary> {
    let (lf_idx, fn_idx) = linked.func_locations[gid];
    let func = &lowered_files[lf_idx].functions[fn_idx];
    if func.blocks.is_empty() || func.num_vars == 0 {
        return None;
    }

    let mut summary = MapleFuncSummary {
        num_params: func.num_params.min(MAPLE_MAX_PARAMS as u32),
        ..MapleFuncSummary::default()
    };

    let _ = solve_cfg_summary_only_with_masks(
        &func.blocks,
        &func.insts,
        func.num_vars as usize,
        summaries,
        &func.charset_masks,
        0,
        scratch,
        Some(&mut summary),
    );
    Some(summary)
}

fn analyze_function_pass3(
    ctx: &Pass3Context<'_>,
    gid: usize,
    scratch: &mut SolverScratch,
    out_findings: &mut Vec<Finding>,
    sec_verified: &mut usize,
    sec_suppressed: &mut usize,
) {
    let (lf_idx, fn_idx) = ctx.linked.func_locations[gid];
    let lf = &ctx.lowered_files[lf_idx];
    let func = &lf.functions[fn_idx];
    if func.blocks.is_empty() || func.num_vars == 0 {
        return;
    }
    let func_insts = &func.insts;

    let file_idx = lf.file_id as usize;
    let (ref path, lang_name, ref orig_src) = ctx.all_inputs[file_idx];
    let src = effective_source(orig_src, &ctx.expanded_sources[file_idx]);
    let line_offsets = &ctx.line_tables[file_idx];
    let called = ctx.has_caller[gid];

    let allow_library_root_param_hits = !ctx.file_has_explicit_entrypoint[file_idx]
        && !called
        && func.num_params > 0
        && is_public_library_api_name(&func.name);

    let Ok(_) = solve_cfg_with_growth(
        &func.blocks,
        func_insts,
        func.num_vars as usize,
        ctx.summaries,
        &func.charset_masks,
        scratch,
        None,
    ) else {
        return;
    };

    let mut hit_inst_indices: HashSet<u32> = HashSet::new();

    for &hit in scratch.hits() {
        // Report hits backed by explicit attacker sources (`ALL_SOURCE_BITS`),
        // unified typestate violations (`ALL_TYPESTATE_BITS`), OR parameter-derived
        // injection hits on uncalled public library root APIs.
        let has_explicit_source = (hit.taint_mask & ALL_SOURCE_BITS) != 0;
        let is_typestate_hit = (hit.sink_mask & ALL_TYPESTATE_BITS) != 0;
        if !has_explicit_source && !is_typestate_hit && !allow_library_root_param_hits {
            continue;
        }
        hit_inst_indices.insert(hit.inst_idx);
        let Some(rule) = rule_by_id(hit.rule_id) else {
            continue;
        };

        let hit_charset = MapleCharSet128 {
            lo: hit.charset_lo,
            hi: hit.charset_hi,
        };
        let mut verified_ctx: Option<(&'static str, String)> = None;
        let mut suppressed = false;

        // Secondary Ironoak AST + CharSet128 grammar-slot exploitability proof.
        if let Some(tpl) = func
            .sink_templates
            .iter()
            .find(|t| t.inst_idx == hit.inst_idx)
        {
            let verdict = match tpl.secondary_lang {
                "sql" => verify_sql_sink(&tpl.template),
                "bash" => verify_bash_sink(&tpl.template),
                "html" => verify_html_sink(&tpl.template, false),
                _ => SinkVerdict::Unknown,
            };
            match verdict {
                SinkVerdict::Safe { .. } => {
                    *sec_suppressed += 1;
                    suppressed = true;
                }
                SinkVerdict::Injectable {
                    context,
                    required_charset,
                    ..
                } => {
                    let witness = hit_charset.intersect(required_charset);
                    if !is_typestate_hit
                        && !hit_charset.is_empty()
                        && !required_charset.is_empty()
                        && witness.is_empty()
                    {
                        // Attacker cannot supply ANY metacharacter required by this AST slot.
                        *sec_suppressed += 1;
                        suppressed = true;
                    } else {
                        *sec_verified += 1;
                        let detail = if !witness.is_empty() {
                            format!("{context}; witness chars {}", format_witness_chars(witness))
                        } else {
                            context
                        };
                        verified_ctx = Some((tpl.secondary_lang, detail));
                    }
                }
                SinkVerdict::Unknown => {}
            }
        } else if !is_typestate_hit
            && !hit_charset.is_empty()
            && let Some(req_cs) = default_required_charset_for_rule(hit.rule_id)
            && hit_charset.intersect(req_cs).is_empty()
        {
            // CharSet128 proves no required metacharacter for this sink class can arrive.
            *sec_suppressed += 1;
            suppressed = true;
        }

        if suppressed {
            continue;
        }

        let (sink_start, sink_end) = func
            .inst_spans
            .get(hit.inst_idx as usize)
            .copied()
            .unwrap_or((func.start_byte, func.end_byte));
        let sink_loc = resolve_span(path, line_offsets, sink_start, sink_end);
        let snippet = extract_snippet(src, line_offsets, sink_loc.start_line);

        let inst = func_insts.get(hit.inst_idx as usize).copied();
        let is_cross_call = inst.is_some_and(|i| i.op == OP_CALL_SUMMARY);

        // Build intra- and inter-procedural taint trace (`codeFlows`).
        let mut trace = Vec::new();
        if hit.origin_inst != MAPLE_NO_ORIGIN
            && hit.origin_inst != hit.inst_idx
            && let Some(&(orig_s, orig_e)) = func.inst_spans.get(hit.origin_inst as usize)
        {
            let orig_loc = resolve_span(path, line_offsets, orig_s, orig_e);
            let orig_snip = extract_snippet(src, line_offsets, orig_loc.start_line);
            trace.push(TaintStepRecord {
                location: orig_loc,
                message: format!(
                    "Untrusted input enters `{}` ({})",
                    func.name,
                    describe_source_bits(hit.taint_mask)
                ),
                snippet: if orig_snip.is_empty() {
                    None
                } else {
                    Some(orig_snip)
                },
            });
        }

        let mut message = if is_cross_call {
            let callee_gid = inst.map(|i| i.imm as u32 as usize).unwrap_or(usize::MAX);
            if let Some(&(callee_lf_idx, callee_fn_idx)) = ctx.linked.func_locations.get(callee_gid)
            {
                let callee_lf = &ctx.lowered_files[callee_lf_idx];
                let callee_fn = &callee_lf.functions[callee_fn_idx];
                trace.push(TaintStepRecord {
                    location: sink_loc.clone(),
                    message: format!(
                        "Tainted argument flows into `{}` (`{}`)",
                        callee_fn.qualified_name, callee_lf.path
                    ),
                    snippet: if snippet.is_empty() {
                        None
                    } else {
                        Some(snippet.clone())
                    },
                });

                // Append callee target location (direct sink if present, else callee entry).
                append_callee_trace_step(
                    &mut trace,
                    callee_lf,
                    callee_fn,
                    hit.rule_id,
                    ctx.all_inputs,
                    ctx.expanded_sources,
                    ctx.line_tables,
                );

                format!(
                    "{}: untrusted input in `{}` flows inter-procedurally via `{}` into a {} sink",
                    rule.name, func.name, callee_fn.qualified_name, rule.cwe
                )
            } else {
                trace.push(TaintStepRecord {
                    location: sink_loc.clone(),
                    message: format!("Tainted data reaches {} sink", rule.name),
                    snippet: if snippet.is_empty() {
                        None
                    } else {
                        Some(snippet.clone())
                    },
                });
                format!(
                    "{}: untrusted input in `{}` reaches a sensitive sink",
                    rule.name, func.name
                )
            }
        } else {
            trace.push(TaintStepRecord {
                location: sink_loc.clone(),
                message: format!("Tainted data reaches {} sink", rule.name),
                snippet: if snippet.is_empty() {
                    None
                } else {
                    Some(snippet.clone())
                },
            });
            format!(
                "{}: untrusted input in `{}` reaches a sensitive sink",
                rule.name, func.name
            )
        };

        if let Some((sec_lang, verified_detail)) = verified_ctx {
            message.push_str(&format!(
                " [verified via Ironoak {} AST: {}]",
                sec_lang.to_ascii_uppercase(),
                verified_detail
            ));
        }

        out_findings.push(Finding {
            rule_id: rule.id.to_string(),
            rule_name: rule.name.to_string(),
            cwe: rule.cwe.to_string(),
            severity: Severity::from_sast_str(rule.severity),
            confidence: Confidence::High,
            pack: RulePack::Sast,
            language: lang_name,
            location: sink_loc,
            message,
            remediation: sast_remediation(rule.rule_id).to_string(),
            snippet,
            trace,
        });
    }

    // Secondary HTML escape-bypass check:
    // If an HTML sink did NOT fire `HAZ_XSS` (e.g. because `html.escape` cleared `HAZ_XSS`),
    // check whether `verify_html_sink(tpl, true)` reports `bypasses_html_escape: true`
    // (such as `<script>` / `<style>` body or `href`/`on*` attributes) AND a tainted
    // source (`ALL_SOURCE_BITS`) still reached the sink in a reachable block.
    for tpl in &func.sink_templates {
        if tpl.secondary_lang != "html" || hit_inst_indices.contains(&tpl.inst_idx) {
            continue;
        }
        let SinkVerdict::Injectable {
            context,
            bypasses_html_escape: true,
            required_charset,
        } = verify_html_sink(&tpl.template, true)
        else {
            continue;
        };

        let Some(blk_idx) = block_containing_inst(&func.blocks, tpl.inst_idx) else {
            continue;
        };
        if scratch.block_reach().get(blk_idx).copied().unwrap_or(0) == 0 {
            continue;
        }
        let Some(inst) = func_insts.get(tpl.inst_idx as usize) else {
            continue;
        };
        if inst.op != OP_SINK {
            continue;
        }
        let src_var = inst.src1 as usize;
        let num_vars = func.num_vars as usize;
        let state_idx = blk_idx * num_vars + src_var;
        let reached_slot = scratch
            .out_states()
            .get(state_idx)
            .copied()
            .unwrap_or_default();
        if (reached_slot.taint & ALL_SOURCE_BITS) == 0 {
            continue;
        }
        // If CharSet128 survived (e.g. via OP_CHARSET_INTERSECT) and has zero overlap
        // with the grammar slot's required metacharacters, suppress as proven safe!
        if !reached_slot.charset.is_empty()
            && !required_charset.is_empty()
            && reached_slot.charset.intersect(required_charset).is_empty()
        {
            *sec_suppressed += 1;
            continue;
        }

        *sec_verified += 1;
        let rule = rule_by_id(tpl.rule_id).or_else(|| rule_by_id(3));
        let Some(rule) = rule else {
            continue;
        };

        let (sink_start, sink_end) = func
            .inst_spans
            .get(tpl.inst_idx as usize)
            .copied()
            .unwrap_or((tpl.start_byte, tpl.end_byte));
        let sink_loc = resolve_span(path, line_offsets, sink_start, sink_end);
        let snippet = extract_snippet(src, line_offsets, sink_loc.start_line);

        let mut trace = Vec::new();
        let orig = scratch
            .origins()
            .get(src_var)
            .copied()
            .unwrap_or(MAPLE_NO_ORIGIN);
        if orig != MAPLE_NO_ORIGIN
            && orig != tpl.inst_idx
            && let Some(&(orig_s, orig_e)) = func.inst_spans.get(orig as usize)
        {
            let orig_loc = resolve_span(path, line_offsets, orig_s, orig_e);
            let orig_snip = extract_snippet(src, line_offsets, orig_loc.start_line);
            trace.push(TaintStepRecord {
                location: orig_loc,
                message: format!(
                    "Untrusted input enters `{}` ({})",
                    func.name,
                    describe_source_bits(reached_slot.taint)
                ),
                snippet: if orig_snip.is_empty() {
                    None
                } else {
                    Some(orig_snip)
                },
            });
        }
        trace.push(TaintStepRecord {
            location: sink_loc.clone(),
            message: format!(
                "HTML-escaped input lands in unsafe context ({context}) where HTML entity escaping does not prevent XSS"
            ),
            snippet: if snippet.is_empty() {
                None
            } else {
                Some(snippet.clone())
            },
        });

        out_findings.push(Finding {
            rule_id: rule.id.to_string(),
            rule_name: rule.name.to_string(),
            cwe: rule.cwe.to_string(),
            severity: Severity::from_sast_str(rule.severity),
            confidence: Confidence::High,
            pack: RulePack::Sast,
            language: lang_name,
            location: sink_loc,
            message: format!(
                "{}: HTML entity escaping is insufficient in `{}` [verified via Ironoak HTML AST: {}]",
                rule.name, func.name, context
            ),
            remediation: sast_remediation(rule.rule_id).to_string(),
            snippet,
            trace,
        });
    }
}

// -----------------------------------------------------------------------------
// Assembly Solver Wrapper
// -----------------------------------------------------------------------------

/// Executes `maple_runtime::solve_cfg`, automatically expanding `hit_cap` / `key_cap`
/// on `SolverScratch` if a large function exceeds default capacities.
fn solve_cfg_with_growth(
    blocks: &[MapleBlock],
    insts: &[MapleInst],
    num_vars: usize,
    summaries: &[MapleFuncSummary],
    charset_masks: &[MapleCharSet128],
    scratch: &mut SolverScratch,
    mut out_summary: Option<&mut MapleFuncSummary>,
) -> Result<maple_runtime::SolveResult, i32> {
    let mut hit_cap = 1024usize;
    let mut key_cap = scratch.key_table().len().max(256);

    for _ in 0..5 {
        let res = solve_cfg_with_masks(
            blocks,
            insts,
            num_vars,
            summaries,
            charset_masks,
            0,
            scratch,
            out_summary.as_deref_mut(),
        );
        match res {
            Ok(ok) => return Ok(ok),
            Err(MAPLE_ERR_HIT_CAP) => {
                hit_cap = hit_cap.saturating_mul(4).min(65_536);
                scratch.set_hit_cap(hit_cap);
            }
            Err(MAPLE_ERR_KEY_CAP) => {
                key_cap = key_cap.saturating_mul(4).min(16_384);
                scratch.set_key_cap(key_cap);
            }
            Err(code) => return Err(code),
        }
    }
    Err(MAPLE_ERR_HIT_CAP)
}

fn block_containing_inst(blocks: &[MapleBlock], inst_idx: u32) -> Option<usize> {
    blocks.iter().position(|b| {
        let start = b.inst_start;
        let end = start.saturating_add(b.inst_len);
        inst_idx >= start && inst_idx < end
    })
}

fn append_callee_trace_step(
    trace: &mut Vec<TaintStepRecord>,
    callee_lf: &LoweredFile,
    callee_fn: &LoweredFunction,
    rule_id: u32,
    inputs: &[(String, &'static str, String)],
    expanded_sources: &[Option<String>],
    line_tables: &[Vec<u32>],
) {
    let c_file_idx = callee_lf.file_id as usize;
    let Some((c_path, _, c_orig_src)) = inputs.get(c_file_idx) else {
        return;
    };
    let c_src = expanded_sources
        .get(c_file_idx)
        .and_then(|opt| opt.as_deref())
        .unwrap_or(c_orig_src.as_str());
    let c_lines = &line_tables[c_file_idx];

    // Prefer the concrete `OP_SINK` span inside the callee if present; otherwise callee entry.
    let (span_s, span_e, desc) = callee_fn
        .insts
        .iter()
        .enumerate()
        .find(|(_, i)| i.op == OP_SINK && i.dst as u32 == rule_id)
        .and_then(|(idx, _)| callee_fn.inst_spans.get(idx).copied())
        .map(|(s, e)| {
            (
                s,
                e,
                format!("Sink reached inside `{}`", callee_fn.qualified_name),
            )
        })
        .unwrap_or((
            callee_fn.start_byte,
            callee_fn.end_byte,
            format!("Propagated through callee `{}`", callee_fn.qualified_name),
        ));

    let loc = resolve_span(c_path, c_lines, span_s, span_e);
    let snip = extract_snippet(c_src, c_lines, loc.start_line);
    trace.push(TaintStepRecord {
        location: loc,
        message: desc,
        snippet: if snip.is_empty() { None } else { Some(snip) },
    });
}

// -----------------------------------------------------------------------------
// Assembly Line Table Binary Search & Snippet Extraction
// -----------------------------------------------------------------------------

/// Resolves a byte offset to 1-based `(line, col)` via binary search (`partition_point`)
/// over the newline offset table produced by `maple_runtime::index_lines`.
pub fn resolve_byte_offset(line_offsets: &[u32], byte_offset: u32) -> (u32, u32) {
    if line_offsets.is_empty() {
        return (1, byte_offset.saturating_add(1));
    }
    let line_1based = line_offsets
        .partition_point(|&line_start| line_start <= byte_offset)
        .max(1);
    let line_start = line_offsets[line_1based - 1];
    let col_1based = byte_offset.saturating_sub(line_start).saturating_add(1);
    (line_1based as u32, col_1based)
}

/// Resolves a `(start_byte, end_byte)` range to an exact [`Location`] using binary search
/// over `line_offsets`.
pub fn resolve_span(path: &str, line_offsets: &[u32], start_byte: u32, end_byte: u32) -> Location {
    let clamped_end = end_byte.max(start_byte);
    let (start_line, start_col) = resolve_byte_offset(line_offsets, start_byte);
    let (end_line, end_col) = resolve_byte_offset(line_offsets, clamped_end);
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

/// Extracts a trimmed single-line source snippet for 1-based `line` in O(1) directly from
/// the assembly-indexed `line_offsets` table.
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

// -----------------------------------------------------------------------------
// Helper Conversions & Path Normalization
// -----------------------------------------------------------------------------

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

fn convert_iac_finding(
    iac: &IacFinding,
    pack: RulePack,
    path: &str,
    lang_name: &'static str,
    src: &str,
    line_offsets: &[u32],
) -> Finding {
    let meta = all_iac_rules()
        .iter()
        .chain(all_polyglot_static_rules().iter())
        .find(|r| r.id == iac.rule_id);
    let rule_name = meta.map(|m| m.title).unwrap_or(iac.rule_id);
    let remediation = meta
        .map(|m| m.remediation)
        .unwrap_or("Harden the cloud or container resource configuration.");

    let start_b = iac.byte_span.0.min(src.len()) as u32;
    let end_b = iac.byte_span.1.min(src.len()).max(iac.byte_span.0) as u32;
    let loc = resolve_span(path, line_offsets, start_b, end_b);
    let snippet = extract_snippet(src, line_offsets, loc.start_line);

    Finding {
        rule_id: iac.rule_id.to_string(),
        rule_name: rule_name.to_string(),
        cwe: iac.cwe.to_string(),
        severity: Severity::from_iac(iac.severity),
        confidence: Confidence::High,
        pack,
        language: lang_name,
        location: loc,
        message: iac.message.clone(),
        remediation: remediation.to_string(),
        snippet,
        trace: Vec::new(),
    }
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

fn is_sast_language(lang_name: &str) -> bool {
    !matches!(
        lang_name,
        "dockerfile" | "hcl" | "yaml" | "json" | "toml" | "html" | "sql"
    )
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

fn has_leading_tab(src: &str) -> bool {
    let bytes = src.as_bytes();
    let mut at_line_start = true;
    for &b in bytes {
        if at_line_start {
            if b == b'\t' {
                return true;
            }
            if b != b' ' {
                at_line_start = false;
            }
        }
        if b == b'\n' {
            at_line_start = true;
        }
    }
    false
}

fn expand_leading_tabs(src: &str) -> String {
    let mut out = String::with_capacity(src.len() + src.len() / 8);
    let mut at_line_start = true;
    for ch in src.chars() {
        if at_line_start {
            if ch == '\t' {
                out.push_str("    ");
                continue;
            }
            if ch != ' ' {
                at_line_start = false;
            }
        }
        out.push(ch);
        if ch == '\n' {
            at_line_start = true;
        }
    }
    out
}

fn is_public_library_api_name(name: &str) -> bool {
    !name.is_empty()
        && !name.starts_with('_')
        && !matches!(
            name,
            "<top_level>" | "init" | "constructor" | "new" | "main"
        )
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

/// Computes the SARIF-clean relative display URI for a scanned file:
/// - If `target` is a relative path (e.g. `corpora/ironoak_aws_cdk`), preserves the
///   relative path while stripping any leading `./`.
/// - If `target` is an absolute directory, strips the `target` prefix so URIs are
///   clean workspace-relative paths.
/// - If `target` is an absolute single file, uses its filename.
pub fn format_display_path(target: &Path, file_path: &Path) -> String {
    let raw = if target.is_relative() {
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

fn normalize_uri_path(raw: &str) -> String {
    let mut s = raw.replace('\\', "/");
    while let Some(stripped) = s.strip_prefix("./") {
        s = stripped.to_string();
    }
    s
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

// -----------------------------------------------------------------------------
// General Import-Driven Sibling Context Discovery
// -----------------------------------------------------------------------------

const MAX_SIBLING_PARENT_LEVELS: usize = 3;
const MAX_SIBLING_SOURCE_FILES: usize = 64;
const MAX_SIBLING_CONFIG_FILES: usize = 16;
const MAX_SIBLING_FILE_BYTES: usize = 256 * 1024;
const MAX_SIBLING_WALK_DEPTH: usize = 4;
const MAX_SIBLING_WALK_ENTRIES: usize = 8_192;

const SIBLING_SKIP_DIRS: &[&str] = &[
    ".git",
    "target",
    "node_modules",
    "vendor",
    "build",
    "dist",
    "__pycache__",
    ".venv",
    "venv",
    ".next",
    ".terraform",
    "dataset",
    "artifacts",
];

const PROJECT_ROOT_MARKERS: &[&str] = &[
    ".git",
    "pom.xml",
    "build.gradle",
    "build.gradle.kts",
    "Cargo.toml",
    "package.json",
    "pyproject.toml",
    "setup.py",
    "go.mod",
    "composer.json",
    "README.md",
    "Makefile",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum LangFamily {
    Jvm,
    Python,
    JsTs,
    Php,
    Cxx,
    Go,
    Rust,
    CSharp,
    Ruby,
    Swift,
    Bash,
    Other(&'static str),
}

fn lang_family(lang: &'static str) -> LangFamily {
    match lang {
        "java" | "kotlin" => LangFamily::Jvm,
        "python" => LangFamily::Python,
        "typescript" | "javascript" => LangFamily::JsTs,
        "php" | "php_only" => LangFamily::Php,
        "c" | "cpp" => LangFamily::Cxx,
        "go" => LangFamily::Go,
        "rust" => LangFamily::Rust,
        "csharp" => LangFamily::CSharp,
        "ruby" => LangFamily::Ruby,
        "swift" => LangFamily::Swift,
        "bash" => LangFamily::Bash,
        other => LangFamily::Other(other),
    }
}

struct ImportHints {
    families: HashSet<LangFamily>,
    exact_path_suffixes: HashSet<String>,
    dir_prefixes: HashSet<String>,
    dir_segments: HashSet<String>,
    file_stems: HashSet<String>,
    referenced_stems: HashSet<String>,
}

impl ImportHints {
    fn from_lowered_files(lowered_files: &[LoweredFile]) -> Self {
        let mut hints = Self {
            families: HashSet::new(),
            exact_path_suffixes: HashSet::new(),
            dir_prefixes: HashSet::new(),
            dir_segments: HashSet::new(),
            file_stems: HashSet::new(),
            referenced_stems: HashSet::new(),
        };

        for lf in lowered_files {
            hints.families.insert(lang_family(lf.language));

            for imp in &lf.imports {
                let raw = imp
                    .module_path
                    .trim()
                    .trim_matches(|c| matches!(c, '"' | '\'' | '<' | '>'));
                if raw.is_empty() || is_stdlib_import_prefix(raw) {
                    continue;
                }

                let is_wildcard = imp.is_wildcard
                    || raw.ends_with(".*")
                    || raw.ends_with("::*")
                    || raw.ends_with("/*");
                let cleaned = strip_import_suffixes(raw);
                let segs: Vec<String> = cleaned
                    .split(['.', '/', ':', '\\'])
                    .map(|s| s.trim().to_ascii_lowercase())
                    .filter(|s| {
                        !s.is_empty()
                            && !matches!(s.as_str(), "*" | "crate" | "self" | "super" | "static")
                    })
                    .collect();

                if !segs.is_empty() {
                    for seg in &segs {
                        hints.dir_segments.insert(seg.clone());
                    }
                    if is_wildcard {
                        hints.add_dir_suffixes(&segs);
                    } else {
                        hints.add_path_suffixes(&segs);
                        if let Some(last) = segs.last()
                            && !is_generic_root_segment(last)
                        {
                            hints.file_stems.insert(last.clone());
                            // In Python/JS/Go/PHP/Rust, importing `helpers` or `..helpers`
                            // may refer to a directory package (`helpers/*.py`, `helpers/index.ts`).
                            if segs.len() == 1 {
                                hints.dir_prefixes.insert(last.clone());
                            }
                        }
                        if segs.len() >= 2 {
                            hints.add_dir_suffixes(&segs[..segs.len() - 1]);
                        }
                    }

                    for (orig, _) in &imp.imported_names {
                        let name_clean = strip_import_suffixes(orig).to_ascii_lowercase();
                        if !name_clean.is_empty()
                            && name_clean != "*"
                            && !is_generic_root_segment(&name_clean)
                        {
                            hints.dir_segments.insert(name_clean.clone());
                            hints.file_stems.insert(name_clean.clone());
                            let mut combined = segs.clone();
                            if combined.last().map(String::as_str) != Some(name_clean.as_str()) {
                                combined.push(name_clean);
                                hints.add_path_suffixes(&combined);
                            }
                            hints.add_dir_suffixes(&segs);
                        }
                    }
                } else {
                    // Relative imports such as `from . import helper` have empty `segs` after stripping `.`;
                    // record imported names so sibling modules/packages are discovered!
                    for (orig, _) in &imp.imported_names {
                        let name_clean = strip_import_suffixes(orig).to_ascii_lowercase();
                        if !name_clean.is_empty()
                            && name_clean != "*"
                            && !is_generic_root_segment(&name_clean)
                        {
                            hints.dir_segments.insert(name_clean.clone());
                            hints.file_stems.insert(name_clean.clone());
                            hints.dir_prefixes.insert(name_clean);
                        }
                    }
                }
            }

            // Capture explicitly referenced base types and receiver types for same-hierarchy CHA.
            for h in &lf.hierarchies {
                if let Some(stem) = clean_type_stem(&h.parent) {
                    hints.referenced_stems.insert(stem);
                }
            }
            for func in &lf.functions {
                for cs in &func.call_sites {
                    if let Some(ref rt) = cs.receiver_type
                        && let Some(stem) = clean_type_stem(rt)
                    {
                        hints.referenced_stems.insert(stem);
                    }
                }
            }
        }

        hints
    }

    fn has_source_hints(&self) -> bool {
        !self.exact_path_suffixes.is_empty()
            || !self.dir_prefixes.is_empty()
            || !self.file_stems.is_empty()
            || !self.referenced_stems.is_empty()
    }

    fn matches_dir_segment(&self, seg_lower: &str) -> bool {
        self.dir_segments.contains(seg_lower)
            || self.dir_prefixes.contains(seg_lower)
            || self.file_stems.contains(seg_lower)
    }

    fn add_path_suffixes(&mut self, segs: &[String]) {
        for start in 0..segs.len() {
            if segs.len() - start < 2 {
                break;
            }
            self.exact_path_suffixes.insert(segs[start..].join("/"));
        }
    }

    fn add_dir_suffixes(&mut self, segs: &[String]) {
        for start in 0..segs.len() {
            let sub = &segs[start..];
            if sub.len() == 1 && is_generic_root_segment(&sub[0]) {
                continue;
            }
            self.dir_prefixes.insert(sub.join("/"));
        }
    }

    /// Returns `Some(priority)` (`0` = direct import match, `1` = multi-segment package dir match,
    /// `2` = single-segment package dir or referenced type match) if `rel_path` matches target imports.
    fn match_priority(&self, rel_path: &str) -> Option<u8> {
        let lower = rel_path.replace('\\', "/").to_ascii_lowercase();
        let stripped = strip_known_source_ext(&lower);
        let parts: Vec<&str> = stripped.split('/').filter(|p| !p.is_empty()).collect();
        let &stem = parts.last()?;

        // Priority 0: Exact multi-segment module path suffix or directly imported file stem.
        for start in 0..parts.len() {
            if parts.len() - start >= 2 {
                let suffix = parts[start..].join("/");
                if self.exact_path_suffixes.contains(&suffix) {
                    return Some(0);
                }
            }
        }
        if self.file_stems.contains(stem) {
            return Some(0);
        }

        let parent_parts = &parts[..parts.len() - 1];

        // Index / __init__ / mod files represent their enclosing directory module.
        if matches!(stem, "index" | "__init__" | "mod") && !parent_parts.is_empty() {
            for start in 0..parent_parts.len() {
                let sub = parent_parts[start..].join("/");
                if self.exact_path_suffixes.contains(&sub) || self.dir_prefixes.contains(&sub) {
                    return Some(1);
                }
            }
            if let Some(&dir_leaf) = parent_parts.last()
                && self.file_stems.contains(dir_leaf)
            {
                return Some(1);
            }
        }

        // Priority 1: Multi-segment imported package/directory prefix (e.g. `acme/helpers`).
        for start in 0..parent_parts.len() {
            if parent_parts.len() - start >= 2 {
                let sub = parent_parts[start..].join("/");
                if self.dir_prefixes.contains(&sub) {
                    return Some(1);
                }
            }
        }

        // Priority 2: Single-segment imported package directory (e.g. `helpers/*.java`)
        // or explicitly referenced parent/receiver class stem.
        for &dir_seg in parent_parts {
            if !is_generic_root_segment(dir_seg) && self.dir_prefixes.contains(dir_seg) {
                return Some(2);
            }
        }
        if self.referenced_stems.contains(stem) {
            return Some(2);
        }

        None
    }
}

fn is_stdlib_import_prefix(raw: &str) -> bool {
    raw.starts_with("java.")
        || raw.starts_with("javax.")
        || raw.starts_with("jakarta.")
        || raw.starts_with("sun.")
        || raw.starts_with("org.w3c.")
        || raw.starts_with("org.xml.")
        || raw.starts_with("org.ietf.")
}

fn is_generic_root_segment(seg: &str) -> bool {
    matches!(
        seg,
        "com"
            | "org"
            | "net"
            | "io"
            | "edu"
            | "gov"
            | "src"
            | "main"
            | "test"
            | "tests"
            | "java"
            | "kotlin"
            | "scala"
            | "python"
            | "lib"
            | "pkg"
            | "std"
            | "core"
            | "crate"
            | "self"
            | "super"
    )
}

fn strip_known_source_ext(path: &str) -> &str {
    const EXTS: &[&str] = &[
        ".py", ".ts", ".tsx", ".js", ".jsx", ".mjs", ".cjs", ".java", ".kt", ".kts", ".swift",
        ".go", ".rs", ".php", ".rb", ".cs", ".c", ".cc", ".cpp", ".cxx", ".h", ".hh", ".hpp",
        ".hxx", ".sh", ".bash",
    ];
    for ext in EXTS {
        if let Some(stem) = path.strip_suffix(ext) {
            return stem;
        }
    }
    path
}

fn strip_import_suffixes(raw: &str) -> &str {
    let trimmed = raw
        .trim()
        .trim_end_matches(".*")
        .trim_end_matches("::*")
        .trim_end_matches("/*");
    strip_known_source_ext(trimmed)
}

fn clean_type_stem(ty: &str) -> Option<String> {
    let base = ty.split('<').next().unwrap_or(ty).trim();
    let leaf = base.rsplit(['.', ':', '>', '/']).next()?.trim();
    if leaf.len() < 3
        || matches!(
            leaf,
            "String"
                | "Object"
                | "Integer"
                | "Long"
                | "Boolean"
                | "List"
                | "Map"
                | "Set"
                | "HashMap"
                | "ArrayList"
                | "Exception"
                | "RuntimeException"
                | "Throwable"
                | "HttpServlet"
                | "HttpServletRequest"
                | "HttpServletResponse"
                | "Serializable"
                | "Comparable"
                | "Runnable"
                | "AutoCloseable"
                | "Closeable"
        )
    {
        return None;
    }
    Some(leaf.to_ascii_lowercase())
}

fn is_forbidden_ancestor(dir: &Path, canonical_temp: Option<&Path>) -> bool {
    if dir.parent().is_none() {
        return true;
    }
    if canonical_temp.is_some_and(|t| dir == t) {
        return true;
    }
    matches!(
        dir.to_str(),
        Some(
            "/" | "/tmp"
                | "/var"
                | "/var/tmp"
                | "/private/tmp"
                | "/private/var"
                | "/Users"
                | "/home"
        )
    )
}

fn is_project_root(dir: &Path) -> bool {
    PROJECT_ROOT_MARKERS
        .iter()
        .any(|marker| dir.join(marker).exists())
}

fn is_sibling_skip_dir(name: &str, config: &ScanConfig) -> bool {
    SIBLING_SKIP_DIRS.contains(&name) || config.skip_dirs.iter().any(|s| s == name)
}

fn is_properties_or_ini(path: &Path) -> bool {
    path.extension()
        .and_then(|e| e.to_str())
        .is_some_and(|ext| {
            ext.eq_ignore_ascii_case("properties") || ext.eq_ignore_ascii_case("ini")
        })
}

struct SiblingWalkState<'a> {
    canonical_target: &'a Path,
    config: &'a ScanConfig,
    hints: &'a ImportHints,
    max_source_bytes: usize,
    entries_visited: usize,
    visited_dirs: HashSet<PathBuf>,
    visited_files: HashSet<PathBuf>,
    source_candidates: Vec<(u8, String, PathBuf, &'static str)>,
    config_candidates: Vec<PathBuf>,
}

fn walk_sibling_dir(
    root: &Path,
    dir: &Path,
    depth: usize,
    configs_only: bool,
    state: &mut SiblingWalkState<'_>,
) {
    if depth > MAX_SIBLING_WALK_DEPTH || state.entries_visited >= MAX_SIBLING_WALK_ENTRIES {
        return;
    }
    if !state.visited_dirs.insert(dir.to_path_buf()) {
        return;
    }
    let Ok(read_dir) = fs::read_dir(dir) else {
        return;
    };
    let mut entries: Vec<PathBuf> = Vec::new();
    for entry in read_dir.flatten() {
        state.entries_visited += 1;
        if state.entries_visited >= MAX_SIBLING_WALK_ENTRIES {
            break;
        }
        entries.push(entry.path());
    }
    entries.sort();

    for path in entries {
        if state.entries_visited >= MAX_SIBLING_WALK_ENTRIES {
            break;
        }
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if path.is_dir() {
            if is_sibling_skip_dir(name, state.config) {
                continue;
            }
            if path == state.canonical_target || path.starts_with(state.canonical_target) {
                continue;
            }
            if !configs_only {
                let name_lower = name.to_ascii_lowercase();
                let is_common_shared = matches!(
                    name_lower.as_str(),
                    "helpers"
                        | "helper"
                        | "utils"
                        | "util"
                        | "common"
                        | "lib"
                        | "libs"
                        | "core"
                        | "shared"
                        | "src"
                        | "main"
                        | "java"
                        | "kotlin"
                        | "resources"
                        | "config"
                );
                if !is_common_shared && !state.hints.matches_dir_segment(&name_lower) {
                    continue;
                }
            }
            walk_sibling_dir(root, &path, depth + 1, configs_only, state);
            continue;
        }
        if !path.is_file()
            || path == state.canonical_target
            || path.starts_with(state.canonical_target)
        {
            continue;
        }
        if !state.visited_files.insert(path.clone()) {
            continue;
        }

        if is_properties_or_ini(&path) {
            if let Ok(meta) = fs::metadata(&path)
                && (meta.len() as usize) <= MAX_SIBLING_FILE_BYTES
            {
                state.config_candidates.push(path);
            }
            continue;
        }

        if configs_only || !state.hints.has_source_hints() {
            continue;
        }
        let Some(lang_name) = Language::name_for_path(&path) else {
            continue;
        };
        if !is_sast_language(lang_name) || !state.hints.families.contains(&lang_family(lang_name)) {
            continue;
        }
        let Ok(meta) = fs::metadata(&path) else {
            continue;
        };
        if (meta.len() as usize) > state.max_source_bytes {
            continue;
        }
        let rel_path = path
            .strip_prefix(root)
            .map(|r| normalize_uri_path(&r.to_string_lossy()))
            .unwrap_or_else(|_| normalize_uri_path(&path.to_string_lossy()));
        if let Some(prio) = state.hints.match_priority(&rel_path) {
            state
                .source_candidates
                .push((prio, rel_path, path, lang_name));
        }
    }
}

/// Maximum ancestor directory levels climbed when discovering `.properties` / `.ini` resource files
/// (covers deep Maven/Gradle layouts like `<root>/src/main/java/com/acme/app/controllers/`).
const MAX_RESOURCE_PROP_PARENT_LEVELS: usize = 8;

/// Discovers bounded `.properties` / `.ini` configuration files (up to 16 files, <= 256 KiB each)
/// from `target` (or its parent if `target` is a single file), up to 8 ancestor directories up to
/// the project root (stopping at filesystem root or forbidden system/home/temp directories),
/// checking `dir/`, `dir/resources/`, and `dir/src/main/resources/` at every level.
fn discover_resource_properties(target: &Path, config: &ScanConfig) -> ResourceProperties {
    let base_dir = if target.is_dir() {
        target.to_path_buf()
    } else if let Some(p) = target.parent() {
        p.to_path_buf()
    } else {
        return ResourceProperties::default();
    };
    let canonical_base = fs::canonicalize(&base_dir).unwrap_or(base_dir);
    let canonical_temp = fs::canonicalize(std::env::temp_dir()).ok();

    let mut visited_dirs: HashSet<PathBuf> = HashSet::new();
    let mut visited_files: HashSet<PathBuf> = HashSet::new();
    let mut config_paths: Vec<PathBuf> = Vec::new();
    let mut entries_visited = 0usize;

    #[allow(clippy::too_many_arguments)]
    fn walk_props_dir(
        dir: &Path,
        depth: usize,
        max_depth: usize,
        config: &ScanConfig,
        visited_dirs: &mut HashSet<PathBuf>,
        visited_files: &mut HashSet<PathBuf>,
        config_paths: &mut Vec<PathBuf>,
        entries_visited: &mut usize,
    ) {
        if depth > max_depth
            || *entries_visited >= MAX_SIBLING_WALK_ENTRIES
            || config_paths.len() >= MAX_SIBLING_CONFIG_FILES * 2
        {
            return;
        }
        let canon = fs::canonicalize(dir).unwrap_or_else(|_| dir.to_path_buf());
        if !visited_dirs.insert(canon) {
            return;
        }
        let Ok(read_dir) = fs::read_dir(dir) else {
            return;
        };
        let mut entries: Vec<PathBuf> = read_dir.flatten().map(|e| e.path()).collect();
        entries.sort();
        for path in entries {
            if *entries_visited >= MAX_SIBLING_WALK_ENTRIES
                || config_paths.len() >= MAX_SIBLING_CONFIG_FILES * 2
            {
                break;
            }
            *entries_visited += 1;
            let Ok(meta) = fs::symlink_metadata(&path) else {
                continue;
            };
            if meta.file_type().is_symlink() {
                continue;
            }
            if meta.is_dir() {
                if depth < max_depth {
                    let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
                    if !is_sibling_skip_dir(name, config) {
                        walk_props_dir(
                            &path,
                            depth + 1,
                            max_depth,
                            config,
                            visited_dirs,
                            visited_files,
                            config_paths,
                            entries_visited,
                        );
                    }
                }
                continue;
            }
            if !meta.is_file() || meta.len() as usize > MAX_SIBLING_FILE_BYTES {
                continue;
            }
            if is_properties_or_ini(&path) {
                let canon_f = fs::canonicalize(&path).unwrap_or_else(|_| path.clone());
                if visited_files.insert(canon_f) {
                    config_paths.push(path);
                }
            }
        }
    }

    // Strictly shallow checks (`max_depth = 1`) on `canonical_base` and its companion
    // `resources/`, `src/main/resources/`, and `config/` directories.
    let check_level = |dir: &Path,
                       visited_dirs: &mut HashSet<PathBuf>,
                       visited_files: &mut HashSet<PathBuf>,
                       config_paths: &mut Vec<PathBuf>,
                       entries_visited: &mut usize| {
        walk_props_dir(
            dir,
            0,
            1,
            config,
            visited_dirs,
            visited_files,
            config_paths,
            entries_visited,
        );
        for res_dir in [
            dir.join("resources"),
            dir.join("src").join("main").join("resources"),
            dir.join("config"),
        ] {
            if res_dir.is_dir() {
                walk_props_dir(
                    &res_dir,
                    0,
                    1,
                    config,
                    visited_dirs,
                    visited_files,
                    config_paths,
                    entries_visited,
                );
            }
        }
    };

    check_level(
        &canonical_base,
        &mut visited_dirs,
        &mut visited_files,
        &mut config_paths,
        &mut entries_visited,
    );

    // If `canonical_base` is NOT itself a project root, climb up to 8 ancestor directories
    // checking `anc`, `anc/resources`, `anc/src/main/resources`, and `anc/config` (`max_depth = 1`),
    // stopping immediately once a project root marker is reached.
    if !is_project_root(&canonical_base) {
        let mut cur = canonical_base.parent();
        for _ in 0..MAX_RESOURCE_PROP_PARENT_LEVELS {
            let Some(anc) = cur else {
                break;
            };
            if is_forbidden_ancestor(anc, canonical_temp.as_deref()) {
                break;
            }
            check_level(
                anc,
                &mut visited_dirs,
                &mut visited_files,
                &mut config_paths,
                &mut entries_visited,
            );
            if is_project_root(anc) {
                break;
            }
            cur = anc.parent();
        }
    }

    config_paths.sort();
    config_paths.truncate(MAX_SIBLING_CONFIG_FILES);

    let mut properties = ResourceProperties::default();
    for cfg_path in config_paths {
        if let Ok(content) = fs::read_to_string(&cfg_path)
            && content.len() <= MAX_SIBLING_FILE_BYTES
        {
            properties.parse_into(&content);
        }
    }
    properties
}

/// Discovers bounded, import-matched sibling source files (up to 64 files, <= 256 KiB each)
/// and sibling `.properties`/`.ini` config files (up to 16 files) for a scanned file or
/// subdirectory `target` (up to 3 ancestor directories, stopping at project root markers).
///
/// Returned sibling source files are intended solely for `context_only` inter-procedural
/// linking and summary extraction — never for finding emission or `files_scanned` counts.
pub fn discover_sibling_context_files(
    target: &Path,
    lowered_files: &[LoweredFile],
    config: &ScanConfig,
) -> SiblingContext {
    if lowered_files.is_empty() {
        return SiblingContext::default();
    }

    let target_is_dir = target.is_dir();
    let canonical_target = fs::canonicalize(target).unwrap_or_else(|_| target.to_path_buf());
    let canonical_temp = fs::canonicalize(std::env::temp_dir()).ok();

    // When scanning a directory that is itself a project root, everything inside the project
    // was already scanned — do NOT climb into parent directories containing unrelated repos.
    if target_is_dir && is_project_root(&canonical_target) {
        return SiblingContext::default();
    }

    let base_dir = if target_is_dir {
        canonical_target.clone()
    } else if let Some(parent) = canonical_target.parent() {
        parent.to_path_buf()
    } else {
        return SiblingContext::default();
    };

    let mut search_roots: Vec<PathBuf> = Vec::new();
    let mut resource_roots: Vec<PathBuf> = Vec::new();

    // For a single-file target, search its own parent directory first (excluding `canonical_target`).
    if !target_is_dir && !is_forbidden_ancestor(&base_dir, canonical_temp.as_deref()) {
        search_roots.push(base_dir.clone());
    }

    if !is_project_root(&base_dir) {
        let mut cur = base_dir.parent();
        for _ in 0..MAX_SIBLING_PARENT_LEVELS {
            let Some(anc) = cur else {
                break;
            };
            if is_forbidden_ancestor(anc, canonical_temp.as_deref()) {
                break;
            }
            search_roots.push(anc.to_path_buf());

            // For Maven/Gradle-style source trees (`src/main/java/...`), also check the
            // companion `resources/` sibling directory for `.properties` / `.ini` config files.
            if let Some(dir_name) = anc.file_name().and_then(|n| n.to_str())
                && matches!(dir_name, "java" | "kotlin" | "scala" | "groovy")
                && let Some(parent) = anc.parent()
                && !is_forbidden_ancestor(parent, canonical_temp.as_deref())
            {
                let res_dir = parent.join("resources");
                if res_dir.is_dir() {
                    resource_roots.push(res_dir);
                }
            }

            if is_project_root(anc) {
                break;
            }
            cur = anc.parent();
        }
    }

    if search_roots.is_empty() && resource_roots.is_empty() {
        return SiblingContext::default();
    }

    let hints = ImportHints::from_lowered_files(lowered_files);
    let mut visited_dirs = HashSet::new();
    let mut visited_files = HashSet::new();
    if target_is_dir {
        visited_dirs.insert(canonical_target.clone());
    } else {
        visited_files.insert(canonical_target.clone());
    }
    let mut state = SiblingWalkState {
        canonical_target: &canonical_target,
        config,
        hints: &hints,
        max_source_bytes: MAX_SIBLING_FILE_BYTES.min(config.max_file_bytes),
        entries_visited: 0,
        visited_dirs,
        visited_files,
        source_candidates: Vec::new(),
        config_candidates: Vec::new(),
    };

    for root in &search_roots {
        walk_sibling_dir(root, root, 0, false, &mut state);
    }
    for res_root in &resource_roots {
        walk_sibling_dir(res_root, res_root, 0, true, &mut state);
    }

    // Deterministically prioritize directly imported files before package-level siblings,
    // strictly bounded to `MAX_SIBLING_SOURCE_FILES`.
    state
        .source_candidates
        .sort_by(|a, b| (a.0, &a.1, &a.2).cmp(&(b.0, &b.1, &b.2)));
    state.source_candidates.truncate(MAX_SIBLING_SOURCE_FILES);

    let mut source_files = Vec::with_capacity(state.source_candidates.len());
    for (_, rel_path, full_path, lang_name) in state.source_candidates {
        let Ok(content) = fs::read_to_string(&full_path) else {
            continue;
        };
        if content.len() > state.max_source_bytes {
            continue;
        }
        let effective_lang = resolve_effective_language(lang_name, &content);
        source_files.push((rel_path, effective_lang, content));
    }

    state.config_candidates.sort();
    state.config_candidates.truncate(MAX_SIBLING_CONFIG_FILES);

    let mut properties = ResourceProperties::default();
    for cfg_path in state.config_candidates {
        if let Ok(content) = fs::read_to_string(&cfg_path)
            && content.len() <= MAX_SIBLING_FILE_BYTES
        {
            properties.parse_into(&content);
        }
    }

    SiblingContext {
        source_files,
        properties,
    }
}

fn deduplicate_and_sort(findings: Vec<Finding>) -> Vec<Finding> {
    let mut by_key: HashMap<(String, String, u32, u32), Finding> =
        HashMap::with_capacity(findings.len());
    for f in findings {
        let key = (
            f.rule_id.clone(),
            f.location.path.clone(),
            f.location.start_line,
            f.location.start_col,
        );
        match by_key.get_mut(&key) {
            Some(existing) => {
                // Keep higher severity or richer trace on collision.
                if f.severity > existing.severity || f.trace.len() > existing.trace.len() {
                    *existing = f;
                }
            }
            None => {
                by_key.insert(key, f);
            }
        }
    }

    let mut out: Vec<Finding> = by_key.into_values().collect();
    out.sort_by(|a, b| {
        (
            Reverse(a.severity),
            a.location.path.as_str(),
            a.location.start_line,
            a.location.start_col,
            a.rule_id.as_str(),
            a.message.as_str(),
        )
            .cmp(&(
                Reverse(b.severity),
                b.location.path.as_str(),
                b.location.start_line,
                b.location.start_col,
                b.rule_id.as_str(),
                b.message.as_str(),
            ))
    });
    out
}
