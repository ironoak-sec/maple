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
//! 5. Demand-driven symbolic string evaluation (`maple_lower::value_graph`) + Ironoak Differential AST
//!    prover (`maple_verify::{prove_differential_ast, detect_and_prove_embedded_shape}`) for
//!    false-positive suppression, wrong-slot sanitizer bypass detection, and zero-catalog sink discovery.

use std::cmp::Reverse;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use ironoak::{Language, Limits, ParallelConfig, Parser, parse_polyglot_map};
use ironoak_ir::{FileId, FileIr, WorkspaceIr, lower_tree};
use maple_abi::{
    ALL_SOURCE_BITS, ALL_TYPESTATE_BITS, HAZ_XSS, MAPLE_ERR_HIT_CAP, MAPLE_ERR_KEY_CAP,
    MAPLE_MAX_PARAMS, MAPLE_NO_ORIGIN, MapleBlock, MapleCharSet128, MapleFuncSummary, MapleInst,
    MapleNeedle, OP_CALL_SUMMARY, OP_COPY, OP_KILL, OP_RETURN, OP_SINK, OP_SOURCE, OP_TYPESTATE,
    PARAM_TAG_MASK, TS_MAYBE_NULL, TS_OP_SET,
};
use maple_lower::{
    CallFeatureInput, InferredApiRole, InferredConfigRole, InferredGraphRole, LinkedWorkspace,
    LoweredFile, LoweredFunction, RepoConfigDistribution, WorkspaceFuncs,
    analyze_repo_graph_context, eval_call_boundary_sinks, eval_symbolic_string,
    extract_config_secret_features, infer_config_secret_with_model, infer_graph_role_with_model,
    link_workspace, loaded_config_secret_model, loaded_v3_model, lower_file_with_properties,
    mnet::split_ident, rule_by_id,
};
use maple_runtime::{
    SolverScratch, compose_summaries, index_lines, scan_bytes, solve_cfg_summary_only_with_masks,
    solve_cfg_with_masks,
};
use maple_verify::{
    DifferentialVerdict, EmbeddedLang, HoleConstraint, IacFinding, PathVerdict, UrlVerdict,
    all_iac_rules, all_polyglot_static_rules, analyze_iac_file, analyze_polyglot_static_file,
    default_required_charset_for_rule, detect_and_prove_embedded_shape, format_witness_chars,
    prove_differential_ast, prove_path_containment, prove_url_origin_invariance,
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

            // Retry once with Ironoak's auto-growing Parser if fixed parallel limits were exhausted.
            let tree_res = match res {
                Ok(tree) => Ok(tree),
                Err(_) => {
                    let lang = Language::by_name(lang_name).expect("validated Ironoak language");
                    Parser::new(lang).parse(src)
                }
            };

            match tree_res {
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

    // Distributional Config/Secret MNET0003 (`config_secret_v3.mnet`):
    // Only scan config files when at least one `MAPLE-CFG-001` finding was emitted (0 ms overhead otherwise).
    let has_cfg_secret_finding = parsed_items.iter().any(|item| {
        let lang_name = all_inputs[item.file_idx].1;
        matches!(lang_name, "json" | "toml" | "yaml")
            && item
                .iac_findings
                .iter()
                .any(|f| f.rule_id == "MAPLE-CFG-001")
    });
    let cfg_dist_and_model = if has_cfg_secret_finding
        && let Some(cfg_model) = loaded_config_secret_model()
    {
        let mut dist = RepoConfigDistribution::new();
        for (idx, (_, lang_name, orig_src)) in all_inputs.iter().take(target_count).enumerate() {
            if matches!(*lang_name, "json" | "toml" | "yaml") {
                let src = effective_source(orig_src, &expanded_sources[idx]);
                collect_config_kv_observations(lang_name, src, &mut dist);
            }
        }
        Some((dist, cfg_model))
    } else {
        None
    };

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
            if iac_f.rule_id == "MAPLE-CFG-001"
                && matches!(lang_name, "json" | "toml" | "yaml")
                && let Some((ref repo_cfg_dist, cfg_model)) = cfg_dist_and_model
                && should_suppress_cfg_secret_mnet(
                    &iac_f,
                    lang_name,
                    src,
                    &line_tables[idx],
                    repo_cfg_dist,
                    cfg_model,
                )
            {
                stats.secondary_suppressed += 1;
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

                    let tree_res = match res {
                        Ok(tree) => Ok(tree),
                        Err(_) => {
                            let lang =
                                Language::by_name(lang_name).expect("validated Ironoak language");
                            Parser::new(lang).parse(src)
                        }
                    };

                    let lowered = tree_res.ok().map(|tree| {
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

        // Build O(1) global-ID function lookup view shared across Pass 1 & Pass 3.
        let ws_funcs = WorkspaceFuncs::new(&lowered_files);

        // Pass 1a: Extract summaries for all leaf functions (zero outgoing call edges)
        // in parallel across `config.max_workers` threads. Every leaf reads zero entries
        // from `summaries` and writes exclusively to its own `summaries[gid]` slot.
        let p1_workers = effective_workers(config.max_workers, leaf_gids.len());
        if p1_workers <= 1 {
            for &gid in &leaf_gids {
                if let Some(summary) = solve_pass1_summary(
                    gid,
                    &linked,
                    &lowered_files,
                    &ws_funcs,
                    &summaries,
                    &mut scratch,
                ) {
                    summaries[gid] = summary;
                }
            }
        } else {
            let chunk_size = leaf_gids.len().div_ceil(p1_workers);
            let summaries_ref: &[MapleFuncSummary] = &summaries;
            let linked_ref = &linked;
            let lowered_ref = &lowered_files;
            let ws_ref = &ws_funcs;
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
                                    ws_ref,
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
            if let Some(summary) = solve_pass1_summary(
                gid,
                &linked,
                &lowered_files,
                &ws_funcs,
                &summaries,
                &mut scratch,
            ) {
                summaries[gid] = summary;
            }
        }

        // Pass 1.5: Whole-Repository Graph + Structural + Lattice `MNET0003` (`api_role_v3.mnet`)
        // Assembly INT8 inference (`768 -> 32 -> 28`) via `maple_runtime::infer_int8`.
        let mut discovered_assertion_guards: HashSet<String> = HashSet::new();
        let mut discovered_nonnull_contracts: HashSet<String> = HashSet::new();
        let mut discovered_framework_wrappers: HashSet<usize> = HashSet::new();

        if linked.total_functions >= 4
            && let Some(v3_model) = loaded_v3_model()
        {
            let source_slices: Vec<&str> = lowered_files
                .iter()
                .map(|lf| {
                    let fidx = lf.file_id as usize;
                    effective_source(&all_inputs[fidx].2, &expanded_sources[fidx])
                })
                .collect();
            let repo_ctx =
                analyze_repo_graph_context(&lowered_files, &linked, &summaries, &source_slices);

            // Classify workspace functions with combined lexical + graph + Pass 1 lattice features.
            for (gid, &(lf_idx, fn_idx)) in linked.func_locations.iter().enumerate() {
                let lf = &lowered_files[lf_idx];
                let func = &lf.functions[fn_idx];
                if func.name == "<top_level>" {
                    continue;
                }
                let Some(gf) = repo_ctx.features_for_func(gid as u32) else {
                    continue;
                };
                let recv = func.class_name.as_deref().unwrap_or("");
                let call_input = CallFeatureInput {
                    callee_name: &func.name,
                    receiver_raw: recv,
                    receiver_type: recv,
                    arg_count: func.num_params as usize,
                    lang: lf.language,
                    ..Default::default()
                };
                match infer_graph_role_with_model(v3_model, &call_input, Some(gf)) {
                    Some(InferredGraphRole::AssertionGuard) => {
                        discovered_assertion_guards.insert(func.name.clone());
                    }
                    Some(InferredGraphRole::NonnullContract) => {
                        if gf.ret_used_sites >= 4 && !is_explicit_nullable_stdlib(&func.name) {
                            discovered_nonnull_contracts.insert(func.name.clone());
                        }
                    }
                    Some(InferredGraphRole::FrameworkSinkWrapper) => {
                        if target_count >= 10
                            && !func.is_entrypoint
                            && !gf.has_http_caller
                            && !gf.body_has_external_source
                            && gf.body_has_direct_sink
                            && gf.in_degree >= 1
                            && gf.has_internal_caller
                        {
                            discovered_framework_wrappers.insert(gid);
                        }
                    }
                    Some(InferredGraphRole::Api(InferredApiRole::Sanitize {
                        clear_hazards,
                        charset,
                    })) if !gf.body_has_direct_sink && !gf.body_has_external_source => {
                        let n_params = (summaries[gid].num_params as usize).min(MAPLE_MAX_PARAMS);
                        for p in 0..n_params {
                            summaries[gid].param_to_ret[p] &= !clear_hazards;
                            if summaries[gid].param_to_ret[p] != 0
                                || !summaries[gid].param_charset_out[p].is_empty()
                            {
                                if summaries[gid].param_charset_out[p].is_empty() {
                                    summaries[gid].param_charset_out[p] = charset;
                                } else {
                                    summaries[gid].param_charset_out[p] =
                                        summaries[gid].param_charset_out[p].intersect(charset);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }

            // Classify discovered C/C++ `#define` function-like macros.
            for (macro_name, macro_info) in &repo_ctx.macro_features {
                let lang = lowered_files
                    .get(macro_info.file_idx)
                    .map_or("c", |lf| lf.language);
                let call_input = CallFeatureInput {
                    callee_name: macro_name,
                    arg_count: macro_info.params.len(),
                    lang,
                    ..Default::default()
                };
                if matches!(
                    infer_graph_role_with_model(v3_model, &call_input, Some(&macro_info.features)),
                    Some(InferredGraphRole::AssertionGuard)
                ) {
                    discovered_assertion_guards.insert(macro_name.clone());
                }
            }

            // Classify unresolved external callees using repo-wide caller belief ratios.
            for (ext_name, ext_feats) in &repo_ctx.external_callee_features {
                if ext_feats.ret_used_sites < 4 || is_explicit_nullable_stdlib(ext_name) {
                    continue;
                }
                let call_input = CallFeatureInput {
                    callee_name: ext_name,
                    arg_count: 1,
                    ..Default::default()
                };
                if matches!(
                    infer_graph_role_with_model(v3_model, &call_input, Some(ext_feats)),
                    Some(InferredGraphRole::NonnullContract)
                ) {
                    discovered_nonnull_contracts.insert(ext_name.clone());
                }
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
            ws_funcs: &ws_funcs,
            all_inputs: &all_inputs,
            expanded_sources: &expanded_sources,
            line_tables: &line_tables,
            summaries: &summaries,
            has_caller: &has_caller,
            file_has_explicit_entrypoint: &file_has_explicit_entrypoint,
            discovered_assertion_guards: &discovered_assertion_guards,
            discovered_nonnull_contracts: &discovered_nonnull_contracts,
            discovered_framework_wrappers: &discovered_framework_wrappers,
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
    ws_funcs: &'a WorkspaceFuncs<'a>,
    all_inputs: &'a [(String, &'static str, String)],
    expanded_sources: &'a [Option<String>],
    line_tables: &'a [Vec<u32>],
    summaries: &'a [MapleFuncSummary],
    has_caller: &'a [bool],
    file_has_explicit_entrypoint: &'a [bool],
    discovered_assertion_guards: &'a HashSet<String>,
    discovered_nonnull_contracts: &'a HashSet<String>,
    discovered_framework_wrappers: &'a HashSet<usize>,
}

fn solve_pass1_summary(
    gid: usize,
    linked: &LinkedWorkspace,
    lowered_files: &[LoweredFile],
    ws_funcs: &WorkspaceFuncs<'_>,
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

    // Theorem A: Body-Driven Closed-Delimiter Token Synthesis.
    // If every `OP_RETURN` in `func` either already cleared `HAZ_SQLI` / narrowed to SQL-safe
    // characters OR evaluates via `ValueGraph` to a closed quote/bracket pair (`"..."`, `'...'`,
    // `` `...` ``, `[...]`) whose interior holes' `MapleCharSet128` all exclude the closing
    // delimiter, then `func` is mathematically proven to return a closed quoted token -> clear
    // `HAZ_SQLI` on `param_to_ret` and export atomic identifier charset (`alnum + '_'`).
    synthesize_closed_delimiter_return_summary(gid, func, ws_funcs, scratch, &mut summary);

    // Theorem B: Pure-IR File-Inclusion Path Containment Summary Proof.
    // If every `OP_SINK(rule=10)` in `func` is a file-inclusion sink (paired with `OP_SINK(rule=4)`
    // at the same variable & span, NOT `eval`) and every one proves `PathVerdict::PathInvariant`
    // via `ValueGraph` + `prove_path_containment`, clear `HAZ_CODEI` from `param_to_sink`.
    refine_file_include_codei_summary(gid, func, ws_funcs, summaries, scratch, &mut summary);

    Some(summary)
}

/// Returns true iff `inst_idx` in `func` is a file-inclusion `OP_SINK(rule=10)` paired in pure IR
/// with an `OP_SINK(rule=4)` on the same variable and source span (e.g. PHP `require`/`include`).
fn is_ir_file_include_sink(func: &LoweredFunction, inst_idx: usize) -> bool {
    let Some(inst) = func.insts.get(inst_idx) else {
        return false;
    };
    if inst.op != maple_abi::OP_SINK || inst.dst != 10 {
        return false;
    }
    let span = func.inst_spans.get(inst_idx).copied();
    inst_idx > 0
        && func.insts.get(inst_idx - 1).is_some_and(|prev| {
            prev.op == maple_abi::OP_SINK
                && prev.dst == 4
                && prev.src1 == inst.src1
                && func.inst_spans.get(inst_idx - 1).copied() == span
        })
}

fn block_idx_of_inst(func: &LoweredFunction, inst_idx: usize) -> Option<usize> {
    func.blocks.iter().position(|b| {
        let s = b.inst_start as usize;
        let e = s + b.inst_len as usize;
        inst_idx >= s && inst_idx < e
    })
}

fn synthesize_closed_delimiter_return_summary(
    gid: usize,
    func: &LoweredFunction,
    ws_funcs: &WorkspaceFuncs<'_>,
    scratch: &SolverScratch,
    summary: &mut MapleFuncSummary,
) {
    let n_params = (summary.num_params as usize).min(MAPLE_MAX_PARAMS);
    if !summary.param_to_ret[..n_params]
        .iter()
        .any(|&m| (m & maple_abi::HAZ_SQLI) != 0)
    {
        return;
    }
    let sql_breakers = MapleCharSet128::from_bytes(b"'\"`; ()-=/*\\");
    let mut saw_return = false;
    let mut saw_closed_quote_return = false;

    for (idx, inst) in func.insts.iter().enumerate() {
        if inst.op != maple_abi::OP_RETURN {
            continue;
        }
        saw_return = true;
        let Some(blk) = block_idx_of_inst(func, idx) else {
            return;
        };
        let slot = scratch.block_out_slot(blk, inst.src1).unwrap_or_default();
        if (slot.taint & maple_abi::HAZ_SQLI) == 0
            || (!slot.charset.is_empty() && slot.charset.intersect(sql_breakers).is_empty())
        {
            continue;
        }
        let Some(sym) = eval_symbolic_string(ws_funcs, gid as u32, inst.src1, idx as u32) else {
            return;
        };
        let trimmed = sym.template.trim();
        let delim_pair = if trimmed.starts_with('"') && trimmed.ends_with('"') {
            Some((b'"', b'"'))
        } else if trimmed.starts_with('\'') && trimmed.ends_with('\'') {
            Some((b'\'', b'\''))
        } else if trimmed.starts_with('`') && trimmed.ends_with('`') {
            Some((b'`', b'`'))
        } else if trimmed.starts_with('[') && trimmed.ends_with(']') {
            Some((b'[', b']'))
        } else {
            None
        };
        let Some((_, close_q)) = delim_pair else {
            return;
        };
        if trimmed.len() < 2 || sym.holes.is_empty() {
            return;
        }
        let inner = &trimmed[1..trimmed.len() - 1];
        if inner.as_bytes().contains(&close_q) {
            return;
        }
        // Every dynamic hole inside the quoted token must have a proven charset excluding `close_q`.
        let all_holes_escape_close = sym.holes.iter().all(|h| {
            let hslot = scratch
                .block_out_slot(h.block_idx as usize, h.var_id)
                .unwrap_or_default();
            !hslot.charset.is_empty() && !hslot.charset.contains_byte(close_q)
        });
        if !all_holes_escape_close {
            return;
        }
        saw_closed_quote_return = true;
    }

    if saw_return && saw_closed_quote_return {
        let ident_cs = MapleCharSet128::alnum().with_byte(b'_');
        for p in 0..n_params {
            if (summary.param_to_ret[p] & maple_abi::HAZ_SQLI) != 0 {
                summary.param_to_ret[p] &= !maple_abi::HAZ_SQLI;
                summary.param_charset_out[p] = if summary.param_charset_out[p].is_empty() {
                    ident_cs
                } else {
                    summary.param_charset_out[p].intersect(ident_cs)
                };
            }
        }
    }
}

fn refine_file_include_codei_summary(
    gid: usize,
    func: &LoweredFunction,
    ws_funcs: &WorkspaceFuncs<'_>,
    summaries: &[MapleFuncSummary],
    scratch: &SolverScratch,
    summary: &mut MapleFuncSummary,
) {
    let n_params = (summary.num_params as usize).min(MAPLE_MAX_PARAMS);
    if !summary.param_to_sink[..n_params]
        .iter()
        .any(|&m| (m & maple_abi::HAZ_CODEI) != 0)
    {
        return;
    }
    let mut saw_codei_sink = false;
    for (idx, inst) in func.insts.iter().enumerate() {
        if inst.op == maple_abi::OP_CALL_SUMMARY {
            let target = inst.imm as usize;
            if let Some(callee_sum) = summaries.get(target)
                && callee_sum
                    .param_to_sink
                    .iter()
                    .any(|&m| (m & maple_abi::HAZ_CODEI) != 0)
            {
                return;
            }
            continue;
        }
        if inst.op != maple_abi::OP_SINK || inst.dst != 10 {
            continue;
        }
        saw_codei_sink = true;
        if !is_ir_file_include_sink(func, idx) {
            return;
        }
        let Some(sym) = eval_symbolic_string(ws_funcs, gid as u32, inst.src1, idx as u32) else {
            return;
        };
        let (holes, _, _) = build_hole_constraints(&sym, scratch, None, Some(maple_abi::HAZ_PATH));
        if !matches!(
            prove_path_containment(&sym.template, &holes),
            PathVerdict::PathInvariant { .. }
        ) {
            return;
        }
    }
    if saw_codei_sink {
        for slot in &mut summary.param_to_sink[..n_params] {
            *slot &= !maple_abi::HAZ_CODEI;
        }
    }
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
        && !func.is_non_public
        && func.num_params > 0
        && is_public_library_api_name(&func.name)
        && !is_unit_test_function(path, &func.name, func.class_name.as_deref());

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
    let mut emitted_spans: HashSet<(u32, u32)> = HashSet::new();

    for &hit in scratch.hits() {
        // Report hits backed by explicit attacker sources (`ALL_SOURCE_BITS`),
        // unified typestate violations (`ALL_TYPESTATE_BITS`), OR parameter-derived
        // injection hits on uncalled public library root APIs.
        let has_explicit_source = (hit.taint_mask & ALL_SOURCE_BITS) != 0;
        let is_typestate_hit = (hit.sink_mask & ALL_TYPESTATE_BITS) != 0;
        if !has_explicit_source && !is_typestate_hit && !allow_library_root_param_hits {
            continue;
        }
        // Pass 1.5 MNET0003 FrameworkSinkWrapper suppression: skip speculative param-only
        // noise inside internal framework sink wrappers (never suppressing explicit external
        // sources or HTTP-reachable callees).
        if !has_explicit_source
            && !is_typestate_hit
            && (hit.taint_mask & PARAM_TAG_MASK) != 0
            && ctx.discovered_framework_wrappers.contains(&gid)
        {
            *sec_suppressed += 1;
            continue;
        }
        // Pass-Through Wrapper Theorem: for uncalled library functions with NO explicit attacker
        // source (`!has_explicit_source && !is_typestate_hit`), suppress bare pass-through
        // framework primitives (`executemany(query, args)`, `fetchInternal(input, init)`,
        // `unserialize($v)`, `console.error(msg)`) while preserving both erasure-shape library
        // APIs and genuine whole-payload handlers (`restoreCart`, `parseFeed`, `fetchWebhook`).
        if !has_explicit_source
            && !is_typestate_hit
            && is_param_only_pass_through_wrapper(ctx, gid, func, &hit, src)
        {
            *sec_suppressed += 1;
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
        let mut diff_decided = false;

        // Primitive #1: Demand-driven backward IR evaluation + Ironoak Differential AST-Invariance
        // proof across all holes for SQL / Bash / HTML / Python / JavaScript sinks (including
        // bidirectional call-boundary composition when the hit arrives via `OP_CALL_SUMMARY`).
        if !is_typestate_hit
            && let Some(embedded_lang) = embedded_lang_for_rule(hit.rule_id, lang_name)
        {
            let fb_cs = (!hit_charset.is_empty()).then_some(hit_charset);
            let is_call_hit = func_insts
                .get(hit.inst_idx as usize)
                .is_some_and(|i| i.op == OP_CALL_SUMMARY);
            if is_call_hit
                && let Some(cs) = func.call_sites.iter().find(|c| c.inst_idx == hit.inst_idx)
                && !cs.resolved_targets.is_empty()
            {
                let boundaries = eval_call_boundary_sinks(ctx.ws_funcs, gid as u32, cs);
                let mut checked_any = false;
                let mut mutated_detail: Option<(&'static str, String)> = None;
                for b in boundaries {
                    if b.known_rule_id.is_some() && b.known_rule_id != Some(hit.rule_id) {
                        continue;
                    }
                    let (holes, _, _) = build_hole_constraints(&b.template, scratch, fb_cs, None);
                    match prove_differential_ast(embedded_lang, &b.template.template, &holes) {
                        DifferentialVerdict::AstInvariant { .. } => {
                            checked_any = true;
                        }
                        DifferentialVerdict::AstMutated {
                            slot_description,
                            witness_chars,
                            ..
                        } => {
                            checked_any = true;
                            let detail = if !witness_chars.is_empty() {
                                format!(
                                    "{slot_description}; witness chars {}",
                                    format_witness_chars(witness_chars)
                                )
                            } else {
                                slot_description
                            };
                            mutated_detail = Some((embedded_lang.lang_name(), detail));
                            break;
                        }
                        DifferentialVerdict::Inconclusive => {}
                    }
                }
                if let Some((sl, detail)) = mutated_detail {
                    *sec_verified += 1;
                    verified_ctx = Some((sl, detail));
                    diff_decided = true;
                } else if checked_any {
                    *sec_suppressed += 1;
                    suppressed = true;
                    diff_decided = true;
                }
            } else if let Some(sym) =
                eval_symbolic_string(ctx.ws_funcs, gid as u32, hit.var_id as u16, hit.inst_idx)
            {
                let (holes, _, _) = build_hole_constraints(&sym, scratch, fb_cs, None);
                match prove_differential_ast(embedded_lang, &sym.template, &holes) {
                    DifferentialVerdict::AstInvariant { .. } => {
                        *sec_suppressed += 1;
                        suppressed = true;
                        diff_decided = true;
                    }
                    DifferentialVerdict::AstMutated {
                        slot_description,
                        witness_chars,
                        ..
                    } => {
                        *sec_verified += 1;
                        let detail = if !witness_chars.is_empty() {
                            format!(
                                "{slot_description}; witness chars {}",
                                format_witness_chars(witness_chars)
                            )
                        } else {
                            slot_description
                        };
                        verified_ctx = Some((embedded_lang.lang_name(), detail));
                        diff_decided = true;
                    }
                    DifferentialVerdict::Inconclusive => {}
                }
            }
        }

        // On-demand quoted-slot breakout check for XPathI (rule 9): when every `__MAPLE_H{i}__`
        // hole in the reconstructed XPath expression sits strictly inside `'...'` or `"..."` and
        // `hit_charset` excludes the enclosing quote character, prove safety and suppress.
        if !diff_decided
            && hit.rule_id == 9
            && !is_typestate_hit
            && !hit_charset.is_empty()
            && let Some(sym) =
                eval_symbolic_string(ctx.ws_funcs, gid as u32, hit.var_id as u16, hit.inst_idx)
            && let Some(req_cs) = xpath_quoted_slot_breakout_charset(&sym.template)
            && hit_charset.intersect(req_cs).is_empty()
        {
            *sec_suppressed += 1;
            suppressed = true;
            diff_decided = true;
        }

        // On-demand Path Traversal algebraic containment proof (rule 4, plus pure-IR file-inclusion
        // sinks on rule 10 such as PHP `require`/`include` paired with `OP_SINK(rule=4)`):
        // proves directory containment over POSIX/Win32 path grammar + per-hole MapleCharSet128.
        let is_path_or_include_sink =
            hit.rule_id == 4 || is_ir_file_include_sink(func, hit.inst_idx as usize);
        if !diff_decided
            && is_path_or_include_sink
            && !is_typestate_hit
            && let Some(sym) =
                eval_symbolic_string(ctx.ws_funcs, gid as u32, hit.var_id as u16, hit.inst_idx)
        {
            let fb_cs = (!hit_charset.is_empty()).then_some(hit_charset);
            let (holes, _, _) =
                build_hole_constraints(&sym, scratch, fb_cs, Some(maple_abi::HAZ_PATH));
            match prove_path_containment(&sym.template, &holes) {
                PathVerdict::PathInvariant { .. } => {
                    *sec_suppressed += 1;
                    suppressed = true;
                    diff_decided = true;
                }
                PathVerdict::PathEscapable {
                    witness_chars,
                    detail,
                    ..
                } => {
                    *sec_verified += 1;
                    let d = if !witness_chars.is_empty() {
                        format!("{detail}; witness chars {witness_chars:?}")
                    } else {
                        detail
                    };
                    verified_ctx = Some(("path", d));
                    diff_decided = true;
                }
                PathVerdict::Inconclusive => {}
            }
        }

        // On-demand RFC 3986 / WHATWG URL authority & origin invariance proof for SSRF (rule 5)
        // and Open Redirect (rule 11).
        if !diff_decided
            && matches!(hit.rule_id, 5 | 11)
            && !is_typestate_hit
            && let Some(sym) =
                eval_symbolic_string(ctx.ws_funcs, gid as u32, hit.var_id as u16, hit.inst_idx)
        {
            let fb_cs = (!hit_charset.is_empty()).then_some(hit_charset);
            let haz = if hit.rule_id == 5 {
                maple_abi::HAZ_SSRF
            } else {
                maple_abi::HAZ_REDIRECT
            };
            let (holes, _, _) = build_hole_constraints(&sym, scratch, fb_cs, Some(haz));
            match prove_url_origin_invariance(&sym.template, &holes, hit.rule_id) {
                UrlVerdict::OriginInvariant { .. } => {
                    // Raw HTTP header setters (`AddHeader("Location", "/path?x=" + data)`) remain
                    // vulnerable to CRLF Response Splitting (CWE-113) even when the URL prefix is
                    // origin-invariant, unless `\r` and `\n` have been stripped from `hit_charset`.
                    let is_raw_header_crlf = hit.rule_id == 11
                        && (hit_charset.is_empty()
                            || hit_charset.contains_byte(b'\r')
                            || hit_charset.contains_byte(b'\n'))
                        && func
                            .inst_spans
                            .get(hit.inst_idx as usize)
                            .and_then(|&(s, e)| src.get(s as usize..e as usize))
                            .is_some_and(|snippet| {
                                let low = snippet.to_ascii_lowercase();
                                low.contains("addheader")
                                    || low.contains("setheader")
                                    || low.contains("putheader")
                                    || low.contains("appendheader")
                                    || low.contains("header(")
                                    || low.contains("headers.add(")
                                    || low.contains("headers.set(")
                            });
                    if !is_raw_header_crlf {
                        *sec_suppressed += 1;
                        suppressed = true;
                        diff_decided = true;
                    }
                }
                UrlVerdict::OriginMutable {
                    witness_chars,
                    detail,
                    ..
                } => {
                    if hit.rule_id == 5 && is_ssrf_authority_invariant(&sym, scratch, hit_charset) {
                        *sec_suppressed += 1;
                        suppressed = true;
                    } else {
                        *sec_verified += 1;
                        let d = if !witness_chars.is_empty() {
                            format!("{detail}; witness chars {witness_chars:?}")
                        } else {
                            detail
                        };
                        verified_ctx = Some(("url", d));
                    }
                    diff_decided = true;
                }
                UrlVerdict::Inconclusive => {
                    if hit.rule_id == 5 && is_ssrf_authority_invariant(&sym, scratch, hit_charset) {
                        *sec_suppressed += 1;
                        suppressed = true;
                        diff_decided = true;
                    }
                }
            }
        }

        // CharSet128 grammar-slot fallback when differential AST proof was inconclusive or N/A.
        if !diff_decided
            && !is_typestate_hit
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
        if hit.rule_id == 22 {
            if !ctx.discovered_assertion_guards.is_empty()
                && is_null_deref_guarded_by_discovered_assertion(
                    func,
                    src,
                    hit.inst_idx,
                    hit.var_id as u16,
                    hit.origin_inst,
                    (sink_start, sink_end),
                    ctx.discovered_assertion_guards,
                )
            {
                *sec_suppressed += 1;
                continue;
            }
            if !ctx.discovered_nonnull_contracts.is_empty()
                && is_null_deref_from_nonnull_contract(
                    func,
                    src,
                    line_offsets,
                    hit.var_id as u16,
                    hit.origin_inst,
                    ctx.discovered_nonnull_contracts,
                )
            {
                *sec_suppressed += 1;
                continue;
            }
        }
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

        emitted_spans.insert((rule.rule_id, sink_start));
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

    // Primitive #1: Unified differential wrong-slot sanitizer bypass across ALL Ironoak-compiled
    // sinks (SQL, Bash, HTML, Python/JS). When a coarse `OP_SANITIZE` cleared the hazard bit
    // while narrowing `MapleCharSet128` (`charset != ALL && !charset.is_empty()`), Ironoak's own
    // parser proves whether surviving characters still mutate the target language's AST
    // (e.g. `escape_sql` in unquoted `WHERE id = {u}`, `html.escape` in `<a href>` / `<script>`,
    // or `[a-zA-Z0-9_]` in unquoted `eval(f"calc({u})")`).
    for (blk_idx, blk) in func.blocks.iter().enumerate() {
        if scratch.block_reach().get(blk_idx).copied().unwrap_or(0) == 0 {
            continue;
        }
        let start = blk.inst_start as usize;
        let end = start
            .saturating_add(blk.inst_len as usize)
            .min(func_insts.len());
        for (local_i, inst) in func_insts[start..end].iter().enumerate() {
            if inst.op != OP_SINK {
                continue;
            }
            let inst_idx = (start + local_i) as u32;
            if hit_inst_indices.contains(&inst_idx) {
                continue;
            }
            let rule_id = inst.dst as u32;
            let Some(embedded_lang) = embedded_lang_for_rule(rule_id, lang_name) else {
                continue;
            };
            let arg_var = inst.src1;
            let Some(arg_slot) = scratch.block_out_slot(blk_idx, arg_var) else {
                continue;
            };
            if (arg_slot.taint & ALL_SOURCE_BITS) == 0
                || arg_slot.charset.is_empty()
                || arg_slot.charset == MapleCharSet128::ALL
            {
                continue;
            }
            let Some(sym) = eval_symbolic_string(ctx.ws_funcs, gid as u32, arg_var, inst_idx)
            else {
                continue;
            };
            let (holes, has_ext, _) =
                build_hole_constraints(&sym, scratch, None, Some(embedded_lang.hazard_bit()));
            if !has_ext {
                continue;
            }
            match prove_differential_ast(embedded_lang, &sym.template, &holes) {
                DifferentialVerdict::AstMutated {
                    var_id,
                    rule_id: proved_rule_id,
                    lang,
                    slot_description,
                    witness_probe,
                    witness_chars,
                    ..
                } => {
                    let span = func
                        .inst_spans
                        .get(inst_idx as usize)
                        .copied()
                        .unwrap_or((func.start_byte, func.end_byte));
                    if !emitted_spans.insert((proved_rule_id, span.0)) {
                        hit_inst_indices.insert(inst_idx);
                        continue;
                    }
                    emit_differential_shape_finding(
                        func,
                        path,
                        lang_name,
                        src,
                        line_offsets,
                        scratch,
                        inst_idx,
                        span,
                        "sanitized sink",
                        var_id,
                        blk_idx,
                        proved_rule_id,
                        lang,
                        &slot_description,
                        &witness_probe,
                        witness_chars,
                        None,
                        ctx,
                        out_findings,
                        sec_verified,
                    );
                    hit_inst_indices.insert(inst_idx);
                }
                DifferentialVerdict::AstInvariant { .. } => {
                    *sec_suppressed += 1;
                    hit_inst_indices.insert(inst_idx);
                }
                DifferentialVerdict::Inconclusive => {}
            }
        }
    }

    // Primitive #1: Demand-driven zero-catalog differential AST proof for tainted escaping
    // external calls AND bidirectional call-boundary composition across resolved callees
    // (wrapper sinks, split-boundary shapes, and cross-file OOP runners).
    let allow_param_shape =
        allow_library_root_param_hits && !ctx.discovered_framework_wrappers.contains(&gid);
    let mut tainted_receivers: HashSet<u16> = HashSet::new();
    for cs in &func.call_sites {
        let blk = cs.block_idx as usize;
        if scratch.block_reach().get(blk).copied().unwrap_or(0) == 0 {
            continue;
        }
        let arg_tainted = cs.arg_vars.iter().any(|&av| {
            scratch.block_out_slot(blk, av).is_some_and(|s| {
                (s.taint & ALL_SOURCE_BITS) != 0
                    || (allow_param_shape && (s.taint & PARAM_TAG_MASK) != 0)
            })
        });
        let recv_tainted = cs.receiver_var.is_some_and(|rv| {
            tainted_receivers.contains(&rv)
                || scratch.block_out_slot(blk, rv).is_some_and(|s| {
                    (s.taint & ALL_SOURCE_BITS) != 0
                        || (allow_param_shape && (s.taint & PARAM_TAG_MASK) != 0)
                })
        });
        if arg_tainted || recv_tainted {
            if let Some(rv) = cs.receiver_var {
                tainted_receivers.insert(rv);
            }
            tainted_receivers.insert(cs.ret_var);
        }
    }
    if !tainted_receivers.is_empty() {
        for inst in func_insts {
            if inst.op == OP_COPY && tainted_receivers.contains(&inst.src1) {
                tainted_receivers.insert(inst.dst);
            }
        }
    }

    for cs in &func.call_sites {
        if hit_inst_indices.contains(&cs.inst_idx) {
            continue;
        }
        let blk = cs.block_idx as usize;
        if scratch.block_reach().get(blk).copied().unwrap_or(0) == 0 {
            continue;
        }

        if cs.resolved_targets.is_empty() {
            if is_non_execution_log_or_format_call(&cs.method_name)
                || is_non_execution_builtin_or_predicate(&cs.method_name)
            {
                continue;
            }
            for &arg_var in &cs.arg_vars {
                let Some(arg_slot) = scratch.block_out_slot(blk, arg_var) else {
                    continue;
                };
                let arg_has_ext = (arg_slot.taint & ALL_SOURCE_BITS) != 0;
                let arg_has_param = (arg_slot.taint & PARAM_TAG_MASK) != 0;
                let arg_from_tainted_recv = tainted_receivers.contains(&arg_var);
                if !arg_has_ext && !arg_from_tainted_recv && !(allow_param_shape && arg_has_param) {
                    continue;
                }
                let Some(sym) =
                    eval_symbolic_string(ctx.ws_funcs, gid as u32, arg_var, cs.inst_idx)
                else {
                    continue;
                };
                let (holes, has_ext, has_param) = build_hole_constraints(&sym, scratch, None, None);
                if !has_ext && !(allow_param_shape && has_param) {
                    continue;
                }
                if let Some(DifferentialVerdict::AstMutated {
                    var_id,
                    rule_id,
                    lang,
                    slot_description,
                    witness_probe,
                    witness_chars,
                    ..
                }) = detect_and_prove_embedded_shape(&sym.template, &sym.const_skeleton, &holes)
                {
                    if !emitted_spans.insert((rule_id, cs.start_byte)) {
                        continue;
                    }
                    emit_differential_shape_finding(
                        func,
                        path,
                        lang_name,
                        src,
                        line_offsets,
                        scratch,
                        cs.inst_idx,
                        (cs.start_byte, cs.end_byte),
                        &cs.callee_raw,
                        var_id,
                        blk,
                        rule_id,
                        lang,
                        &slot_description,
                        &witness_probe,
                        witness_chars,
                        None,
                        ctx,
                        out_findings,
                        sec_verified,
                    );
                    hit_inst_indices.insert(cs.inst_idx);
                    break;
                }
            }
            continue;
        }

        // Resolved internal call: O(1) gate on tainted args or tainted OOP receiver.
        let has_tainted_input = cs.arg_vars.iter().any(|&av| {
            scratch.block_out_slot(blk, av).is_some_and(|s| {
                (s.taint & ALL_SOURCE_BITS) != 0
                    || (allow_param_shape && (s.taint & PARAM_TAG_MASK) != 0)
            })
        }) || cs.receiver_var.is_some_and(|rv| {
            tainted_receivers.contains(&rv)
                || scratch.block_out_slot(blk, rv).is_some_and(|s| {
                    (s.taint & ALL_SOURCE_BITS) != 0
                        || (allow_param_shape && (s.taint & PARAM_TAG_MASK) != 0)
                })
        });
        if !has_tainted_input {
            continue;
        }

        for boundary in eval_call_boundary_sinks(ctx.ws_funcs, gid as u32, cs) {
            let boundary_leaf = boundary
                .boundary_callee
                .rsplit(['.', ':', '>'])
                .next()
                .unwrap_or(&boundary.boundary_callee);
            if boundary.known_rule_id.is_none()
                && (is_non_execution_log_or_format_call(boundary_leaf)
                    || is_non_execution_builtin_or_predicate(boundary_leaf))
            {
                continue;
            }
            let verdict = if let Some(known_rid) = boundary.known_rule_id {
                let Some(el) = embedded_lang_for_rule(known_rid, lang_name) else {
                    continue;
                };
                let (holes, has_ext, has_param) = build_hole_constraints(
                    &boundary.template,
                    scratch,
                    None,
                    Some(el.hazard_bit()),
                );
                if !has_ext && !(allow_param_shape && has_param) {
                    continue;
                }
                match prove_differential_ast(el, &boundary.template.template, &holes) {
                    v @ DifferentialVerdict::AstMutated { .. } => Some(v),
                    _ => None,
                }
            } else {
                let (holes, has_ext, has_param) =
                    build_hole_constraints(&boundary.template, scratch, None, None);
                if !has_ext && !(allow_param_shape && has_param) {
                    continue;
                }
                detect_and_prove_embedded_shape(
                    &boundary.template.template,
                    &boundary.template.const_skeleton,
                    &holes,
                )
            };

            if let Some(DifferentialVerdict::AstMutated {
                var_id,
                rule_id,
                lang,
                slot_description,
                witness_probe,
                witness_chars,
                ..
            }) = verdict
            {
                if !emitted_spans.insert((rule_id, cs.start_byte)) {
                    continue;
                }
                emit_differential_shape_finding(
                    func,
                    path,
                    lang_name,
                    src,
                    line_offsets,
                    scratch,
                    cs.inst_idx,
                    (cs.start_byte, cs.end_byte),
                    &boundary.boundary_callee,
                    var_id,
                    blk,
                    rule_id,
                    lang,
                    &slot_description,
                    &witness_probe,
                    witness_chars,
                    Some(boundary.callee_gid as usize),
                    ctx,
                    out_findings,
                    sec_verified,
                );
                hit_inst_indices.insert(cs.inst_idx);
                break;
            }
        }
    }

    // Primitive #1: Demand-driven HTML differential AST proof on HTTP entrypoint returns
    // (zero shadow trackers in lower.rs/linker.rs — Ironoak HTML+JS parsers prove XSS directly).
    if func.is_entrypoint {
        for (blk_idx, blk) in func.blocks.iter().enumerate() {
            if scratch.block_reach().get(blk_idx).copied().unwrap_or(0) == 0 {
                continue;
            }
            let start = blk.inst_start as usize;
            let end = start
                .saturating_add(blk.inst_len as usize)
                .min(func_insts.len());
            for (local_i, inst) in func_insts[start..end].iter().enumerate() {
                if inst.op != OP_RETURN {
                    continue;
                }
                let inst_idx = (start + local_i) as u32;
                if hit_inst_indices.contains(&inst_idx) {
                    continue;
                }
                let ret_var = inst.src1;
                let Some(ret_slot) = scratch.block_out_slot(blk_idx, ret_var) else {
                    continue;
                };
                if (ret_slot.taint & ALL_SOURCE_BITS) == 0 {
                    continue;
                }
                let Some(sym) = eval_symbolic_string(ctx.ws_funcs, gid as u32, ret_var, inst_idx)
                else {
                    continue;
                };
                let (holes, has_ext, _) =
                    build_hole_constraints(&sym, scratch, None, Some(HAZ_XSS));
                if !has_ext {
                    continue;
                }
                if let DifferentialVerdict::AstMutated {
                    var_id,
                    rule_id,
                    lang,
                    slot_description,
                    witness_probe,
                    witness_chars,
                    ..
                } = prove_differential_ast(EmbeddedLang::Html, &sym.template, &holes)
                {
                    let span = func
                        .inst_spans
                        .get(inst_idx as usize)
                        .copied()
                        .unwrap_or((func.start_byte, func.end_byte));
                    if !emitted_spans.insert((rule_id, span.0)) {
                        continue;
                    }
                    emit_differential_shape_finding(
                        func,
                        path,
                        lang_name,
                        src,
                        line_offsets,
                        scratch,
                        inst_idx,
                        span,
                        "HTTP response return",
                        var_id,
                        blk_idx,
                        rule_id,
                        lang,
                        &slot_description,
                        &witness_probe,
                        witness_chars,
                        None,
                        ctx,
                        out_findings,
                        sec_verified,
                    );
                    hit_inst_indices.insert(inst_idx);
                }
            }
        }
    }
}

fn embedded_lang_for_rule(rule_id: u32, host_lang: &str) -> Option<EmbeddedLang> {
    match rule_id {
        1 => Some(EmbeddedLang::Sql),
        2 => Some(EmbeddedLang::Bash),
        3 => Some(EmbeddedLang::Html),
        10 => match host_lang {
            "python" => Some(EmbeddedLang::Python),
            "javascript" | "typescript" => Some(EmbeddedLang::JavaScript),
            "php" | "php_only" => Some(EmbeddedLang::Php),
            "ruby" => Some(EmbeddedLang::Ruby),
            _ => None,
        },
        _ => None,
    }
}

fn is_param_only_pass_through_wrapper(
    ctx: &Pass3Context<'_>,
    gid: usize,
    func: &LoweredFunction,
    hit: &maple_abi::MapleHit,
    src: &str,
) -> bool {
    let is_call_hit = func
        .insts
        .get(hit.inst_idx as usize)
        .is_some_and(|i| i.op == OP_CALL_SUMMARY);

    // 1. Grammar-mixing & output-formatting sinks (`SQLi`, `XSS`, `HeaderI`, `LogI`):
    //    An uncalled library function with no explicit attacker source that forwards a bare
    //    parameter with zero code/data erasure shape (`Const + Hole`) is a driver/renderer/logger
    //    primitive wrapper rather than a vulnerability.
    if matches!(hit.rule_id, 1 | 3 | 12 | 14) {
        let constructs_shape = if is_call_hit {
            matches!(hit.rule_id, 1 | 3)
                && func
                    .call_sites
                    .iter()
                    .find(|c| c.inst_idx == hit.inst_idx)
                    .is_some_and(|cs| {
                        !cs.resolved_targets.is_empty()
                            && !eval_call_boundary_sinks(ctx.ws_funcs, gid as u32, cs).is_empty()
                    })
        } else {
            eval_symbolic_string(ctx.ws_funcs, gid as u32, hit.var_id as u16, hit.inst_idx)
                .is_some()
        };
        return !constructs_shape;
    }

    // 2. Whole-payload sinks (`Path`, `SSRF`, `XXE`, `Deser`, `CodeI`, `SSTI`, `CmdI`):
    //    Whole-payload attacks do not require string concatenation; suppress only direct
    //    structural self-delegates (`!is_call_hit`) whose own identifier tokens overlap the
    //    direct primitive sink's callee tokens (e.g. `fetchInternal` <-> `fetch`,
    //    `unserialize` <-> `unserialize`) with no erasure shape.
    if is_call_hit
        || eval_symbolic_string(ctx.ws_funcs, gid as u32, hit.var_id as u16, hit.inst_idx).is_some()
    {
        return false;
    }
    let fn_tokens = split_ident(&func.name);
    if fn_tokens.is_empty() {
        return false;
    }
    let sink_text = func
        .inst_spans
        .get(hit.inst_idx as usize)
        .and_then(|&(s, e)| src.get(s as usize..e as usize))
        .unwrap_or("");
    let sink_trimmed = sink_text.trim_start();
    let sink_after_ret = sink_trimmed
        .strip_prefix("return")
        .filter(|rest| rest.starts_with(|c: char| c.is_ascii_whitespace() || c == '('))
        .map_or(sink_trimmed, str::trim_start);
    let leading_kw = sink_after_ret
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .next()
        .unwrap_or("");
    let sink_callee = if matches!(
        leading_kw.to_ascii_lowercase().as_str(),
        "require" | "require_once" | "include" | "include_once" | "eval" | "exec"
    ) {
        leading_kw
    } else {
        sink_text
            .split('(')
            .next()
            .unwrap_or("")
            .rsplit(['.', ':', '>', ' '])
            .next()
            .unwrap_or("")
    };
    let sink_tokens = split_ident(sink_callee);
    fn_tokens
        .iter()
        .any(|t| t.len() >= 3 && sink_tokens.iter().any(|st| st == t))
}

fn is_non_execution_log_or_format_call(method_name: &str) -> bool {
    let lower = method_name.trim_start_matches('\\').to_ascii_lowercase();
    matches!(
        lower.as_str(),
        "log"
            | "debug"
            | "info"
            | "warn"
            | "warning"
            | "error"
            | "fatal"
            | "trace"
            | "critical"
            | "print"
            | "println"
            | "printf"
            | "eprint"
            | "eprintln"
            | "fprintf"
            | "sprintf"
            | "snprintf"
            | "format"
            | "assert"
            | "panic"
            | "raise"
            | "throw"
            | "str"
            | "repr"
            | "to_string"
            | "tostring"
    )
}

/// Pure language type/null/emptiness predicates and length/string/regex/encoding inspection
/// builtins that never execute SQL, Bash, HTML, or Code. Used only to suppress speculative
/// unresolved call-boundary shape warnings when `known_rule_id.is_none()`.
fn is_non_execution_builtin_or_predicate(method_name: &str) -> bool {
    let lower = method_name.trim_start_matches('\\').to_ascii_lowercase();
    matches!(
        lower.as_str(),
        // Null / type / emptiness / existence / membership predicates
        "is_null"
            | "isset"
            | "empty"
            | "unset"
            | "is_string"
            | "is_array"
            | "is_int"
            | "is_integer"
            | "is_float"
            | "is_bool"
            | "is_numeric"
            | "is_object"
            | "is_scalar"
            | "is_callable"
            | "is_iterable"
            | "isinstance"
            | "issubclass"
            | "hasattr"
            | "getattr"
            | "callable"
            | "typeof"
            | "isarray"
            | "isnan"
            | "isfinite"
            | "is_a"
            | "gettype"
            | "get_class"
            | "class_exists"
            | "method_exists"
            | "function_exists"
            | "property_exists"
            | "defined"
            | "in_array"
            | "array_key_exists"
            | "key_exists"
            // Pure length / string / regex / encoding / formatting inspection builtins
            | "len"
            | "strlen"
            | "mb_strlen"
            | "count"
            | "sizeof"
            | "trim"
            | "ltrim"
            | "rtrim"
            | "strpos"
            | "stripos"
            | "strrpos"
            | "substr"
            | "mb_substr"
            | "str_contains"
            | "str_starts_with"
            | "str_ends_with"
            | "strtolower"
            | "strtoupper"
            | "str_replace"
            | "str_ireplace"
            | "preg_match"
            | "preg_match_all"
            | "preg_replace"
            | "explode"
            | "implode"
            | "join"
            | "split"
            | "startswith"
            | "endswith"
            | "strip"
            | "lstrip"
            | "rstrip"
            | "lower"
            | "upper"
            | "replace"
            | "match"
            | "search"
            | "indexof"
            | "includes"
            | "slice"
            | "substring"
            | "charat"
            | "charcodeat"
            | "encode"
            | "decode"
            | "json_encode"
            | "json_decode"
            | "base64_encode"
            | "base64_decode"
            | "urlencode"
            | "rawurlencode"
            | "md5"
            | "sha1"
            | "hash"
            | "bin2hex"
            | "hex2bin"
            | "sprintf"
            | "vsprintf"
            | "printf"
            | "snprintf"
            | "format"
    )
}

fn build_hole_constraints(
    sym: &maple_lower::SymbolicTemplate,
    scratch: &SolverScratch,
    fallback_charset: Option<MapleCharSet128>,
    restore_narrowed_hazard: Option<u64>,
) -> (Vec<HoleConstraint>, bool, bool) {
    let mut has_ext = false;
    let mut has_param = false;
    let holes = sym
        .holes
        .iter()
        .map(|h| {
            let mut slot = scratch
                .block_out_slot(h.block_idx as usize, h.var_id)
                .unwrap_or_default();
            if (slot.taint & ALL_SOURCE_BITS) != 0 {
                has_ext = true;
            }
            if (slot.taint & PARAM_TAG_MASK) != 0 {
                has_param = true;
            }
            if slot.charset.is_empty()
                && (slot.taint & (ALL_SOURCE_BITS | PARAM_TAG_MASK)) != 0
                && (slot.taint & maple_abi::ALL_INJECTION_HAZ) != 0
                && let Some(fb) = fallback_charset
            {
                slot.charset = fb;
            }
            if let Some(haz) = restore_narrowed_hazard
                && (slot.taint & (ALL_SOURCE_BITS | PARAM_TAG_MASK)) != 0
                && !slot.charset.is_empty()
                && slot.charset != MapleCharSet128::ALL
            {
                slot.taint |= haz;
            }
            HoleConstraint {
                hole_id: h.hole_id,
                var_id: h.var_id,
                taint_mask: slot.taint,
                charset: slot.charset,
            }
        })
        .collect();
    (holes, has_ext, has_param)
}

#[allow(clippy::too_many_arguments)]
fn emit_differential_shape_finding(
    func: &LoweredFunction,
    path: &str,
    lang_name: &'static str,
    src: &str,
    line_offsets: &[u32],
    scratch: &SolverScratch,
    sink_inst_idx: u32,
    sink_span: (u32, u32),
    boundary_label: &str,
    viol_var: u16,
    blk_idx: usize,
    rule_id: u32,
    embedded_lang: EmbeddedLang,
    slot_description: &str,
    witness_probe: &str,
    witness_chars: MapleCharSet128,
    callee_gid_opt: Option<usize>,
    ctx: &Pass3Context<'_>,
    out_findings: &mut Vec<Finding>,
    sec_verified: &mut usize,
) {
    let Some(rule) = rule_by_id(rule_id) else {
        return;
    };
    *sec_verified += 1;

    let sink_loc = resolve_span(path, line_offsets, sink_span.0, sink_span.1);
    let snippet = extract_snippet(src, line_offsets, sink_loc.start_line);
    let mut trace = Vec::new();
    let orig = scratch
        .origins()
        .get(viol_var as usize)
        .copied()
        .unwrap_or(MAPLE_NO_ORIGIN);
    if orig != MAPLE_NO_ORIGIN
        && orig != sink_inst_idx
        && let Some(&(orig_s, orig_e)) = func.inst_spans.get(orig as usize)
    {
        let orig_loc = resolve_span(path, line_offsets, orig_s, orig_e);
        let orig_snip = extract_snippet(src, line_offsets, orig_loc.start_line);
        let orig_slot = scratch
            .block_out_slot(blk_idx, viol_var)
            .unwrap_or_default();
        trace.push(TaintStepRecord {
            location: orig_loc,
            message: format!(
                "Untrusted input enters `{}` ({})",
                func.name,
                describe_source_bits(orig_slot.taint)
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
            "Code/data erasure shape reaches `{boundary_label}` ({slot_description}; witness probe `{witness_probe}`)"
        ),
        snippet: if snippet.is_empty() {
            None
        } else {
            Some(snippet.clone())
        },
    });
    if let Some(cgid) = callee_gid_opt
        && let Some(&(callee_lf_idx, callee_fn_idx)) = ctx.linked.func_locations.get(cgid)
    {
        let callee_lf = &ctx.lowered_files[callee_lf_idx];
        let callee_fn = &callee_lf.functions[callee_fn_idx];
        append_callee_trace_step(
            &mut trace,
            callee_lf,
            callee_fn,
            rule_id,
            ctx.all_inputs,
            ctx.expanded_sources,
            ctx.line_tables,
        );
    }

    let witness_str = if !witness_chars.is_empty() {
        format!("; witness chars {}", format_witness_chars(witness_chars))
    } else {
        String::new()
    };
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
            "{}: untrusted input in `{}` reaches `{boundary_label}` [differential Ironoak {} AST proof: {slot_description}{witness_str}]",
            rule.name,
            func.name,
            embedded_lang.lang_name().to_ascii_uppercase(),
        ),
        remediation: sast_remediation(rule.rule_id).to_string(),
        snippet,
        trace,
    });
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

/// Returns the required breakout quote character set when every `__MAPLE_H{d}__` hole in an
/// XPath template sits strictly inside single (`'...'`) or double (`"..."`) quotes.
/// Returns `None` if any hole is unquoted or no hole is present.
fn xpath_quoted_slot_breakout_charset(template: &str) -> Option<MapleCharSet128> {
    let bytes = template.as_bytes();
    let prefix = b"__MAPLE_H";
    let mut i = 0usize;
    let mut in_quote: Option<u8> = None;
    let mut found_any = false;
    let mut required = MapleCharSet128::EMPTY;

    while i < bytes.len() {
        if i + prefix.len() + 3 <= bytes.len()
            && &bytes[i..i + prefix.len()] == prefix
            && bytes[i + prefix.len()].is_ascii_digit()
            && bytes[i + prefix.len() + 1] == b'_'
            && bytes[i + prefix.len() + 2] == b'_'
        {
            found_any = true;
            match in_quote {
                Some(b'\'') => required = required.with_byte(b'\''),
                Some(b'"') => required = required.with_byte(b'"'),
                _ => return None,
            }
            i += prefix.len() + 3;
            continue;
        }
        let b = bytes[i];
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

/// Proves RFC 3986 URL authority/origin invariance for an SSRF (`rule_id == 5`) sink template.
///
/// Returns `true` (safe to suppress SSRF) when:
/// - **Case A (Static Authority):** the URL starts with an explicit HTTP(S)/WS(S) scheme and
///   its non-empty authority section (everything up to the first `/`, `?`, or `#`) contains no
///   dynamic `__MAPLE_H` hole, so attacker input only influences the path/query/fragment.
/// - **Case B (Static Loopback Host + Non-Authority-Breaking Port):** the authority has a
///   compile-time static loopback host (`127.0.0.1`, `localhost`, or `[::1]`) and every
///   dynamic hole inside the port section excludes RFC 3986 authority-breaking characters
///   (`@`, `/`, `\`, `?`, `#`), preventing `@evil.com` userinfo host override.
fn is_ssrf_authority_invariant(
    sym: &maple_lower::SymbolicTemplate,
    scratch: &SolverScratch,
    hit_charset: MapleCharSet128,
) -> bool {
    let trimmed = sym.template.trim_start();
    let lower_prefix: String = trimmed
        .chars()
        .take(8)
        .collect::<String>()
        .to_ascii_lowercase();
    let scheme_len = if lower_prefix.starts_with("https://") {
        8
    } else if lower_prefix.starts_with("http://") {
        7
    } else if lower_prefix.starts_with("wss://") {
        6
    } else if lower_prefix.starts_with("ws://") {
        5
    } else {
        return false;
    };

    let after_scheme = &trimmed[scheme_len..];
    let auth_end = after_scheme
        .find(['/', '?', '#'])
        .unwrap_or(after_scheme.len());
    let authority = &after_scheme[..auth_end];
    if authority.is_empty() {
        return false;
    }

    // Case A: 100% static authority — all holes sit strictly after `/`, `?`, or `#`.
    if !authority.contains("__MAPLE_H") {
        return true;
    }

    // Case B: static loopback host (`127.0.0.1`, `localhost`, `[::1]`) with a port hole
    // whose charset strictly excludes `@`, `/`, `\`, `?`, `#`.
    let host_port = if let Some(rest) = authority.strip_prefix("[::1]:") {
        Some(("[::1]", rest))
    } else {
        authority.split_once(':')
    };
    if let Some((host_part, port_part)) = host_port
        && matches!(
            host_part.to_ascii_lowercase().as_str(),
            "127.0.0.1" | "localhost" | "[::1]"
        )
        && !port_part.is_empty()
        && !port_part.contains(['@', '\\'])
    {
        let authority_breakers = MapleCharSet128::from_bytes(b"@/\\?#");
        let mut matched_any_hole = false;
        for h in &sym.holes {
            let sentinel = format!("__MAPLE_H{}__", h.hole_id);
            if !port_part.contains(&sentinel) {
                continue;
            }
            matched_any_hole = true;
            let slot = scratch
                .block_out_slot(h.block_idx as usize, h.var_id)
                .unwrap_or_default();
            let cs = if !slot.charset.is_empty() {
                slot.charset
            } else if (slot.taint & (ALL_SOURCE_BITS | PARAM_TAG_MASK)) == 0 {
                // Hole is untainted (e.g. already sanitized via `int(port)`): safe.
                continue;
            } else {
                hit_charset
            };
            if cs.is_empty() || !cs.intersect(authority_breakers).is_empty() {
                return false;
            }
        }
        if matched_any_hole {
            return true;
        }
    }

    false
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

/// Returns `true` when a function is clearly a unit test harness method (`test_*`, `testFoo` in a
/// `*Test` class, or inside a `/Tests/` / `/__tests__/` unit-test directory) so uncalled test
/// methods are never promoted as speculative public library roots (`allow_library_root_param_hits`).
/// Functions with explicit attacker sources (`has_explicit_source`) are unaffected.
fn is_unit_test_function(path: &str, name: &str, class_name: Option<&str>) -> bool {
    let in_tests_dir = path.split(['/', '\\']).any(|seg| {
        let sl = seg.to_ascii_lowercase();
        matches!(sl.as_str(), "tests" | "__tests__" | "spec" | "specs")
    });
    if in_tests_dir {
        return true;
    }
    let is_test_method_name = name.starts_with("test_")
        || (name.starts_with("test") && name.as_bytes().get(4).is_some_and(u8::is_ascii_uppercase));
    let is_test_class = class_name.is_some_and(|c| c.ends_with("Test") || c.ends_with("Tests"));
    is_test_method_name && is_test_class
}

fn limits_for_source(len: usize) -> Limits {
    Limits::for_source_len(len)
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

// -----------------------------------------------------------------------------
// MNET0003 Distributional Config/Secret Anomaly Helpers (`config_secret_v3.mnet`)
// -----------------------------------------------------------------------------

fn collect_config_kv_observations(lang_name: &str, src: &str, dist: &mut RepoConfigDistribution) {
    match lang_name {
        "json" => scan_json_kv_pairs(src, dist),
        "toml" => {
            for raw_line in src.lines() {
                let line = raw_line.trim();
                if line.is_empty() || line.starts_with('#') || line.starts_with('[') {
                    continue;
                }
                if let Some((key, val)) = extract_toml_kv(line) {
                    dist.add_observation(&key, &val);
                }
            }
        }
        "yaml" => {
            for raw_line in src.lines() {
                let line = raw_line.trim();
                if line.is_empty() || line.starts_with('#') || line == "---" || line == "..." {
                    continue;
                }
                if line.contains('{') {
                    scan_json_kv_pairs(line, dist);
                }
                if let Some((key, val)) = extract_yaml_kv(line) {
                    dist.add_observation(&key, &val);
                }
            }
        }
        _ => {}
    }
}

fn scan_json_kv_pairs(src: &str, dist: &mut RepoConfigDistribution) {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;

    while i < len {
        if bytes[i] != b'"' {
            i += 1;
            continue;
        }
        let Some((key, after_key)) = parse_quoted_string(src, i, b'"') else {
            break;
        };
        let mut j = after_key;
        while j < len && bytes[j].is_ascii_whitespace() {
            j += 1;
        }
        if j < len && bytes[j] == b':' {
            j += 1;
            while j < len && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < len
                && bytes[j] == b'"'
                && let Some((val, after_val)) = parse_quoted_string(src, j, b'"')
            {
                if !key.is_empty() {
                    dist.add_observation(&key, &val);
                }
                i = after_val;
                continue;
            }
        }
        i = after_key;
    }
}

fn parse_quoted_string(src: &str, quote_start: usize, quote: u8) -> Option<(String, usize)> {
    let bytes = src.as_bytes();
    if quote_start >= bytes.len() || bytes[quote_start] != quote {
        return None;
    }
    let mut i = quote_start + 1;
    let mut has_escape = false;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'\\' && quote == b'"' {
            has_escape = true;
            i = (i + 2).min(bytes.len());
            continue;
        }
        if b == quote {
            let raw = &src[quote_start + 1..i];
            let s = if has_escape {
                unescape_simple_string(raw)
            } else {
                raw.to_string()
            };
            return Some((s, i + 1));
        }
        i += 1;
    }
    None
}

fn unescape_simple_string(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut chars = raw.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('/') => out.push('/'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
                None => break,
            }
        } else {
            out.push(ch);
        }
    }
    out
}

fn extract_toml_kv(line: &str) -> Option<(String, String)> {
    let eq_idx = find_unquoted_byte(line, b'=')?;
    let lhs = line[..eq_idx].trim();
    let rhs = line[eq_idx + 1..].trim();
    if lhs.is_empty() || rhs.is_empty() {
        return None;
    }
    let leaf_key = lhs
        .rsplit('.')
        .next()
        .unwrap_or(lhs)
        .trim()
        .trim_matches(|c| matches!(c, '"' | '\''));
    if leaf_key.is_empty() {
        return None;
    }
    let val = if rhs.starts_with('"') {
        parse_quoted_string(rhs, 0, b'"')?.0
    } else if rhs.starts_with('\'') {
        parse_quoted_string(rhs, 0, b'\'')?.0
    } else {
        return None;
    };
    Some((leaf_key.to_string(), val))
}

fn extract_yaml_kv(line: &str) -> Option<(String, String)> {
    let trimmed = line.trim_start().strip_prefix("- ").unwrap_or(line).trim();
    let colon_idx = find_yaml_colon(trimmed)?;
    let raw_key = trimmed[..colon_idx]
        .trim()
        .trim_matches(|c| matches!(c, '"' | '\''));
    if raw_key.is_empty() || raw_key.contains(' ') {
        return None;
    }
    let rhs = trimmed[colon_idx + 1..].trim();
    if rhs.is_empty() || matches!(rhs, "|" | ">" | "|-" | ">-" | "{}" | "[]") {
        return None;
    }
    let val = if rhs.starts_with('"') {
        parse_quoted_string(rhs, 0, b'"')?.0
    } else if rhs.starts_with('\'') {
        parse_quoted_string(rhs, 0, b'\'')?.0
    } else {
        let no_comment = rhs.split(" #").next().unwrap_or(rhs).trim();
        if no_comment.is_empty()
            || matches!(
                no_comment.to_ascii_lowercase().as_str(),
                "true" | "false" | "null" | "~"
            )
            || no_comment
                .bytes()
                .all(|b| b.is_ascii_digit() || matches!(b, b'-' | b'+' | b'.'))
        {
            return None;
        }
        no_comment.to_string()
    };
    Some((raw_key.to_string(), val))
}

fn find_unquoted_byte(s: &str, target: u8) -> Option<usize> {
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    for (i, &b) in s.as_bytes().iter().enumerate() {
        if let Some(q) = in_str {
            if esc {
                esc = false;
            } else if b == b'\\' && q == b'"' {
                esc = true;
            } else if b == q {
                in_str = None;
            }
            continue;
        }
        if b == b'"' || b == b'\'' {
            in_str = Some(b);
            continue;
        }
        if b == target {
            return Some(i);
        }
    }
    None
}

fn find_yaml_colon(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    for (i, &b) in bytes.iter().enumerate() {
        if let Some(q) = in_str {
            if esc {
                esc = false;
            } else if b == b'\\' && q == b'"' {
                esc = true;
            } else if b == q {
                in_str = None;
            }
            continue;
        }
        if b == b'"' || b == b'\'' {
            in_str = Some(b);
            continue;
        }
        if b == b':' && (i + 1 == bytes.len() || bytes[i + 1].is_ascii_whitespace()) {
            return Some(i);
        }
    }
    None
}

fn extract_kv_from_snippet(lang_name: &str, text: &str) -> Option<(String, String)> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return None;
    }
    match lang_name {
        "toml" => extract_toml_kv(trimmed),
        "yaml" => extract_yaml_kv(trimmed).or_else(|| extract_json_kv_single(trimmed)),
        _ => extract_json_kv_single(trimmed).or_else(|| extract_yaml_kv(trimmed)),
    }
}

fn extract_json_kv_single(text: &str) -> Option<(String, String)> {
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] != b'"' {
            i += 1;
            continue;
        }
        let (key, after_key) = parse_quoted_string(text, i, b'"')?;
        let mut j = after_key;
        while j < bytes.len() && bytes[j].is_ascii_whitespace() {
            j += 1;
        }
        if j < bytes.len() && bytes[j] == b':' {
            j += 1;
            while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                j += 1;
            }
            if j < bytes.len()
                && bytes[j] == b'"'
                && let Some((val, _)) = parse_quoted_string(text, j, b'"')
            {
                return Some((key, val));
            }
        }
        i = after_key;
    }
    None
}

fn should_suppress_cfg_secret_mnet(
    iac_f: &IacFinding,
    lang_name: &str,
    src: &str,
    line_offsets: &[u32],
    dist: &RepoConfigDistribution,
    cfg_model: &maple_lower::LoadedMnet,
) -> bool {
    let span_txt = slice_span_usize(src, iac_f.byte_span.0, iac_f.byte_span.1);
    let kv = extract_kv_from_snippet(lang_name, span_txt).or_else(|| {
        let start_b = iac_f.byte_span.0.min(src.len()) as u32;
        let (line_1based, _) = resolve_byte_offset(line_offsets, start_b);
        let line_txt = extract_snippet(src, line_offsets, line_1based);
        extract_kv_from_snippet(lang_name, &line_txt)
    });
    let Some((parsed_key, value_str)) = kv else {
        return false;
    };

    let path_parts: Vec<&str> = iac_f
        .resource_name
        .split('.')
        .map(str::trim)
        .filter(|seg| {
            !seg.is_empty()
                && !seg.bytes().all(|b| b.is_ascii_digit())
                && !(seg.starts_with('[') && seg.ends_with(']'))
        })
        .collect();

    let (key_str, section_parts): (&str, &[&str]) =
        if let Some((&last, rest)) = path_parts.split_last() {
            (last, rest)
        } else {
            (parsed_key.as_str(), &[])
        };
    if key_str.is_empty() {
        return false;
    }

    let mut key_tokens = split_ident(key_str);
    if key_tokens.is_empty() {
        key_tokens.push(key_str.to_ascii_lowercase());
    }
    let mut section_tokens: Vec<String> = Vec::new();
    for &seg in section_parts {
        section_tokens.extend(split_ident(seg));
    }

    let key_tok_refs: Vec<&str> = key_tokens.iter().map(String::as_str).collect();
    let sec_tok_refs: Vec<&str> = section_tokens.iter().map(String::as_str).collect();
    let stats = dist.stats_for(key_str, &value_str);
    let feats = extract_config_secret_features(&key_tok_refs, &sec_tok_refs, &value_str, &stats);

    matches!(
        infer_config_secret_with_model(cfg_model, &feats),
        Some(InferredConfigRole::BenignSchema | InferredConfigRole::PlaceholderRef)
    )
}

// -----------------------------------------------------------------------------
// Pass 1.5 MNET0003 Assertion Guard & Nonnull Contract Helpers
// -----------------------------------------------------------------------------

fn is_explicit_nullable_stdlib(name: &str) -> bool {
    matches!(
        name,
        "malloc"
            | "calloc"
            | "realloc"
            | "fopen"
            | "fdopen"
            | "freopen"
            | "strchr"
            | "strrchr"
            | "strstr"
            | "getenv"
            | "strdup"
            | "strndup"
            | "aligned_alloc"
            | "match"
            | "exec"
            | "search"
            | "querySelector"
            | "getElementById"
    )
}

fn slice_span_usize(src: &str, start: usize, end: usize) -> &str {
    let s = start.min(src.len());
    let e = end.min(src.len());
    if s <= e && src.is_char_boundary(s) && src.is_char_boundary(e) {
        &src[s..e]
    } else {
        ""
    }
}

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn is_null_deref_guarded_by_discovered_assertion(
    func: &LoweredFunction,
    src: &str,
    hit_inst_idx: u32,
    var_id: u16,
    origin_inst: u32,
    sink_span: (u32, u32),
    guards: &HashSet<String>,
) -> bool {
    let (sink_start, sink_end) = sink_span;

    // 1. CFG-level callsite check: an earlier call to a discovered assertion guard on `var_id`
    //    without any intervening redefinition or nullability reset on `var_id`.
    for cs in &func.call_sites {
        if cs.start_byte >= sink_start || cs.inst_idx >= hit_inst_idx {
            continue;
        }
        if !guards.contains(&cs.method_name) && !guards.contains(&cs.callee_raw) {
            continue;
        }
        if cs.arg_vars.first() != Some(&var_id) {
            continue;
        }
        let redefined = func
            .insts
            .get((cs.inst_idx as usize + 1)..(hit_inst_idx as usize))
            .unwrap_or(&[])
            .iter()
            .any(|inst| {
                inst.dst == var_id
                    && (matches!(inst.op, OP_SOURCE | OP_KILL | OP_COPY | OP_CALL_SUMMARY)
                        || (inst.op == OP_TYPESTATE
                            && inst.aux == TS_OP_SET
                            && (inst.imm & TS_MAYBE_NULL) != 0))
            });
        if !redefined {
            return true;
        }
    }

    // 2. Source-level check (essential for C/C++ `#define` assertion macros and condition
    //    arguments such as `guard(ptr != NULL)` before dereferencing `*ptr` / `ptr->f`).
    let mut candidates = extract_deref_candidate_vars(func, src, origin_inst, sink_start, sink_end);
    candidates.sort_unstable();
    candidates.dedup();
    if candidates.is_empty() {
        return false;
    }

    let mut search_start = (func.start_byte as usize).min(src.len());
    if origin_inst != MAPLE_NO_ORIGIN
        && let Some(&(_, orig_e)) = func.inst_spans.get(origin_inst as usize)
        && (orig_e as usize) <= (sink_start as usize)
        && (orig_e as usize) >= search_start
    {
        search_start = orig_e as usize;
    }
    let prefix = slice_span_usize(src, search_start, sink_start as usize);
    if prefix.is_empty() {
        return false;
    }

    let bytes = prefix.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    let mut in_line_comment = false;
    let mut in_block_comment = false;

    while i < len {
        let b = bytes[i];
        if in_line_comment {
            if b == b'\n' {
                in_line_comment = false;
            }
            i += 1;
            continue;
        }
        if in_block_comment {
            if b == b'*' && i + 1 < len && bytes[i + 1] == b'/' {
                in_block_comment = false;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if let Some(q) = in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == q {
                in_str = None;
            }
            i += 1;
            continue;
        }
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'/' {
            in_line_comment = true;
            i += 2;
            continue;
        }
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            in_block_comment = true;
            i += 2;
            continue;
        }
        if b == b'"' || b == b'\'' {
            in_str = Some(b);
            i += 1;
            continue;
        }

        if b.is_ascii_alphabetic() || b == b'_' {
            let ident_start = i;
            while i < len && is_ident_byte(bytes[i]) {
                i += 1;
            }
            let ident = &prefix[ident_start..i];
            if guards.contains(ident) {
                let mut k = i;
                while k < len && bytes[k].is_ascii_whitespace() {
                    k += 1;
                }
                if k < len
                    && bytes[k] == b'('
                    && let Some(close_idx) = find_matching_paren_in_src(prefix, k)
                {
                    let args_inner = &prefix[k + 1..close_idx];
                    let after_call = &prefix[close_idx + 1..];
                    for &var in &candidates {
                        if arg_asserts_nonnull(args_inner, var)
                            && !has_var_reassignment(after_call, var)
                        {
                            return true;
                        }
                    }
                    i = close_idx + 1;
                    continue;
                }
            }
            continue;
        }
        i += 1;
    }

    false
}

fn extract_deref_candidate_vars<'a>(
    func: &LoweredFunction,
    src: &'a str,
    origin_inst: u32,
    sink_start: u32,
    sink_end: u32,
) -> Vec<&'a str> {
    let mut out = Vec::new();
    let sink_txt = slice_span_usize(src, sink_start as usize, sink_end as usize).trim();
    if let Some(id) = extract_deref_ident_from_expr(sink_txt) {
        out.push(id);
    }

    if origin_inst != MAPLE_NO_ORIGIN
        && let Some(&(orig_s, orig_e)) = func.inst_spans.get(origin_inst as usize)
    {
        let orig_txt = slice_span_usize(src, orig_s as usize, orig_e as usize).trim();
        if let Some(id) = extract_lhs_ident_from_assign(orig_txt) {
            out.push(id);
        }
        // If `orig_span` covers only the RHS call (e.g. `malloc(...)`), scan backwards to the `=`.
        let fn_start = (func.start_byte as usize).min(src.len());
        let os = (orig_s as usize).min(src.len());
        if os > fn_start && src.is_char_boundary(fn_start) && src.is_char_boundary(os) {
            let lb = os.saturating_sub(96).max(fn_start);
            let mut lb_aligned = lb;
            while lb_aligned < os && !src.is_char_boundary(lb_aligned) {
                lb_aligned += 1;
            }
            let before = src[lb_aligned..os]
                .rsplit([';', '{', '}'])
                .next()
                .unwrap_or("")
                .trim();
            if let Some(lhs) = strip_trailing_single_eq(before)
                .or_else(|| find_single_assign_eq(before).map(|eq| before[..eq].trim()))
                && let Some(id) = extract_trailing_ident_local(lhs)
            {
                out.push(id);
            }
        }
    }

    out
}

fn extract_deref_ident_from_expr(expr: &str) -> Option<&str> {
    let lhs_only = find_single_assign_eq(expr)
        .map(|eq| expr[..eq].trim())
        .unwrap_or_else(|| expr.trim());
    let s = strip_outer_parens_local(lhs_only);
    if s.is_empty() {
        return None;
    }
    let core = if let Some(rest) = s.strip_prefix('*') {
        strip_outer_parens_local(rest.trim())
    } else {
        s
    };
    let head = core
        .split("->")
        .next()
        .unwrap_or(core)
        .split('.')
        .next()
        .unwrap_or(core)
        .split('[')
        .next()
        .unwrap_or(core)
        .trim();
    let clean = strip_outer_parens_local(head)
        .trim_start_matches('*')
        .trim();
    let bytes = clean.as_bytes();
    if !bytes.is_empty()
        && (bytes[0].is_ascii_alphabetic() || bytes[0] == b'_')
        && bytes.iter().all(|&b| is_ident_byte(b))
    {
        Some(clean)
    } else {
        None
    }
}

fn extract_lhs_ident_from_assign(stmt: &str) -> Option<&str> {
    let eq_idx = find_single_assign_eq(stmt)?;
    let lhs = stmt[..eq_idx].trim();
    extract_trailing_ident_local(lhs)
}

fn find_single_assign_eq(s: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'=' {
            let prev = i.checked_sub(1).map(|p| bytes[p]);
            let next = bytes.get(i + 1).copied();
            if !matches!(prev, Some(b'=' | b'!' | b'<' | b'>')) && next != Some(b'=') {
                return Some(i);
            }
        }
    }
    None
}

fn strip_trailing_single_eq(s: &str) -> Option<&str> {
    if let Some(lhs) = s.strip_suffix(":=") {
        return Some(lhs.trim());
    }
    if s.ends_with('=')
        && !s.ends_with("==")
        && !s.ends_with("!=")
        && !s.ends_with("<=")
        && !s.ends_with(">=")
    {
        return s.strip_suffix('=').map(str::trim);
    }
    None
}

fn extract_trailing_ident_local(s: &str) -> Option<&str> {
    let trimmed = s.trim_end_matches(|c: char| c.is_ascii_whitespace() || c == ')');
    let bytes = trimmed.as_bytes();
    let mut end = bytes.len();
    while end > 0 && !is_ident_byte(bytes[end - 1]) {
        if matches!(bytes[end - 1], b'*' | b'&') {
            end -= 1;
        } else {
            return None;
        }
    }
    let mut start = end;
    while start > 0 && is_ident_byte(bytes[start - 1]) {
        start -= 1;
    }
    if start < end && !bytes[start].is_ascii_digit() {
        Some(&trimmed[start..end])
    } else {
        None
    }
}

fn strip_outer_parens_local(mut s: &str) -> &str {
    while s.starts_with('(') && s.ends_with(')') && s.len() >= 2 {
        let inner = &s[1..s.len() - 1];
        let mut depth = 0i32;
        let mut balanced = true;
        for b in inner.bytes() {
            if b == b'(' {
                depth += 1;
            } else if b == b')' {
                depth -= 1;
                if depth < 0 {
                    balanced = false;
                    break;
                }
            }
        }
        if balanced && depth == 0 {
            s = inner.trim();
        } else {
            break;
        }
    }
    s
}

fn find_matching_paren_in_src(src: &str, open_idx: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    let mut depth = 0i32;
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    for (idx, &b) in bytes.iter().enumerate().skip(open_idx) {
        if let Some(q) = in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == q {
                in_str = None;
            }
            continue;
        }
        match b {
            b'"' | b'\'' => in_str = Some(b),
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(idx);
                }
            }
            _ => {}
        }
    }
    None
}

fn arg_asserts_nonnull(args_inner: &str, var: &str) -> bool {
    // Only inspect the first argument before any top-level comma (assertion macros often take
    // `(cond, "message", ...)`).
    let first_arg = split_top_level_first_arg(args_inner);
    let cleaned = strip_outer_parens_local(first_arg.trim());
    if cleaned.is_empty() {
        return false;
    }

    // Split top-level `&&` conjuncts: if ANY conjunct proves `var` is non-null (and there is
    // no top-level `||`), then `var` is guaranteed non-null after the assertion succeeds.
    if has_top_level_or(cleaned) {
        return false;
    }

    for part in split_top_level_and(cleaned) {
        let conj = strip_outer_parens_local(part.trim());
        if conj == var {
            return true;
        }
        if let Some((lhs, rhs)) = conj.split_once("!=") {
            let l = strip_outer_parens_local(lhs.trim());
            let r = strip_outer_parens_local(rhs.trim());
            if (l == var && is_null_literal_token(r)) || (r == var && is_null_literal_token(l)) {
                return true;
            }
        }
        if let Some((lhs, rhs)) = conj.split_once(" is not ") {
            let l = strip_outer_parens_local(lhs.trim());
            let r = strip_outer_parens_local(rhs.trim());
            if l == var && is_null_literal_token(r) {
                return true;
            }
        }
    }
    false
}

fn is_null_literal_token(tok: &str) -> bool {
    let t = tok.trim();
    matches!(t, "NULL" | "0" | "nullptr" | "nil" | "null" | "None")
        || t == "(void *)0"
        || t == "(void*)0"
}

fn split_top_level_first_arg(s: &str) -> &str {
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    for (i, &b) in bytes.iter().enumerate() {
        if let Some(q) = in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == q {
                in_str = None;
            }
            continue;
        }
        match b {
            b'"' | b'\'' => in_str = Some(b),
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b',' if depth == 0 => return &s[..i],
            _ => {}
        }
    }
    s
}

fn has_top_level_or(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == q {
                in_str = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' | b'\'' => in_str = Some(b),
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b'|' if depth == 0 && i + 1 < bytes.len() && bytes[i + 1] == b'|' => return true,
            _ => {}
        }
        i += 1;
    }
    false
}

fn split_top_level_and(s: &str) -> Vec<&str> {
    let bytes = s.as_bytes();
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut depth = 0i32;
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == q {
                in_str = None;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' | b'\'' => in_str = Some(b),
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b'&' if depth == 0 && i + 1 < bytes.len() && bytes[i + 1] == b'&' => {
                parts.push(&s[start..i]);
                i += 2;
                start = i;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    parts.push(&s[start..]);
    parts
}

fn has_var_reassignment(after: &str, var: &str) -> bool {
    let ab = after.as_bytes();
    let mut pos = 0usize;
    while let Some(rel) = after[pos..].find(var) {
        let abs = pos + rel;
        let before_ok = abs == 0 || !is_ident_byte(ab[abs - 1]);
        let after_idx = abs + var.len();
        let after_ok = after_idx == ab.len() || !is_ident_byte(ab[after_idx]);
        if before_ok && after_ok {
            // Skip pointer dereference writes like `*ptr = 1;` (which write through `ptr`,
            // NOT reassigning `ptr` itself!).
            let prev_non_ws = after[..abs].trim_end().as_bytes().last().copied();
            if prev_non_ws != Some(b'*') && prev_non_ws != Some(b'.') && prev_non_ws != Some(b'>') {
                let tail = after[after_idx..].trim_start();
                if (tail.starts_with('=') && !tail.starts_with("==")) || tail.starts_with(":=") {
                    return true;
                }
            }
        }
        pos = after_idx;
    }
    false
}

fn is_null_deref_from_nonnull_contract(
    func: &LoweredFunction,
    src: &str,
    line_offsets: &[u32],
    var_id: u16,
    origin_inst: u32,
    contracts: &HashSet<String>,
) -> bool {
    if origin_inst == MAPLE_NO_ORIGIN {
        return false;
    }
    let orig_span = func.inst_spans.get(origin_inst as usize).copied();

    for cs in &func.call_sites {
        let matches_origin = cs.inst_idx == origin_inst
            || (cs.ret_var == var_id
                && orig_span.is_some_and(|(os, oe)| cs.start_byte <= oe && cs.end_byte >= os));
        if matches_origin
            && contracts.contains(&cs.method_name)
            && !is_explicit_nullable_stdlib(&cs.method_name)
        {
            return true;
        }
    }

    if let Some((orig_s, _)) = orig_span {
        let (orig_line, _) = resolve_byte_offset(line_offsets, orig_s);
        let line_txt = extract_snippet(src, line_offsets, orig_line);
        let rhs = find_single_assign_eq(&line_txt)
            .map(|eq| &line_txt[eq + 1..])
            .unwrap_or(&line_txt);
        let bytes = rhs.as_bytes();
        let mut i = 0usize;
        let mut matched_contract = false;
        while i < bytes.len() {
            if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' {
                let start = i;
                while i < bytes.len() && is_ident_byte(bytes[i]) {
                    i += 1;
                }
                let ident = &rhs[start..i];
                let mut k = i;
                while k < bytes.len() && bytes[k].is_ascii_whitespace() {
                    k += 1;
                }
                if k < bytes.len() && bytes[k] == b'(' {
                    // If ANY call on this RHS expression is an explicitly nullable stdlib
                    // producer (e.g. `String(data).match(...)` where `String` is non-null but
                    // `.match(...)` can return `null`), never suppress the null-deref!
                    if is_explicit_nullable_stdlib(ident) {
                        return false;
                    }
                    if contracts.contains(ident) {
                        matched_contract = true;
                    }
                }
                continue;
            }
            i += 1;
        }
        if matched_contract {
            return true;
        }
    }

    false
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn non_execution_builtin_predicates_and_string_inspectors_excluded() {
        for name in [
            "is_null",
            "\\is_null",
            "isset",
            "empty",
            "is_string",
            "isinstance",
            "typeof",
            "strlen",
            "mb_strlen",
            "preg_match",
            "str_replace",
            "json_encode",
            "base64_encode",
            "vsprintf",
            "sprintf",
        ] {
            assert!(
                is_non_execution_builtin_or_predicate(name),
                "expected {name} to be recognized as non-execution inspection builtin"
            );
        }
        for exec_sink in [
            "query",
            "execute",
            "exec",
            "eval",
            "system",
            "unserialize",
            "shell_exec",
            "prepare",
        ] {
            assert!(
                !is_non_execution_builtin_or_predicate(exec_sink),
                "execution/query callee {exec_sink} must NOT be excluded"
            );
        }
    }
}
