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

use ironoak::{
    Error as ParseError, Language, Limits, ParallelConfig, Parser, Tree, choose_workers_for_lengths,
};
use ironoak_ir::{FileId, FileIr, WorkspaceIr, lower_tree};
use maple_abi::{
    ALL_SOURCE_BITS, ALL_TYPESTATE_BITS, BIN_AND, BIN_EQ, BIN_NE, BIN_OR, CONST_INT, HAZ_PATH,
    HAZ_XSS, MAPLE_ERR_HIT_CAP, MAPLE_ERR_KEY_CAP, MAPLE_MAX_PARAMS, MAPLE_NO_BLOCK,
    MAPLE_NO_ORIGIN, MapleBlock, MapleCharSet128, MapleFuncSummary, MapleInst, MapleNeedle,
    OP_BRANCH_CONST, OP_CALL_SUMMARY, OP_CHARSET_GUARD, OP_CHARSET_INTERSECT, OP_CONST_BINOP,
    OP_COPY, OP_GUARD_SANITIZE, OP_KILL, OP_LOAD_KEY, OP_MERGE, OP_NOP, OP_RETURN, OP_SANITIZE,
    OP_SINK, OP_SOURCE, OP_TYPESTATE, PARAM_TAG_MASK, TS_MAYBE_NULL, TS_OP_SET, const_tag,
    unpack_const_int,
};
use maple_lower::{
    CallFeatureInput, InferredApiRole, InferredConfigRole, InferredGraphRole, LinkedWorkspace,
    LoweredFile, LoweredFunction, RepoConfigDistribution, WorkspaceFuncs,
    analyze_repo_graph_context,
    charset::{
        compile_anchored_regex_charset_for_lang, hazards_cleared_by_charset, unescape_literal_bytes,
    },
    eval_call_boundary_sinks, eval_symbolic_string, extract_config_secret_features,
    infer_config_secret_with_model, infer_graph_role_with_model, infer_unseen_api, link_workspace,
    loaded_config_secret_model, loaded_v3_model, lower_file_with_properties,
    mnet::split_ident,
    rule_by_id,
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
    secondary::is_non_scheme_local_fs_root,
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
                    spawn_worker_scoped(s, "maple-reader", move || {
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

/// Explicit 8 MiB worker thread stack size matching macOS/Linux main-thread defaults,
/// preventing stack overflow on deeply nested AST expressions in parallel worker pools.
const WORKER_STACK_BYTES: usize = 8 * 1024 * 1024;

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

/// Parse a heterogeneous batch of `(lang_name, Language, source)` items in parallel on
/// 8 MiB worker threads using LPT ordering, adaptive work stealing, and per-worker
/// language parser reuse.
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
    let cursor = std::sync::atomic::AtomicUsize::new(0);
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
                    let cur = cursor_ref.load(std::sync::atomic::Ordering::Relaxed);
                    if cur >= n {
                        break;
                    }
                    let head_len = lengths_ref[order_ref[cur]];
                    let remaining = n - cur;
                    let batch = if head_len > LARGE_FILE_BYTES {
                        1
                    } else {
                        (remaining / (workers * 4)).clamp(1, MAX_SMALL_BATCH)
                    };
                    let start = cursor_ref.fetch_add(batch, std::sync::atomic::Ordering::Relaxed);
                    if start >= n {
                        break;
                    }
                    let end = (start + batch).min(n);
                    for &orig_idx in &order_ref[start..end] {
                        let (lang_name, lang, src) = inputs[orig_idx];
                        let parser = cache
                            .entry(lang_name)
                            .or_insert_with(|| Parser::with_limits(lang, config.limits));
                        let res = parser.parse(src);
                        local.push((orig_idx, f_ref(orig_idx, res)));
                    }
                }
                local
            }));
        }
        handles
            .into_iter()
            .map(|h| match h.join() {
                Ok(bucket) => bucket,
                Err(payload) => std::panic::resume_unwind(payload),
            })
            .collect()
    });

    let mut slots: Vec<Option<T>> = (0..n).map(|_| None).collect();
    for bucket in buckets {
        for (idx, val) in bucket {
            slots[idx] = Some(val);
        }
    }
    slots
        .into_iter()
        .map(|slot| slot.expect("every input index processed exactly once"))
        .collect()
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
        let jobs: Vec<(&'static str, Language<'static>, &str)> = all_inputs
            .iter()
            .enumerate()
            .map(|(idx, (_, lang_name, src))| {
                (
                    *lang_name,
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

        parallel_parse_polyglot_map(&jobs, parallel_cfg, |idx, res| {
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
    // Phase 1b: Import-Driven Summary-Only Sibling Context Loading (Up to 2 Hops)
    // -------------------------------------------------------------------------
    let mut is_context_only: Vec<bool> = vec![false; target_count];
    if run_sast
        && !lowered_files.is_empty()
        && let Some(target_path) = target_disk_path
        && let Some(mut sib_session) = SiblingDiscoverySession::new(target_path, config)
    {
        let hop1_ctx = sib_session.discover_hop(&lowered_files, true, MAX_SIBLING_SOURCE_FILES);
        for (k, v) in hop1_ctx.properties.0 {
            resource_properties.0.entry(k).or_insert(v);
        }

        let hop1_count = hop1_ctx.source_files.len();
        if hop1_count > 0 {
            let hop1_lowered_start = lowered_files.len();
            parse_and_lower_sibling_batch(
                hop1_ctx.source_files,
                config,
                &resource_properties,
                &mut all_inputs,
                &mut expanded_sources,
                &mut is_context_only,
                &mut line_tables,
                &mut lowered_files,
            );

            // Hop 2: Transitive sibling discovery sharing the EXACT same `MAX_SIBLING_SOURCE_FILES`
            // (64) and `MAX_SIBLING_WALK_ENTRIES` (8,192) budget and `selected_files` set (zero
            // re-parsing!). Skipped if Hop 1 found 0 files or exhausted the budget, and restricted
            // strictly to Priority 0/1 direct imports & referenced type/stem names (NO Priority-2
            // whole-directory fan-out).
            let remaining_files = MAX_SIBLING_SOURCE_FILES.saturating_sub(hop1_count);
            if remaining_files > 0
                && sib_session.entries_visited < MAX_SIBLING_WALK_ENTRIES
                && lowered_files.len() > hop1_lowered_start
            {
                let hop2_ctx = sib_session.discover_hop(
                    &lowered_files[hop1_lowered_start..],
                    false,
                    remaining_files,
                );
                for (k, v) in hop2_ctx.properties.0 {
                    resource_properties.0.entry(k).or_insert(v);
                }
                if !hop2_ctx.source_files.is_empty() {
                    parse_and_lower_sibling_batch(
                        hop2_ctx.source_files,
                        config,
                        &resource_properties,
                        &mut all_inputs,
                        &mut expanded_sources,
                        &mut is_context_only,
                        &mut line_tables,
                        &mut lowered_files,
                    );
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

        // Inter-Procedural Boolean Validator Predicate Summary Pass:
        // Body-driven, zero-hardcoded-name analysis computing `(param_idx, charset_on_true,
        // charset_on_false)` for concrete boolean workspace functions and applying/overriding
        // CFG branch guards at callers before Pass 1/2/3.
        apply_interprocedural_bool_validators(
            &linked,
            &mut lowered_files,
            &all_inputs,
            &expanded_sources,
        );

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
                        spawn_worker_scoped(s, "maple-pass1", move || {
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
                        spawn_worker_scoped(s, "maple-pass3", move || {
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

/// Returns `true` iff `inst_idx` in `func` is a dual-hazard filesystem/URL `OP_SINK(rule=5)`
/// paired in pure IR with an `OP_SINK(rule=4)` on the same variable and source span (e.g. PHP
/// `file_get_contents`).
fn is_ir_dual_path_ssrf_sink(func: &LoweredFunction, inst_idx: usize) -> bool {
    let Some(inst) = func.insts.get(inst_idx) else {
        return false;
    };
    if inst.op != maple_abi::OP_SINK || inst.dst != 5 {
        return false;
    }
    let span = func.inst_spans.get(inst_idx).copied();
    let neighbors = [inst_idx.checked_sub(1), inst_idx.checked_add(1)];
    neighbors.into_iter().flatten().any(|nidx| {
        func.insts.get(nidx).is_some_and(|other| {
            other.op == maple_abi::OP_SINK
                && other.dst == 4
                && other.src1 == inst.src1
                && func.inst_spans.get(nidx).copied() == span
        })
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
        let (holes, _, _) = build_hole_constraints(
            &sym,
            scratch,
            None,
            Some(maple_abi::HAZ_PATH),
            false,
            idx as u32,
            &func.trailing_only_nl_sinks,
        );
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
        && !is_unit_test_function(path, lang_name, src, lf, func);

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
        // Relational Path Confinement: for uncalled standalone library helpers with NO explicit
        // attacker source, a `HAZ_PATH` hit whose ONLY surviving parameter provenance is a typed
        // directory parameter proven as the confinement base (`func.guarded_dir_param_bits`) is
        // relationally safe (`cand ⊆ destDir`). Any caller passing an attacker-controlled `destDir`
        // (`has_explicit_source == true`) STILL fires via `summary.param_to_sink`!
        let hit_param_bits = hit.taint_mask & maple_abi::PARAM_TAG_MASK;
        if !has_explicit_source
            && !is_typestate_hit
            && hit.rule_id == 4
            && hit_param_bits != 0
            && (hit_param_bits & !func.guarded_dir_param_bits) == 0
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

        let raw_hit_charset = MapleCharSet128 {
            lo: hit.charset_lo,
            hi: hit.charset_hi,
        };
        // Soundness Law: SQL quote-escapers (`mysql_real_escape_string`, `mysqli_real_escape_string`,
        // `addslashes`, `pg_escape_string`, `FILTER_SANITIZE_MAGIC_QUOTES`) replace `'` with `\'` or
        // `''` — they do NOT delete `'` or `\` from the output string! Even after composing with
        // `str_replace("\n", "", ...)` or `trim(...)`, `'` and `\` remain present in the runtime
        // output and MUST NEVER suppress Bash `'...'` (`\'` terminates POSIX single quotes!),
        // XPath 1.0 `'...'` (no backslash escapes!), HTML, or Codei sinks (`rule_id != 1`).
        let hit_charset =
            if hit.rule_id != 1 && is_sql_quote_escaped_charset(hit.taint_mask, raw_hit_charset) {
                raw_hit_charset.union(MapleCharSet128::from_bytes(b"'\\"))
            } else {
                raw_hit_charset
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
                    let (holes, _, _) = build_hole_constraints(
                        &b.template,
                        scratch,
                        fb_cs,
                        None,
                        hit.rule_id == 1,
                        hit.inst_idx,
                        &func.trailing_only_nl_sinks,
                    );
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
                let (holes, _, _) = build_hole_constraints(
                    &sym,
                    scratch,
                    fb_cs,
                    None,
                    hit.rule_id == 1,
                    hit.inst_idx,
                    &func.trailing_only_nl_sinks,
                );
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
            let (holes, _, _) = build_hole_constraints(
                &sym,
                scratch,
                fb_cs,
                Some(maple_abi::HAZ_PATH),
                false,
                hit.inst_idx,
                &func.trailing_only_nl_sinks,
            );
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
            let (holes, _, _) = build_hole_constraints(
                &sym,
                scratch,
                fb_cs,
                Some(haz),
                false,
                hit.inst_idx,
                &func.trailing_only_nl_sinks,
            );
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
                    if hit.rule_id == 5 && is_ssrf_authority_invariant(&sym) {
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
                    let is_dual_path_ssrf_local_root = hit.rule_id == 5
                        && is_ir_dual_path_ssrf_sink(func, hit.inst_idx as usize)
                        && is_non_scheme_local_fs_root(&sym.template, &holes);
                    if hit.rule_id == 5
                        && (is_ssrf_authority_invariant(&sym) || is_dual_path_ssrf_local_root)
                    {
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
            if (arg_slot.taint & ALL_SOURCE_BITS) == 0 || arg_slot.charset.is_empty() {
                continue;
            }
            let Some(sym) = eval_symbolic_string(ctx.ws_funcs, gid as u32, arg_var, inst_idx)
            else {
                continue;
            };
            let (holes, has_ext, _) = build_hole_constraints(
                &sym,
                scratch,
                None,
                Some(embedded_lang.hazard_bit()),
                rule_id == 1,
                inst_idx,
                &func.trailing_only_nl_sinks,
            );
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
    let allow_param_shape = allow_library_root_param_hits;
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
                let (holes, has_ext, has_param) = build_hole_constraints(
                    &sym,
                    scratch,
                    None,
                    None,
                    true,
                    cs.inst_idx,
                    &func.trailing_only_nl_sinks,
                );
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
                    if lang == EmbeddedLang::Html
                        && !is_html_output_or_rendering_call(
                            &cs.callee_raw,
                            &cs.method_name,
                            cs.receiver_name.as_deref().unwrap_or(""),
                            cs.receiver_type.as_deref().unwrap_or(""),
                            cs.arg_vars.len(),
                            lang_name,
                        )
                    {
                        continue;
                    }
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
                    el == EmbeddedLang::Sql,
                    cs.inst_idx,
                    &func.trailing_only_nl_sinks,
                );
                if !has_ext && !(allow_param_shape && has_param) {
                    continue;
                }
                match prove_differential_ast(el, &boundary.template.template, &holes) {
                    v @ DifferentialVerdict::AstMutated { .. } => Some(v),
                    _ => None,
                }
            } else {
                let (holes, has_ext, has_param) = build_hole_constraints(
                    &boundary.template,
                    scratch,
                    None,
                    None,
                    true,
                    cs.inst_idx,
                    &func.trailing_only_nl_sinks,
                );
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
                if boundary.known_rule_id.is_none()
                    && lang == EmbeddedLang::Html
                    && !is_html_output_or_rendering_call(
                        &boundary.boundary_callee,
                        boundary_leaf,
                        "",
                        "",
                        cs.arg_vars.len(),
                        lang_name,
                    )
                {
                    continue;
                }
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
    // (and uncalled functions returning HTML built directly from an explicit HTTP source or
    // request-handle parameter like `function renderBadge(array $req): string`).
    let req_param_bits: u64 = if !called {
        func.param_names
            .iter()
            .enumerate()
            .fold(0u64, |acc, (idx, pn)| {
                if idx < 16 && maple_lower::catalog::is_request_handle_param(pn, "") {
                    acc | maple_abi::param_tag_bit(idx as u8)
                } else {
                    acc
                }
            })
    } else {
        0
    };
    let check_html_return = func.is_entrypoint || !called;
    if check_html_return {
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
                let ret_has_ext = (ret_slot.taint & ALL_SOURCE_BITS) != 0;
                let ret_has_req_param =
                    req_param_bits != 0 && (ret_slot.taint & req_param_bits) != 0;
                if !ret_has_ext && !ret_has_req_param {
                    continue;
                }
                let Some(sym) = eval_symbolic_string(ctx.ws_funcs, gid as u32, ret_var, inst_idx)
                else {
                    continue;
                };
                let (holes, has_ext, has_param) = build_hole_constraints(
                    &sym,
                    scratch,
                    None,
                    Some(HAZ_XSS),
                    false,
                    inst_idx,
                    &func.trailing_only_nl_sinks,
                );
                if !has_ext && !(ret_has_req_param && has_param) {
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
    //    An uncalled library function (including class-named constructors / `initialize`) with no
    //    explicit attacker source that forwards a bare parameter with zero code/data erasure shape
    //    (`Const + Hole`) is a driver/renderer/logger primitive wrapper rather than a vulnerability.
    //    Whole-payload sinks (`Deser`, `XXE`, `SSRF`, `CmdI`, `CodeI`, `Path`) are NEVER blanket-
    //    suppressed for constructors — they must pass Section 2's structural self-delegate check!
    if matches!(hit.rule_id, 1 | 3 | 12 | 13) {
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
    let sink_tokens: Vec<String> = if matches!(
        leading_kw.to_ascii_lowercase().as_str(),
        "require" | "require_once" | "include" | "include_once" | "eval" | "exec"
    ) {
        split_ident(leading_kw)
    } else {
        // Include both sink receiver and method tokens (e.g. `Class.forName` -> `["class", "for", "name"]`)
        // so wrapper methods like `Classes.getClass` match `Class.forName` cleanly while excluding
        // trivial receiver pronouns (`this`, `self`, `super`, `cls`, `static`).
        let before_paren = sink_after_ret.split('(').next().unwrap_or("").trim();
        let call_expr = before_paren
            .rsplit(|c: char| {
                c.is_ascii_whitespace()
                    || matches!(c, '=' | ',' | ';' | '!' | '?' | '+' | '&' | '|')
            })
            .find(|s| !s.is_empty())
            .unwrap_or("");
        let mut toks = Vec::new();
        for seg in call_expr.split(['.', ':', '>']) {
            let trimmed = seg.trim().trim_start_matches('$');
            if trimmed.is_empty()
                || matches!(
                    trimmed.to_ascii_lowercase().as_str(),
                    "this" | "self" | "super" | "cls" | "static" | "new"
                )
            {
                continue;
            }
            toks.extend(split_ident(trimmed));
        }
        toks
    };
    fn_tokens
        .iter()
        .any(|t| t.len() >= 3 && sink_tokens.iter().any(|st| st == t))
}

/// General, zero-framework-name output/rendering theorem for zero-catalog `EmbeddedLang::Html`
/// (`known_rule_id.is_none()`):
///
/// An unresolved call is an HTML rendering/output boundary iff:
/// 1. Its identifier tokens do NOT express pure parsing/tokenizing/sanitizing/disk-file I/O, AND
/// 2. Either its identifier tokens express HTML/DOM/HTTP output or rendering semantics (`render`,
///    `mount`, `html`, `response`, `respond`, `reply`, `send`, `output`, `echo`, `display`,
///    `show`, `flush`, `serve`, `write`, `writeln`, `inject`, `inner`, `outer`, `template`,
///    `view`, `page`, `body`, `markup`, `fragment`, `dom`, `component`, `widget`), OR Maple's
///    INT8 `MNET` classifier (`infer_unseen_api`) infers `InferredApiRole::SinkXss`.
///
/// Keeps unknown rendering/output helpers (`render_html`, `send_html`, `mountFragment`,
/// `new Response(...)`) active while never firing on arbitrary non-output calls (hooks, parsers,
/// data constructors, or disk-file writers) without naming any framework or library!
fn is_html_output_or_rendering_call(
    callee_raw: &str,
    method_name: &str,
    receiver_raw: &str,
    receiver_type: &str,
    arg_count: usize,
    lang: &str,
) -> bool {
    let clean_raw = callee_raw
        .trim()
        .strip_prefix("new ")
        .unwrap_or(callee_raw.trim())
        .trim_start_matches('\\');
    let clean_method = method_name.trim_start_matches('\\');

    let mut tokens: Vec<String> = Vec::new();
    for seg in clean_raw.split(['.', ':', '>', '/']) {
        let t = seg.trim().trim_start_matches('$');
        if !t.is_empty()
            && !matches!(
                t.to_ascii_lowercase().as_str(),
                "this" | "self" | "super" | "cls" | "static"
            )
        {
            tokens.extend(split_ident(t));
        }
    }
    if tokens.is_empty() {
        tokens.extend(split_ident(clean_method));
    }

    // Pure parsing / tokenizing / sanitizing / validating / inspecting calls consume markup as
    // input rather than rendering it to a browser/HTTP client.
    let is_parser_or_inspector = tokens.iter().any(|t| {
        matches!(
            t.as_str(),
            "parse"
                | "parser"
                | "tokenize"
                | "tokenizer"
                | "lex"
                | "lexer"
                | "scan"
                | "scanner"
                | "processor"
                | "strip"
                | "clean"
                | "cleaner"
                | "sanitize"
                | "sanitizer"
                | "escape"
                | "encode"
                | "decode"
                | "extract"
                | "validate"
                | "validator"
                | "check"
                | "match"
                | "search"
                | "find"
                | "test"
                | "count"
                | "len"
        )
    });
    if is_parser_or_inspector {
        return false;
    }

    // Pure filesystem file-write calls (`write_file`, `fs.writeFile`) write bytes to disk rather
    // than rendering HTML to an HTTP client.
    let is_disk_file_io = tokens
        .iter()
        .any(|t| matches!(t.as_str(), "file" | "path" | "disk" | "fs"))
        && !tokens
            .iter()
            .any(|t| matches!(t.as_str(), "http" | "response" | "html" | "dom"));
    if is_disk_file_io {
        return false;
    }

    let has_output_or_render_token = tokens.iter().any(|t| {
        matches!(
            t.as_str(),
            "render"
                | "mount"
                | "html"
                | "response"
                | "respond"
                | "reply"
                | "send"
                | "output"
                | "echo"
                | "display"
                | "show"
                | "flush"
                | "serve"
                | "write"
                | "writeln"
                | "inject"
                | "inner"
                | "outer"
                | "template"
                | "view"
                | "page"
                | "body"
                | "markup"
                | "fragment"
                | "dom"
                | "component"
                | "widget"
        )
    });
    if has_output_or_render_token {
        return true;
    }

    let input = CallFeatureInput {
        callee_name: clean_method,
        receiver_raw,
        receiver_type,
        arg_count,
        lang,
        has_html_tpl: true,
        ..Default::default()
    };
    matches!(
        infer_unseen_api(&input),
        Some(InferredApiRole::Sink { rule_id: 3, .. })
    )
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
    let trimmed = method_name
        .trim()
        .trim_start_matches(['\\', '?', ':', '.', '!'])
        .trim();
    let lower = trimmed.to_ascii_lowercase();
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
            | "substr_replace"
            | "mb_str_replace"
            | "strtr"
            | "preg_match"
            | "preg_match_all"
            | "preg_replace"
            | "preg_replace_callback"
            | "wordwrap"
            | "chunk_split"
            | "str_pad"
            | "str_repeat"
            | "ucfirst"
            | "lcfirst"
            | "ucwords"
            | "nl2br"
            | "addcslashes"
            | "stripcslashes"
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
            // Pure in-memory string/buffer builder methods never execute SQL/HTML/shell
            | "append"
            | "appendline"
            | "appendcodepoint"
            | "push_str"
            | "extend_from_slice"
            | "copy_from_slice"
            | "append_bytes"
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

/// Returns `true` iff `(taint, charset)` represents a SQL quote-escaped string (e.g.
/// `addslashes`, `mysql_real_escape_string`, `mysqli_real_escape_string`, `pg_escape_string`,
/// `FILTER_SANITIZE_MAGIC_QUOTES`), INCLUDING after downstream composition with `str_replace` /
/// `trim` (where `charset` is a proper subset of `after_sql_escape()`!).
#[inline]
fn is_sql_quote_escaped_charset(taint: u64, charset: MapleCharSet128) -> bool {
    (taint & maple_abi::HAZ_SQLI) == 0
        && (taint & HAZ_XSS) != 0
        && !charset.contains_byte(b'\'')
        && !charset.contains_byte(b'\\')
        && !charset
            .intersect(MapleCharSet128::from_bytes(b"<>()$`|"))
            .is_empty()
}

fn build_hole_constraints(
    sym: &maple_lower::SymbolicTemplate,
    scratch: &SolverScratch,
    fallback_charset: Option<MapleCharSet128>,
    restore_narrowed_hazard: Option<u64>,
    is_sql_sink: bool,
    sink_inst_idx: u32,
    trailing_only_nl_sinks: &[(u32, u16)],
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
            if !is_sql_sink && is_sql_quote_escaped_charset(slot.taint, slot.charset) {
                slot.charset = slot.charset.union(MapleCharSet128::from_bytes(b"'\\"));
            }
            if let Some(haz) = restore_narrowed_hazard
                && (slot.taint & (ALL_SOURCE_BITS | PARAM_TAG_MASK)) != 0
                && !slot.charset.is_empty()
            {
                if slot.charset != MapleCharSet128::ALL {
                    slot.taint |= haz;
                } else if haz == HAZ_XSS
                    && (slot.taint & HAZ_XSS) == 0
                    && (slot.taint & maple_abi::ALL_INJECTION_HAZ) != 0
                {
                    // HTML-only sanitizer (e.g., `FILTER_SANITIZE_FULL_SPECIAL_CHARS`) cleared
                    // `HAZ_XSS` without restricting non-HTML sinks: evaluate HTML wrong-slot
                    // contexts (`<a href="...">`, `<script>...</script>`) under `after_html_escape()`.
                    slot.taint |= HAZ_XSS;
                    slot.charset = MapleCharSet128::after_html_escape();
                }
            }
            HoleConstraint {
                hole_id: h.hole_id,
                var_id: h.var_id,
                taint_mask: slot.taint,
                charset: slot.charset,
                trailing_only_nl: trailing_only_nl_sinks
                    .binary_search(&(sink_inst_idx, h.var_id))
                    .is_ok(),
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
///   (Dynamic port holes like `http://127.0.0.1:{port}/admin` are intentionally NOT suppressed
///   because attacker-controlled loopback ports enable internal port-scanning / service SSRF.)
fn is_ssrf_authority_invariant(sym: &maple_lower::SymbolicTemplate) -> bool {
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
    // Attacker-controlled ports (`http://127.0.0.1:{port}/admin`) remain flagged as real SSRF!
    !authority.contains("__MAPLE_H")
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

/// Returns `true` when a function is clearly a unit test harness method — recognized strictly via
/// true AST/type/annotation/inheritance test-framework semantics (Go `*testing.T`/`*testing.B`/
/// `*testing.F`/`testing.TB` param types, `@Test`/`[Fact]`/`[Theory]`/`[TestMethod]`/`#[test]`/
/// `@pytest.mark.*` attributes, or `TestCase`/`UnitTest` class inheritance in `lf.hierarchies`) —
/// so uncalled test methods are never promoted as speculative public library roots
/// (`allow_library_root_param_hits`). Functions with explicit attacker sources
/// (`has_explicit_source`) are unaffected.
fn is_unit_test_function(
    _path: &str,
    lang_name: &str,
    src: &str,
    lf: &LoweredFile,
    func: &LoweredFunction,
) -> bool {
    // 1. Test annotations / attributes on the function (`@Test`, `[Fact]`, `[Theory]`,
    //    `[TestMethod]`, `#[test]`, `@pytest.mark.*`, etc.)
    if func.decorators.iter().any(|d| is_test_framework_attr(d)) {
        return true;
    }
    if has_preceding_test_framework_attr(src, func.start_byte as usize) {
        return true;
    }

    // 2. Go `*testing.T` / `*testing.B` / `*testing.F` / `testing.TB` parameter types.
    if lang_name == "go"
        && has_go_testing_param_type(src, func.start_byte as usize, func.end_byte as usize)
    {
        return true;
    }

    // 3. `TestCase` / `UnitTest` inheritance in `lf.hierarchies` (bounded transitive walk).
    if let Some(cls) = func.class_name.as_deref()
        && inherits_from_test_framework_base(cls, &lf.hierarchies)
    {
        return true;
    }

    false
}

fn is_test_framework_attr(raw: &str) -> bool {
    let t = raw.trim();
    if t.is_empty() {
        return false;
    }
    // Java / Kotlin / Python decorators starting with `@`
    // (NOTE: never include `@Before`/`@After` which collide with Spring/AspectJ AOP advice!)
    if let Some(rest) = t.strip_prefix('@') {
        let head = rest.split('(').next().unwrap_or(rest).trim();
        if head.starts_with("pytest.mark.") || head == "pytest.fixture" {
            return true;
        }
        let leaf = head.rsplit('.').next().unwrap_or(head);
        if matches!(
            leaf,
            "Test"
                | "ParameterizedTest"
                | "RepeatedTest"
                | "TestFactory"
                | "TestTemplate"
                | "BeforeEach"
                | "AfterEach"
                | "BeforeAll"
                | "AfterAll"
        ) {
            return true;
        }
    }
    // Rust outer attributes `#[test]`, `#[tokio::test]`, `#[async_std::test]`, `#[rstest]`
    if let Some(inner) = t.strip_prefix("#[").and_then(|s| s.strip_suffix(']')) {
        let head = inner.split('(').next().unwrap_or(inner).trim();
        let leaf = head.rsplit("::").next().unwrap_or(head).trim();
        if matches!(leaf, "test" | "rstest" | "bench") {
            return true;
        }
    }
    // C# / .NET attributes `[Fact]`, `[Theory]`, `[TestMethod]`, `[Test]`, `[TestCase(...)]`
    if let Some(inner) = t.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
        for part in inner.split(',') {
            let head = part.split('(').next().unwrap_or(part).trim();
            let leaf = head.rsplit('.').next().unwrap_or(head).trim();
            if matches!(
                leaf,
                "Fact"
                    | "Theory"
                    | "TestMethod"
                    | "DataTestMethod"
                    | "Test"
                    | "TestCase"
                    | "TestCaseSource"
            ) {
                return true;
            }
        }
    }
    false
}

fn has_preceding_test_framework_attr(src: &str, fn_start: usize) -> bool {
    let start = fn_start.min(src.len());
    if start == 0 || !src.is_char_boundary(start) {
        return false;
    }
    // Inspect up to 4 immediately preceding non-empty lines for outer attributes/annotations
    // in languages where attributes may be sibling CST nodes outside `func.start_byte`.
    let before = &src[..start];
    let mut checked = 0usize;
    for raw_line in before.lines().rev() {
        let line = raw_line.trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with('@') || line.starts_with("#[") || line.starts_with('[') {
            if is_test_framework_attr(line) {
                return true;
            }
            checked += 1;
            if checked >= 4 {
                break;
            }
        } else {
            break;
        }
    }
    false
}

fn has_go_testing_param_type(src: &str, fn_start: usize, fn_end: usize) -> bool {
    let mut cap_end = fn_end.min(fn_start.saturating_add(512)).min(src.len());
    while cap_end > fn_start && !src.is_char_boundary(cap_end) {
        cap_end -= 1;
    }
    let slice = slice_span_usize(src, fn_start, cap_end);
    let header = slice.split('{').next().unwrap_or(slice);
    let bytes = header.as_bytes();
    for needle in ["*testing.T", "*testing.B", "*testing.F", "testing.TB"] {
        let mut offset = 0usize;
        while let Some(rel) = header[offset..].find(needle) {
            let after = offset + rel + needle.len();
            let boundary_ok = bytes
                .get(after)
                .is_none_or(|&b| !(b.is_ascii_alphanumeric() || b == b'_'));
            if boundary_ok {
                return true;
            }
            offset = after;
        }
    }
    false
}

fn inherits_from_test_framework_base(
    cls: &str,
    hierarchies: &[maple_lower::TypeHierarchy],
) -> bool {
    if hierarchies.is_empty() {
        return false;
    }
    let mut visited: HashSet<&str> = HashSet::new();
    let mut frontier: Vec<&str> = vec![cls];
    visited.insert(cls);
    for _ in 0..8 {
        if frontier.is_empty() {
            break;
        }
        let mut next = Vec::new();
        for cur in frontier {
            for h in hierarchies {
                if h.child == cur {
                    let base = h.parent.split('<').next().unwrap_or(&h.parent).trim();
                    let leaf = base.rsplit(['.', ':', '\\']).next().unwrap_or(base).trim();
                    if leaf.ends_with("TestCase")
                        || leaf.ends_with("UnitTest")
                        || leaf == "TestSuite"
                    {
                        return true;
                    }
                    if visited.insert(leaf) {
                        next.push(leaf);
                    }
                }
            }
        }
        frontier = next;
    }
    false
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
    wildcard_dir_prefixes: HashSet<String>,
    dir_segments: HashSet<String>,
    /// Parent directory paths of seed files (for Hop 2 relative/same-package subtree scoping).
    seed_parent_dirs: HashSet<String>,
    file_stems: HashSet<String>,
    referenced_stems: HashSet<String>,
}

impl ImportHints {
    fn from_lowered_files(lowered_files: &[LoweredFile]) -> Self {
        let mut hints = Self {
            families: HashSet::new(),
            exact_path_suffixes: HashSet::new(),
            dir_prefixes: HashSet::new(),
            wildcard_dir_prefixes: HashSet::new(),
            dir_segments: HashSet::new(),
            seed_parent_dirs: HashSet::new(),
            file_stems: HashSet::new(),
            referenced_stems: HashSet::new(),
        };

        for lf in lowered_files {
            hints.families.insert(lang_family(lf.language));
            // Allow descending into the enclosing directories of already-loaded files when
            // searching for directly referenced type stems (does NOT enable directory fan-out).
            let norm_lf_path = lf.path.replace('\\', "/").to_ascii_lowercase();
            let lf_parts: Vec<&str> = norm_lf_path.split('/').filter(|p| !p.is_empty()).collect();
            if lf_parts.len() >= 2 {
                let parent_dir = lf_parts[..lf_parts.len() - 1].join("/");
                hints.seed_parent_dirs.insert(parent_dir);
                for &seg in &lf_parts[..lf_parts.len() - 1] {
                    if !is_generic_root_segment(seg) {
                        hints.dir_segments.insert(seg.to_string());
                    }
                }
            }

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
                        hints.add_wildcard_dir_suffixes(&segs);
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

            // Capture explicitly referenced base types, factory return types, and receiver types
            // for same-hierarchy CHA.
            for h in &lf.hierarchies {
                if let Some(stem) = clean_type_stem(&h.parent) {
                    hints.referenced_stems.insert(stem);
                }
            }
            for func in &lf.functions {
                for ft in &func.factory_returns {
                    if let Some(stem) = clean_type_stem(ft) {
                        hints.referenced_stems.insert(stem);
                    }
                }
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

    fn add_wildcard_dir_suffixes(&mut self, segs: &[String]) {
        for start in 0..segs.len() {
            let sub = &segs[start..];
            if sub.len() < 2 {
                continue;
            }
            self.wildcard_dir_prefixes.insert(sub.join("/"));
        }
    }

    /// Returns `Some(priority)` (`0` = direct import match, `1` = module index / multi-segment
    /// package dir / Hop-2 same-subtree stem match, `2` = Hop-1 single-segment package dir or
    /// referenced type match) if `rel_path` matches target imports.
    ///
    /// When `allow_dir_fanout == false` (Hop 2), bare cross-package stem collisions and Priority-2
    /// whole-directory fan-out are strictly disabled: ONLY multi-segment `exact_path_suffixes` or
    /// same-subtree relative imports/referenced stems match!
    fn match_priority(&self, rel_path: &str, allow_dir_fanout: bool) -> Option<u8> {
        let lower = rel_path.replace('\\', "/").to_ascii_lowercase();
        let stripped = strip_known_source_ext(&lower);
        let parts: Vec<&str> = stripped.split('/').filter(|p| !p.is_empty()).collect();
        let &stem = parts.last()?;
        let parent_parts = &parts[..parts.len() - 1];
        let parent_dir = parent_parts.join("/");
        let in_same_seed_subtree = !parent_dir.is_empty()
            && self.seed_parent_dirs.iter().any(|sd| {
                parent_dir == *sd
                    || parent_dir.ends_with(&format!("/{sd}"))
                    || sd.ends_with(&format!("/{parent_dir}"))
            });

        // Priority 0: Exact multi-segment module path suffix (ALWAYS exact on Hop 1 & Hop 2).
        for start in 0..parts.len() {
            if parts.len() - start >= 2 {
                let suffix = parts[start..].join("/");
                if self.exact_path_suffixes.contains(&suffix) {
                    return Some(0);
                }
            }
        }
        // Single-segment `file_stems`: on Hop 2, restrict strictly to same package subtree so
        // bare stems never pollute across unrelated `src`/`lib`/`core` packages!
        if self.file_stems.contains(stem) && (allow_dir_fanout || in_same_seed_subtree) {
            return Some(0);
        }

        // Priority 1: Index / __init__ / mod files represent their enclosing directory module.
        if matches!(stem, "index" | "__init__" | "mod") && !parent_parts.is_empty() {
            for start in 0..parent_parts.len() {
                if !allow_dir_fanout && parent_parts.len() - start < 2 {
                    break;
                }
                let sub = parent_parts[start..].join("/");
                if self.exact_path_suffixes.contains(&sub)
                    || (allow_dir_fanout && self.dir_prefixes.contains(&sub))
                    || (!allow_dir_fanout && self.wildcard_dir_prefixes.contains(&sub))
                {
                    return Some(1);
                }
            }
            if (allow_dir_fanout || in_same_seed_subtree)
                && let Some(&dir_leaf) = parent_parts.last()
                && self.file_stems.contains(dir_leaf)
            {
                return Some(1);
            }
        }

        // Priority 1: Multi-segment imported package/directory prefix (on Hop 2, explicit wildcard
        // multi-segment packages only — never whole-directory fan-out from single-class imports).
        let dir_set = if allow_dir_fanout {
            &self.dir_prefixes
        } else {
            &self.wildcard_dir_prefixes
        };
        for start in 0..parent_parts.len() {
            if parent_parts.len() - start >= 2 {
                let sub = parent_parts[start..].join("/");
                if dir_set.contains(&sub) {
                    return Some(1);
                }
            }
        }

        // Directly referenced parent/receiver/factory type stem (on Hop 2, restricted to same
        // package subtree to avoid cross-package bare-stem collisions).
        if self.referenced_stems.contains(stem) && (allow_dir_fanout || in_same_seed_subtree) {
            return Some(if allow_dir_fanout { 2 } else { 1 });
        }

        // Priority 2 (Hop 1 ONLY): Single-segment imported package directory whole-dir fan-out.
        if allow_dir_fanout {
            for &dir_seg in parent_parts {
                if !is_generic_root_segment(dir_seg) && self.dir_prefixes.contains(dir_seg) {
                    return Some(2);
                }
            }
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
    allow_dir_fanout: bool,
    max_source_bytes: usize,
    entries_visited: &'a mut usize,
    selected_files: &'a HashSet<PathBuf>,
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
    if depth > MAX_SIBLING_WALK_DEPTH || *state.entries_visited >= MAX_SIBLING_WALK_ENTRIES {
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
        *state.entries_visited += 1;
        if *state.entries_visited >= MAX_SIBLING_WALK_ENTRIES {
            break;
        }
        entries.push(entry.path());
    }
    entries.sort();

    for path in entries {
        if *state.entries_visited >= MAX_SIBLING_WALK_ENTRIES {
            break;
        }
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        // Use `symlink_metadata` and skip symlinks to prevent symlink cycles / directory escape!
        let Ok(meta) = fs::symlink_metadata(&path) else {
            continue;
        };
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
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
        if !meta.is_file()
            || path == state.canonical_target
            || path.starts_with(state.canonical_target)
        {
            continue;
        }
        if state.selected_files.contains(&path) || !state.visited_files.insert(path.clone()) {
            continue;
        }

        if is_properties_or_ini(&path) {
            if (meta.len() as usize) <= MAX_SIBLING_FILE_BYTES {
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
        if (meta.len() as usize) > state.max_source_bytes {
            continue;
        }
        let rel_path = path
            .strip_prefix(root)
            .map(|r| normalize_uri_path(&r.to_string_lossy()))
            .unwrap_or_else(|_| normalize_uri_path(&path.to_string_lossy()));
        if let Some(prio) = state
            .hints
            .match_priority(&rel_path, state.allow_dir_fanout)
        {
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

struct SiblingDiscoverySession<'a> {
    canonical_target: PathBuf,
    target_is_dir: bool,
    search_roots: Vec<PathBuf>,
    resource_roots: Vec<PathBuf>,
    config: &'a ScanConfig,
    entries_visited: usize,
    selected_files: HashSet<PathBuf>,
    config_files_loaded: usize,
}

impl<'a> SiblingDiscoverySession<'a> {
    fn new(target: &Path, config: &'a ScanConfig) -> Option<Self> {
        let target_is_dir = target.is_dir();
        let canonical_target = fs::canonicalize(target).unwrap_or_else(|_| target.to_path_buf());
        let canonical_temp = fs::canonicalize(std::env::temp_dir()).ok();

        // When scanning a directory that is itself a project root, everything inside the project
        // was already scanned — do NOT climb into parent directories containing unrelated repos.
        if target_is_dir && is_project_root(&canonical_target) {
            return None;
        }

        let base_dir = if target_is_dir {
            canonical_target.clone()
        } else {
            canonical_target.parent()?.to_path_buf()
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
            return None;
        }

        let mut selected_files = HashSet::new();
        if !target_is_dir {
            selected_files.insert(canonical_target.clone());
        }

        Some(Self {
            canonical_target,
            target_is_dir,
            search_roots,
            resource_roots,
            config,
            entries_visited: 0,
            selected_files,
            config_files_loaded: 0,
        })
    }

    fn discover_hop(
        &mut self,
        seed_files: &[LoweredFile],
        allow_dir_fanout: bool,
        max_source_files: usize,
    ) -> SiblingContext {
        if seed_files.is_empty()
            || max_source_files == 0
            || self.entries_visited >= MAX_SIBLING_WALK_ENTRIES
        {
            return SiblingContext::default();
        }

        let hints = ImportHints::from_lowered_files(seed_files);
        let mut visited_dirs = HashSet::new();
        if self.target_is_dir {
            visited_dirs.insert(self.canonical_target.clone());
        }
        let max_source_bytes = MAX_SIBLING_FILE_BYTES.min(self.config.max_file_bytes);

        let (mut source_candidates, mut config_candidates) = {
            let mut state = SiblingWalkState {
                canonical_target: &self.canonical_target,
                config: self.config,
                hints: &hints,
                allow_dir_fanout,
                max_source_bytes,
                entries_visited: &mut self.entries_visited,
                selected_files: &self.selected_files,
                visited_dirs,
                visited_files: HashSet::new(),
                source_candidates: Vec::new(),
                config_candidates: Vec::new(),
            };

            for root in &self.search_roots {
                walk_sibling_dir(root, root, 0, false, &mut state);
            }
            if allow_dir_fanout {
                for res_root in &self.resource_roots {
                    walk_sibling_dir(res_root, res_root, 0, true, &mut state);
                }
            }
            (state.source_candidates, state.config_candidates)
        };

        // Deterministically prioritize directly imported files before package-level siblings,
        // strictly bounded to `max_source_files` (remaining shared budget).
        source_candidates.sort_by(|a, b| (a.0, &a.1, &a.2).cmp(&(b.0, &b.1, &b.2)));
        source_candidates.truncate(max_source_files);

        let mut source_files = Vec::with_capacity(source_candidates.len());
        for (_, rel_path, full_path, lang_name) in source_candidates {
            let Ok(content) = fs::read_to_string(&full_path) else {
                continue;
            };
            if content.len() > max_source_bytes {
                continue;
            }
            self.selected_files.insert(full_path);
            let effective_lang = resolve_effective_language(lang_name, &content);
            source_files.push((rel_path, effective_lang, content));
        }

        let remaining_configs = MAX_SIBLING_CONFIG_FILES.saturating_sub(self.config_files_loaded);
        config_candidates.sort();
        config_candidates.truncate(remaining_configs);

        let mut properties = ResourceProperties::default();
        for cfg_path in config_candidates {
            if let Ok(content) = fs::read_to_string(&cfg_path)
                && content.len() <= MAX_SIBLING_FILE_BYTES
            {
                self.selected_files.insert(cfg_path);
                self.config_files_loaded += 1;
                properties.parse_into(&content);
            }
        }

        SiblingContext {
            source_files,
            properties,
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn parse_and_lower_sibling_batch(
    batch: Vec<(String, &'static str, String)>,
    config: &ScanConfig,
    resource_properties: &ResourceProperties,
    all_inputs: &mut Vec<(String, &'static str, String)>,
    expanded_sources: &mut Vec<Option<String>>,
    is_context_only: &mut Vec<bool>,
    line_tables: &mut Vec<Vec<u32>>,
    lowered_files: &mut Vec<LoweredFile>,
) {
    if batch.is_empty() {
        return;
    }
    let props_opt = (!resource_properties.is_empty()).then_some(&resource_properties.0);
    let sib_start = all_inputs.len();
    let sib_count = batch.len();
    for (sib_path, sib_lang, sib_src) in batch {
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
        let sib_jobs: Vec<(&'static str, Language<'static>, &str)> = (sib_start
            ..sib_start + sib_count)
            .map(|idx| {
                let (_, lang_name, ref orig_src) = all_inputs[idx];
                (
                    lang_name,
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

        parallel_parse_polyglot_map(&sib_jobs, sib_parallel_cfg, |rel_idx, res| {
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
                    let lang = Language::by_name(lang_name).expect("validated Ironoak language");
                    Parser::new(lang).parse(src)
                }
            };

            let lowered = tree_res.ok().map(|tree| {
                lower_file_with_properties(idx as u32, path.clone(), lang_name, &tree, props_opt)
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

/// Discovers bounded, import-matched sibling source files (up to 64 files total across up to 2
/// transitive hops, <= 256 KiB each) and sibling `.properties`/`.ini` config files (up to 16 files)
/// for a scanned file or subdirectory `target` (up to 3 ancestor directories, stopping at project
/// root markers).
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
    let Some(mut session) = SiblingDiscoverySession::new(target, config) else {
        return SiblingContext::default();
    };

    let mut ctx = session.discover_hop(lowered_files, true, MAX_SIBLING_SOURCE_FILES);
    let hop1_count = ctx.source_files.len();
    let remaining_files = MAX_SIBLING_SOURCE_FILES.saturating_sub(hop1_count);
    if hop1_count == 0
        || remaining_files == 0
        || session.entries_visited >= MAX_SIBLING_WALK_ENTRIES
    {
        return ctx;
    }

    // Parse & lower Hop 1 files to extract Hop 2 direct imports and referenced type stems.
    let mut hop1_lowered: Vec<LoweredFile> = Vec::with_capacity(hop1_count);
    for (idx, (rel_path, lang_name, src)) in ctx.source_files.iter().enumerate() {
        let Some(lang) = Language::by_name(lang_name) else {
            continue;
        };
        let expanded = maybe_expand_python_tabs(lang_name, src);
        let eff_src = effective_source(src, &expanded);
        let mut parser = Parser::with_limits(lang, limits_for_source(eff_src.len()));
        let tree_res = parser
            .parse(eff_src)
            .or_else(|_| Parser::new(lang).parse(eff_src));
        if let Ok(tree) = tree_res {
            hop1_lowered.push(lower_file_with_properties(
                idx as u32,
                rel_path.clone(),
                lang_name,
                &tree,
                None,
            ));
        }
    }

    if !hop1_lowered.is_empty() {
        let hop2_ctx = session.discover_hop(&hop1_lowered, false, remaining_files);
        ctx.source_files.extend(hop2_ctx.source_files);
        for (k, v) in hop2_ctx.properties.0 {
            ctx.properties.0.entry(k).or_insert(v);
        }
    }

    ctx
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

// -----------------------------------------------------------------------------
// Inter-Procedural Boolean Validator Predicate Summaries (Body-Driven, Zero Names)
// -----------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ParamPredicateFact {
    charset_on_true: MapleCharSet128,
    charset_on_false: MapleCharSet128,
    clear_haz_on_true: u64,
    clear_haz_on_false: u64,
}

impl ParamPredicateFact {
    const fn unconstrained() -> Self {
        Self {
            charset_on_true: MapleCharSet128::ALL,
            charset_on_false: MapleCharSet128::ALL,
            clear_haz_on_true: 0,
            clear_haz_on_false: 0,
        }
    }

    fn join(self, other: Self) -> Self {
        Self {
            charset_on_true: self.charset_on_true.union(other.charset_on_true),
            charset_on_false: self.charset_on_false.union(other.charset_on_false),
            clear_haz_on_true: self.clear_haz_on_true & other.clear_haz_on_true,
            clear_haz_on_false: self.clear_haz_on_false & other.clear_haz_on_false,
        }
    }

    fn is_nontrivial(self) -> bool {
        self.charset_on_true != MapleCharSet128::ALL
            || self.charset_on_false != MapleCharSet128::ALL
            || self.clear_haz_on_true != 0
            || self.clear_haz_on_false != 0
    }
}

#[derive(Clone, Debug, Default)]
struct BoolValidatorSummary {
    has_concrete_body: bool,
    params: Vec<ParamPredicateFact>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BranchMode {
    Both,
    TrueOnly,
    FalseOnly,
}

#[inline]
const fn flip_branch_mode(mode: BranchMode) -> BranchMode {
    // De Morgan's Law: negating a condition swaps which branch (`true` vs `false`) carries
    // a sound implication about the underlying validator predicate.
    // Example: `a = valid(x) || is_admin` constrains `a == false` (`FalseOnly`).
    // Negating to `b = !a = !(valid(x) || is_admin)` constrains `b == true` (`TrueOnly`),
    // NOT `b == false`!
    match mode {
        BranchMode::Both => BranchMode::Both,
        BranchMode::TrueOnly => BranchMode::FalseOnly,
        BranchMode::FalseOnly => BranchMode::TrueOnly,
    }
}

#[derive(Clone, Copy, Debug)]
struct GatedBranch {
    cond_blk: usize,
    branch_inst_idx: usize,
    branch_span: (u32, u32),
    negated: bool,
    mode: BranchMode,
}

fn apply_interprocedural_bool_validators(
    linked: &LinkedWorkspace,
    lowered_files: &mut [LoweredFile],
    all_inputs: &[(String, &'static str, String)],
    expanded_sources: &[Option<String>],
) {
    let total = linked.total_functions;
    if total == 0 {
        return;
    }

    // Phase A: Bottom-up over Tarjan SCC `topo_order`, summarize concrete workspace functions.
    let mut summaries: Vec<BoolValidatorSummary> = vec![BoolValidatorSummary::default(); total];
    for &gid in &linked.topo_order {
        let Some(&(lf_idx, fn_idx)) = linked.func_locations.get(gid) else {
            continue;
        };
        let lf = &lowered_files[lf_idx];
        let func = &lf.functions[fn_idx];
        if !func.has_body || func.blocks.is_empty() || func.name == "<top_level>" {
            continue;
        }
        let file_idx = lf.file_id as usize;
        let full_src = all_inputs
            .get(file_idx)
            .map(|(_, _, orig)| effective_source(orig, &expanded_sources[file_idx]))
            .unwrap_or("");
        summaries[gid] = summarize_bool_validator(func, lf.language, full_src, &summaries, linked);
    }

    // Phase B: Apply exact proven predicate summaries at callers ONLY when the call site was
    // resolved via exact closed-world resolution (`linked.exact_closed_world_calls`) and its
    // return value gates a CFG branch.
    for lf in lowered_files.iter_mut() {
        for func in lf.functions.iter_mut() {
            if func.blocks.is_empty() || func.call_sites.is_empty() {
                continue;
            }
            apply_bool_validators_to_caller(func, &summaries, linked);
        }
    }
}

fn join_target_summaries(
    targets: &[u32],
    summaries: &[BoolValidatorSummary],
) -> Option<Vec<ParamPredicateFact>> {
    if targets.is_empty() {
        return None;
    }
    let mut max_params = 0usize;
    for &tgid in targets {
        let s = summaries.get(tgid as usize)?;
        if !s.has_concrete_body {
            return None;
        }
        max_params = max_params.max(s.params.len());
    }
    if max_params == 0 {
        return Some(Vec::new());
    }
    let mut joined = Vec::with_capacity(max_params);
    for p in 0..max_params {
        let mut acc: Option<ParamPredicateFact> = None;
        for &tgid in targets {
            let s = &summaries[tgid as usize];
            let fact = s
                .params
                .get(p)
                .copied()
                .unwrap_or_else(ParamPredicateFact::unconstrained);
            acc = Some(match acc {
                None => fact,
                Some(prev) => prev.join(fact),
            });
        }
        joined.push(acc.unwrap_or_else(ParamPredicateFact::unconstrained));
    }
    Some(joined)
}

fn find_gated_branch(
    func: &LoweredFunction,
    cs: &maple_lower::PendingCallSite,
) -> Option<GatedBranch> {
    let mut cur_blk = cs.block_idx as usize;
    let blk = *func.blocks.get(cur_blk)?;
    let blk_start = blk.inst_start as usize;
    let blk_end = blk_start
        .saturating_add(blk.inst_len as usize)
        .min(func.insts.len());
    let start_idx = (cs.inst_idx as usize).saturating_add(1);

    let mut derived: HashMap<u16, (bool, BranchMode)> = HashMap::new();
    let mut const_ints: HashMap<u16, i64> = HashMap::new();
    derived.insert(cs.ret_var, (false, BranchMode::Both));

    // Scan remaining instructions in `cs.block_idx`, and at most 1 unconditional fallthrough block
    // (covers `ok = check(x); if ok:` when lowered across adjacent blocks).
    for hop in 0..2 {
        let b = *func.blocks.get(cur_blk)?;
        let s = if hop == 0 {
            start_idx.max(b.inst_start as usize)
        } else {
            b.inst_start as usize
        };
        let e = (b.inst_start as usize)
            .saturating_add(b.inst_len as usize)
            .min(func.insts.len());
        if hop == 0 && s > blk_end {
            return None;
        }
        for (idx, inst) in func.insts.iter().enumerate().take(e).skip(s) {
            match inst.op {
                OP_KILL => {
                    if const_tag(inst.imm as i64) == CONST_INT {
                        const_ints.insert(inst.dst, unpack_const_int(inst.imm as i64));
                    } else {
                        const_ints.remove(&inst.dst);
                    }
                    derived.remove(&inst.dst);
                }
                OP_COPY => {
                    if let Some(&c) = const_ints.get(&inst.src1) {
                        const_ints.insert(inst.dst, c);
                    } else {
                        const_ints.remove(&inst.dst);
                    }
                    if let Some(&d) = derived.get(&inst.src1) {
                        derived.insert(inst.dst, d);
                    } else {
                        derived.remove(&inst.dst);
                    }
                }
                OP_CONST_BINOP => {
                    const_ints.remove(&inst.dst);
                    let d1 = derived.get(&inst.src1).copied();
                    let d2 = derived.get(&inst.src2).copied();
                    let c1 = const_ints.get(&inst.src1).copied();
                    let c2 = const_ints.get(&inst.src2).copied();
                    let next = match inst.aux {
                        BIN_EQ => match (d1, c2, d2, c1) {
                            (Some((neg, mode)), Some(0), _, _)
                            | (_, _, Some((neg, mode)), Some(0)) => {
                                Some((!neg, flip_branch_mode(mode)))
                            }
                            (Some((neg, mode)), Some(1), _, _)
                            | (_, _, Some((neg, mode)), Some(1)) => Some((neg, mode)),
                            _ => None,
                        },
                        BIN_NE => match (d1, c2, d2, c1) {
                            (Some((neg, mode)), Some(0), _, _)
                            | (_, _, Some((neg, mode)), Some(0)) => Some((neg, mode)),
                            (Some((neg, mode)), Some(1), _, _)
                            | (_, _, Some((neg, mode)), Some(1)) => {
                                Some((!neg, flip_branch_mode(mode)))
                            }
                            _ => None,
                        },
                        BIN_AND => match (d1, d2) {
                            (Some((neg, mode)), None) | (None, Some((neg, mode))) => match mode {
                                BranchMode::Both | BranchMode::TrueOnly => {
                                    Some((neg, BranchMode::TrueOnly))
                                }
                                BranchMode::FalseOnly => None,
                            },
                            _ => None,
                        },
                        BIN_OR => match (d1, d2) {
                            (Some((neg, mode)), None) | (None, Some((neg, mode))) => match mode {
                                BranchMode::Both | BranchMode::FalseOnly => {
                                    Some((neg, BranchMode::FalseOnly))
                                }
                                BranchMode::TrueOnly => None,
                            },
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(nd) = next {
                        derived.insert(inst.dst, nd);
                    } else {
                        derived.remove(&inst.dst);
                    }
                }
                OP_BRANCH_CONST => {
                    if let Some(&(negated, mode)) = derived.get(&inst.src1) {
                        let branch_span = func
                            .inst_spans
                            .get(idx)
                            .copied()
                            .unwrap_or((cs.start_byte, cs.end_byte));
                        return Some(GatedBranch {
                            cond_blk: cur_blk,
                            branch_inst_idx: idx,
                            branch_span,
                            negated,
                            mode,
                        });
                    }
                    return None;
                }
                OP_CALL_SUMMARY | OP_SOURCE => {
                    derived.remove(&inst.dst);
                    const_ints.remove(&inst.dst);
                }
                _ => {}
            }
        }
        if b.succ_true != MAPLE_NO_BLOCK && b.succ_false == MAPLE_NO_BLOCK {
            cur_blk = b.succ_true as usize;
        } else {
            break;
        }
    }

    None
}

fn collect_arg_copy_origins(
    func: &LoweredFunction,
    blk_idx: usize,
    cs_inst_idx: usize,
    arg_var: u16,
) -> Vec<u16> {
    let mut out = vec![arg_var];
    let Some(blk) = func.blocks.get(blk_idx) else {
        return out;
    };
    let s = blk.inst_start as usize;
    let blk_end = s
        .saturating_add(blk.inst_len as usize)
        .min(func.insts.len());
    // Scan backwards ONLY up to `cs_inst_idx` (never reading post-call copies/reassignments!).
    let e = cs_inst_idx.min(blk_end).max(s);
    let mut cur = arg_var;
    for inst in func.insts[s..e].iter().rev() {
        if inst.dst == cur {
            if inst.op == OP_COPY {
                if !out.contains(&inst.src1) {
                    out.push(inst.src1);
                }
                cur = inst.src1;
            } else if matches!(
                inst.op,
                OP_KILL
                    | OP_MERGE
                    | OP_SOURCE
                    | OP_CALL_SUMMARY
                    | OP_LOAD_KEY
                    | OP_CONST_BINOP
                    | OP_SANITIZE
                    | OP_CHARSET_INTERSECT
            ) {
                break;
            }
        }
    }
    out
}

fn is_var_reassigned_between(
    func: &LoweredFunction,
    start_blk: usize,
    start_inst_idx: usize,
    end_blk: usize,
    end_inst_idx: usize,
    var_id: u16,
) -> bool {
    let mut cur_blk = start_blk;
    for hop in 0..2 {
        let Some(&b) = func.blocks.get(cur_blk) else {
            break;
        };
        let b_start = b.inst_start as usize;
        let b_end = b_start
            .saturating_add(b.inst_len as usize)
            .min(func.insts.len());
        let s = if hop == 0 {
            start_inst_idx.saturating_add(1).max(b_start)
        } else {
            b_start
        };
        let e = if cur_blk == end_blk {
            end_inst_idx.min(b_end)
        } else {
            b_end
        };
        if s < e {
            for inst in &func.insts[s..e] {
                if inst.dst == var_id
                    && matches!(
                        inst.op,
                        OP_KILL
                            | OP_COPY
                            | OP_MERGE
                            | OP_SOURCE
                            | OP_CALL_SUMMARY
                            | OP_LOAD_KEY
                            | OP_CONST_BINOP
                            | OP_SANITIZE
                            | OP_CHARSET_INTERSECT
                    )
                {
                    return true;
                }
            }
        }
        if cur_blk == end_blk {
            break;
        }
        if b.succ_true != MAPLE_NO_BLOCK && b.succ_false == MAPLE_NO_BLOCK {
            cur_blk = b.succ_true as usize;
        } else {
            break;
        }
    }
    false
}

fn intern_charset_mask_in_func(func: &mut LoweredFunction, cs: MapleCharSet128) -> u64 {
    if let Some(idx) = func.charset_masks.iter().position(|&m| m == cs) {
        return idx as u64;
    }
    let idx = func.charset_masks.len() as u64;
    func.charset_masks.push(cs);
    idx
}

fn push_edge_trampoline(
    func: &mut LoweredFunction,
    cond_blk: usize,
    is_true_edge: bool,
    guards: Vec<MapleInst>,
    span: (u32, u32),
) {
    if guards.is_empty() {
        return;
    }
    let orig_target = if is_true_edge {
        func.blocks[cond_blk].succ_true
    } else {
        func.blocks[cond_blk].succ_false
    };
    if orig_target == MAPLE_NO_BLOCK {
        return;
    }
    let inst_start = func.insts.len() as u32;
    let inst_len = guards.len() as u32;
    for inst in guards {
        func.insts.push(inst);
        func.inst_spans.push(span);
    }
    let tramp_id = func.blocks.len() as u32;
    func.blocks.push(MapleBlock {
        inst_start,
        inst_len,
        succ_true: orig_target,
        succ_false: MAPLE_NO_BLOCK,
    });
    if is_true_edge {
        func.blocks[cond_blk].succ_true = tramp_id;
    } else {
        func.blocks[cond_blk].succ_false = tramp_id;
    }
}

fn apply_bool_validators_to_caller(
    func: &mut LoweredFunction,
    summaries: &[BoolValidatorSummary],
    linked: &LinkedWorkspace,
) {
    struct PendingEdgePatch {
        cond_blk: usize,
        branch_span: (u32, u32),
        override_catalog_vars: Vec<u16>,
        true_edge_guards: Vec<(u16, MapleCharSet128, u64)>,
        false_edge_guards: Vec<(u16, MapleCharSet128, u64)>,
    }

    let mut patches: Vec<PendingEdgePatch> = Vec::new();
    for cs in &func.call_sites {
        // Soundness (3G): NEVER apply workspace boolean-validator summaries on Layer 4 RTA /
        // open-world CHA / unqualified fallback calls — require exact closed-world resolution!
        if !linked
            .exact_closed_world_calls
            .contains(&(func.func_id, cs.inst_idx))
        {
            continue;
        }
        let Some(joined_params) = join_target_summaries(&cs.resolved_targets, summaries) else {
            continue;
        };
        let Some(gb) = find_gated_branch(func, cs) else {
            continue;
        };

        // Override any generic `catalog.rs` name-based validator guess emitted by `lower.rs`
        // for this exact branch condition whenever the callee has an exact closed-world body.
        let mut override_catalog_vars = Vec::new();
        if gb.mode == BranchMode::Both {
            for &av in &cs.arg_vars {
                for v in
                    collect_arg_copy_origins(func, cs.block_idx as usize, cs.inst_idx as usize, av)
                {
                    if !override_catalog_vars.contains(&v) {
                        override_catalog_vars.push(v);
                    }
                }
            }
        }

        let mut true_edge_guards = Vec::new();
        let mut false_edge_guards = Vec::new();

        for (p_idx, fact) in joined_params.iter().enumerate() {
            if !fact.is_nontrivial() {
                continue;
            }
            let Some(&arg_var) = cs.arg_vars.get(p_idx) else {
                continue;
            };
            // Soundness (3F): Stop copy-origin walk at `cs.inst_idx` AND drop any variable
            // reassigned between `cs.inst_idx` and `OP_BRANCH_CONST`!
            let target_vars: Vec<u16> = collect_arg_copy_origins(
                func,
                cs.block_idx as usize,
                cs.inst_idx as usize,
                arg_var,
            )
            .into_iter()
            .filter(|&v| {
                !is_var_reassigned_between(
                    func,
                    cs.block_idx as usize,
                    cs.inst_idx as usize,
                    gb.cond_blk,
                    gb.branch_inst_idx,
                    v,
                )
            })
            .collect();
            if target_vars.is_empty() {
                continue;
            }

            // Validator-TRUE outcome:
            if fact.charset_on_true != MapleCharSet128::ALL || fact.clear_haz_on_true != 0 {
                if !gb.negated && gb.mode != BranchMode::FalseOnly {
                    for &tv in &target_vars {
                        true_edge_guards.push((tv, fact.charset_on_true, fact.clear_haz_on_true));
                    }
                } else if gb.negated && gb.mode != BranchMode::TrueOnly {
                    for &tv in &target_vars {
                        false_edge_guards.push((tv, fact.charset_on_true, fact.clear_haz_on_true));
                    }
                }
            }
            // Validator-FALSE outcome:
            if fact.charset_on_false != MapleCharSet128::ALL || fact.clear_haz_on_false != 0 {
                if !gb.negated && gb.mode != BranchMode::TrueOnly {
                    for &tv in &target_vars {
                        false_edge_guards.push((
                            tv,
                            fact.charset_on_false,
                            fact.clear_haz_on_false,
                        ));
                    }
                } else if gb.negated && gb.mode != BranchMode::FalseOnly {
                    for &tv in &target_vars {
                        true_edge_guards.push((tv, fact.charset_on_false, fact.clear_haz_on_false));
                    }
                }
            }
        }

        if !override_catalog_vars.is_empty()
            || !true_edge_guards.is_empty()
            || !false_edge_guards.is_empty()
        {
            patches.push(PendingEdgePatch {
                cond_blk: gb.cond_blk,
                branch_span: gb.branch_span,
                override_catalog_vars,
                true_edge_guards,
                false_edge_guards,
            });
        }
    }

    for patch in patches {
        // 1. Neutralize any speculative generic `catalog.rs` guard on `succ_true` / `succ_false`.
        if !patch.override_catalog_vars.is_empty() {
            let succs = [
                func.blocks[patch.cond_blk].succ_true,
                func.blocks[patch.cond_blk].succ_false,
            ];
            for succ in succs {
                if succ == MAPLE_NO_BLOCK {
                    continue;
                }
                let Some(sb) = func.blocks.get(succ as usize).copied() else {
                    continue;
                };
                let s = sb.inst_start as usize;
                let e = s.saturating_add(sb.inst_len as usize).min(func.insts.len());
                for idx in s..e {
                    let inst = func.insts[idx];
                    if matches!(inst.op, OP_GUARD_SANITIZE | OP_CHARSET_GUARD)
                        && func.inst_spans.get(idx).copied() == Some(patch.branch_span)
                        && (patch.override_catalog_vars.contains(&inst.src1)
                            || (inst.op == OP_GUARD_SANITIZE
                                && patch.override_catalog_vars.contains(&inst.dst))
                            || (inst.op == OP_CHARSET_GUARD
                                && inst.aux != 0
                                && patch.override_catalog_vars.contains(&inst.dst)))
                    {
                        func.insts[idx] = MapleInst {
                            op: OP_NOP,
                            aux: 0,
                            dst: 0,
                            src1: 0,
                            src2: 0,
                            imm: 0,
                        };
                    }
                }
            }
        }

        // 2. Build and attach exact proven edge guards via critical-edge trampoline blocks.
        let build_guard_insts =
            |func: &mut LoweredFunction, items: &[(u16, MapleCharSet128, u64)]| -> Vec<MapleInst> {
                let mut out = Vec::new();
                for &(var_id, cs, explicit_haz) in items {
                    let mut clear_mask = explicit_haz;
                    if cs != MapleCharSet128::ALL && !cs.is_empty() {
                        clear_mask |= hazards_cleared_by_charset(cs);
                        let mask_idx = intern_charset_mask_in_func(func, cs);
                        out.push(MapleInst {
                            op: OP_CHARSET_GUARD,
                            aux: 0,
                            dst: 0,
                            src1: var_id,
                            src2: 0,
                            imm: mask_idx,
                        });
                    }
                    if clear_mask != 0 {
                        out.push(MapleInst {
                            op: OP_GUARD_SANITIZE,
                            aux: 0,
                            dst: var_id,
                            src1: var_id,
                            src2: 0,
                            imm: clear_mask,
                        });
                    }
                }
                out
            };

        let true_insts = build_guard_insts(func, &patch.true_edge_guards);
        let false_insts = build_guard_insts(func, &patch.false_edge_guards);
        push_edge_trampoline(func, patch.cond_blk, true, true_insts, patch.branch_span);
        push_edge_trampoline(func, patch.cond_blk, false, false_insts, patch.branch_span);
    }
}

#[derive(Clone)]
struct ValidatorBlockState {
    param_cs: [MapleCharSet128; MAPLE_MAX_PARAMS],
    param_haz: [u64; MAPLE_MAX_PARAMS],
    var_to_param: HashMap<u16, usize>,
    const_int: HashMap<u16, i64>,
    call_polarity: HashMap<u16, (usize, bool)>,
}

impl ValidatorBlockState {
    fn entry(func: &LoweredFunction, n_params: usize) -> Self {
        let mut var_to_param = HashMap::new();
        for p in 0..n_params {
            if let Some(&pv) = func.param_vars.get(p) {
                var_to_param.insert(pv, p);
            }
        }
        Self {
            param_cs: [MapleCharSet128::ALL; MAPLE_MAX_PARAMS],
            param_haz: [0u64; MAPLE_MAX_PARAMS],
            var_to_param,
            const_int: HashMap::new(),
            call_polarity: HashMap::new(),
        }
    }

    /// Joins `other` into `self` (union charsets, intersect cleared hazards). Returns `true` if changed.
    fn join_from(&mut self, other: &Self, n_params: usize) -> bool {
        let mut changed = false;
        for p in 0..n_params {
            let new_cs = self.param_cs[p].union(other.param_cs[p]);
            if new_cs != self.param_cs[p] {
                self.param_cs[p] = new_cs;
                changed = true;
            }
            let new_haz = self.param_haz[p] & other.param_haz[p];
            if new_haz != self.param_haz[p] {
                self.param_haz[p] = new_haz;
                changed = true;
            }
        }
        let orig_vlen = self.var_to_param.len();
        self.var_to_param
            .retain(|k, v| other.var_to_param.get(k) == Some(v));
        if self.var_to_param.len() != orig_vlen {
            changed = true;
        }
        let orig_clen = self.const_int.len();
        self.const_int
            .retain(|k, v| other.const_int.get(k) == Some(v));
        if self.const_int.len() != orig_clen {
            changed = true;
        }
        let orig_plen = self.call_polarity.len();
        self.call_polarity
            .retain(|k, v| other.call_polarity.get(k) == Some(v));
        if self.call_polarity.len() != orig_plen {
            changed = true;
        }
        changed
    }
}

fn strip_comments_for_analysis(src: &str, lang: &str) -> String {
    let bytes = src.as_bytes();
    let allow_slash_comments = lang != "python";
    let allow_hash_comments = matches!(
        lang,
        "python" | "php" | "php_only" | "ruby" | "bash" | "yaml" | "toml"
    );
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0usize;
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    while i < bytes.len() {
        let b = bytes[i];
        if let Some(q) = in_str {
            out.push(b);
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
        if matches!(b, b'\'' | b'"' | b'`') {
            in_str = Some(b);
            out.push(b);
            i += 1;
            continue;
        }
        if allow_slash_comments && b == b'/' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'/' {
                out.push(b' ');
                i += 2;
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            if bytes[i + 1] == b'*' {
                out.push(b' ');
                i += 2;
                while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                    if bytes[i] == b'\n' {
                        out.push(b'\n');
                    }
                    i += 1;
                }
                if i + 1 < bytes.len() {
                    i += 2;
                } else {
                    i = bytes.len();
                }
                continue;
            }
        }
        if allow_hash_comments && b == b'#' {
            out.push(b' ');
            i += 1;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        out.push(b);
        i += 1;
    }
    String::from_utf8(out).unwrap_or_default()
}

fn compute_cfg_dominators(func: &LoweredFunction) -> (Vec<u128>, u128) {
    let nblocks = func.blocks.len();
    if nblocks == 0 || nblocks > 128 {
        return (Vec::new(), 0);
    }
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); nblocks];
    let mut reachable = 1u128;
    let mut stack = vec![0usize];
    while let Some(b) = stack.pop() {
        let blk = func.blocks[b];
        for succ in [blk.succ_true, blk.succ_false] {
            if succ != MAPLE_NO_BLOCK {
                let s = succ as usize;
                if s < nblocks {
                    if !preds[s].contains(&b) {
                        preds[s].push(b);
                    }
                    if (reachable & (1u128 << s)) == 0 {
                        reachable |= 1u128 << s;
                        stack.push(s);
                    }
                }
            }
        }
    }

    let mut dom = vec![0u128; nblocks];
    dom[0] = 1u128;
    for (b, d) in dom.iter_mut().enumerate().skip(1) {
        if (reachable & (1u128 << b)) != 0 {
            *d = reachable;
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for b in 1..nblocks {
            if (reachable & (1u128 << b)) == 0 {
                continue;
            }
            let mut acc = reachable;
            let mut has_pred = false;
            for &p in &preds[b] {
                if (reachable & (1u128 << p)) != 0 {
                    acc &= dom[p];
                    has_pred = true;
                }
            }
            let new_d = if has_pred {
                acc | (1u128 << b)
            } else {
                1u128 << b
            };
            if new_d != dom[b] {
                dom[b] = new_d;
                changed = true;
            }
        }
    }

    (dom, reachable)
}

/// Identifies the unique natural CFG loop exit edge `(hdr_blk, exit_blk)` corresponding to a
/// parsed universal character-validation loop spanning `[loop_start_abs, loop_end_abs]`.
/// Returns `None` if CFG structure does not confirm a clean natural loop with a single exit
/// edge from the dominating header `hdr_blk` (e.g., unstructured jumps / `break` edges).
fn find_natural_loop_exit_edge(
    func: &LoweredFunction,
    dom: &[u128],
    reachable: u128,
    loop_start_abs: u32,
    loop_end_abs: u32,
) -> Option<(usize, usize)> {
    let nblocks = func.blocks.len();
    if nblocks == 0 || nblocks > 128 || dom.len() != nblocks {
        return None;
    }

    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); nblocks];
    let mut back_edges_by_hdr: HashMap<usize, Vec<usize>> = HashMap::new();
    for (b, blk) in func.blocks.iter().enumerate() {
        if (reachable & (1u128 << b)) == 0 {
            continue;
        }
        for succ in [blk.succ_true, blk.succ_false] {
            if succ != MAPLE_NO_BLOCK {
                let s = succ as usize;
                if s < nblocks && (reachable & (1u128 << s)) != 0 {
                    preds[s].push(b);
                    if (dom[b] & (1u128 << s)) != 0 {
                        back_edges_by_hdr.entry(s).or_default().push(b);
                    }
                }
            }
        }
    }

    let fn_span = (func.start_byte, func.end_byte);
    for (hdr, tails) in back_edges_by_hdr {
        // Compute natural loop node set by backward walk from `tails` to `hdr`.
        let mut loop_nodes = 1u128 << hdr;
        let mut work = Vec::new();
        for tail in tails {
            if (loop_nodes & (1u128 << tail)) == 0 {
                loop_nodes |= 1u128 << tail;
                work.push(tail);
            }
        }
        while let Some(cur) = work.pop() {
            for &p in &preds[cur] {
                if (loop_nodes & (1u128 << p)) == 0 {
                    loop_nodes |= 1u128 << p;
                    work.push(p);
                }
            }
        }

        // Verify that this natural loop lies inside `[loop_start_abs, loop_end_abs]`.
        let mut saw_in_range = false;
        let mut all_in_range = true;
        for b in 0..nblocks {
            if (loop_nodes & (1u128 << b)) == 0 {
                continue;
            }
            let blk = func.blocks[b];
            let s = blk.inst_start as usize;
            let e = s
                .saturating_add(blk.inst_len as usize)
                .min(func.insts.len());
            for idx in s..e {
                let Some(&sp) = func.inst_spans.get(idx) else {
                    continue;
                };
                if sp == (0, 0) || sp == fn_span {
                    continue;
                }
                if sp.0 >= loop_start_abs && sp.1 <= loop_end_abs {
                    saw_in_range = true;
                } else {
                    all_in_range = false;
                    break;
                }
            }
            if !all_in_range {
                break;
            }
        }
        if !saw_in_range || !all_in_range {
            continue;
        }

        // Identify the unique exit edge from `hdr` to a block outside `loop_nodes`.
        let hblk = func.blocks[hdr];
        let mut exit_cand = None;
        let mut has_body_entry = false;
        for succ in [hblk.succ_true, hblk.succ_false] {
            if succ == MAPLE_NO_BLOCK {
                continue;
            }
            let s = succ as usize;
            if s >= nblocks {
                continue;
            }
            if (loop_nodes & (1u128 << s)) != 0 {
                has_body_entry = true;
            } else if exit_cand.is_none() {
                exit_cand = Some(s);
            } else {
                // Header exits to two distinct non-loop blocks: reject as ambiguous.
                exit_cand = None;
                break;
            }
        }
        let Some(exit_blk) = exit_cand else {
            continue;
        };
        if !has_body_entry {
            continue;
        }

        // Belt-and-suspenders CFG check against `break`: no interior block `b != hdr` in
        // `loop_nodes` may jump directly to `exit_blk`!
        let mut has_interior_break = false;
        for (b, &blk) in func.blocks.iter().enumerate().take(nblocks) {
            if b == hdr || (loop_nodes & (1u128 << b)) == 0 {
                continue;
            }
            if blk.succ_true == exit_blk as u32 || blk.succ_false == exit_blk as u32 {
                has_interior_break = true;
                break;
            }
        }
        if has_interior_break {
            continue;
        }

        return Some((hdr, exit_blk));
    }

    None
}

fn summarize_bool_validator(
    func: &LoweredFunction,
    lang: &str,
    full_src: &str,
    summaries: &[BoolValidatorSummary],
    linked: &LinkedWorkspace,
) -> BoolValidatorSummary {
    let n_params = (func.num_params as usize)
        .min(MAPLE_MAX_PARAMS)
        .min(func.param_vars.len())
        .min(func.param_names.len());
    if n_params == 0 || func.blocks.len() > 128 {
        return BoolValidatorSummary {
            has_concrete_body: true,
            params: vec![ParamPredicateFact::unconstrained(); n_params],
        };
    }

    // Soundness (3E): Detect if ANY formal parameter is locally reassigned anywhere inside
    // the callee body. Because arguments are passed by value, reassigning `s = "123"` or
    // `s = sanitize(s)` inside a validator proves NOTHING about the caller's original variable!
    let fn_span = (func.start_byte, func.end_byte);
    let mut param_reassigned = [false; MAPLE_MAX_PARAMS];
    for (idx, inst) in func.insts.iter().enumerate() {
        let is_param_prologue_source = inst.op == OP_SOURCE
            && (inst.imm & maple_abi::PARAM_TAG_MASK) != 0
            && func.inst_spans.get(idx).copied() == Some(fn_span);
        if is_param_prologue_source {
            continue;
        }
        if matches!(
            inst.op,
            OP_KILL
                | OP_COPY
                | OP_MERGE
                | OP_SOURCE
                | OP_CALL_SUMMARY
                | OP_LOAD_KEY
                | OP_CONST_BINOP
                | OP_SANITIZE
                | OP_CHARSET_INTERSECT
        ) {
            for (p, &pv) in func.param_vars.iter().take(n_params).enumerate() {
                if inst.dst == pv {
                    param_reassigned[p] = true;
                }
            }
        }
    }

    let fn_src = slice_span_usize(full_src, func.start_byte as usize, func.end_byte as usize);
    let clean_fn_src = strip_comments_for_analysis(fn_src, lang);
    // Soundness (3B): Unstructured `goto` edges are not wired in `func.blocks`; reject CFG
    // narrowing entirely if the function contains a `goto` statement!
    if contains_ident_token(&clean_fn_src, "goto") {
        return BoolValidatorSummary {
            has_concrete_body: true,
            params: vec![ParamPredicateFact::unconstrained(); n_params],
        };
    }

    let param_names = &func.param_names[..n_params];
    let (dom, reachable) = compute_cfg_dominators(func);

    // Pre-analyze universal character-checking loops (strictly validating init=0, full bound,
    // unit step, zero break/continue/nested-if) and bind EXCLUSIVELY to the CFG natural-loop
    // exit edge `(hdr -> exit_blk)` (NEVER byte-offset `span.0 >= loop_end`!).
    let loop_exit_guard: Option<(usize, usize, usize, MapleCharSet128)> =
        extract_universal_char_loop_validator(fn_src, func.start_byte, lang, param_names).and_then(
            |(lp, lcs, loop_start_abs, loop_end_abs)| {
                if param_reassigned[lp] {
                    return None;
                }
                let (hdr, exit_blk) = find_natural_loop_exit_edge(
                    func,
                    &dom,
                    reachable,
                    loop_start_abs,
                    loop_end_abs,
                )?;
                Some((hdr, exit_blk, lp, lcs))
            },
        );

    // Map `inst_idx -> cs_idx` ONLY for exact closed-world calls (Soundness 3G).
    let mut call_at_inst: HashMap<u32, usize> = HashMap::with_capacity(func.call_sites.len());
    for (cs_idx, cs) in func.call_sites.iter().enumerate() {
        if linked
            .exact_closed_world_calls
            .contains(&(func.func_id, cs.inst_idx))
        {
            call_at_inst.insert(cs.inst_idx, cs_idx);
        }
    }

    let nblocks = func.blocks.len();
    let mut in_states: Vec<Option<ValidatorBlockState>> = vec![None; nblocks];
    let mut entry_state = ValidatorBlockState::entry(func, n_params);
    for (p, &reassigned) in param_reassigned.iter().take(n_params).enumerate() {
        if reassigned && let Some(&pv) = func.param_vars.get(p) {
            entry_state.var_to_param.remove(&pv);
        }
    }
    in_states[0] = Some(entry_state);

    let mut worklist: Vec<usize> = vec![0];
    let max_iters = nblocks.saturating_mul(8).max(16);
    let mut iters = 0usize;

    let mut saw_true_exit = false;
    let mut saw_false_exit = false;
    let mut true_cs = [MapleCharSet128::EMPTY; MAPLE_MAX_PARAMS];
    let mut true_haz = [!0u64; MAPLE_MAX_PARAMS];
    let mut false_cs = [MapleCharSet128::EMPTY; MAPLE_MAX_PARAMS];
    let mut false_haz = [!0u64; MAPLE_MAX_PARAMS];

    let mut record_true = |cs: &[MapleCharSet128; MAPLE_MAX_PARAMS],
                           haz: &[u64; MAPLE_MAX_PARAMS]| {
        saw_true_exit = true;
        for p in 0..n_params {
            true_cs[p] = true_cs[p].union(cs[p]);
            true_haz[p] &= haz[p];
        }
    };
    let mut record_false = |cs: &[MapleCharSet128; MAPLE_MAX_PARAMS],
                            haz: &[u64; MAPLE_MAX_PARAMS]| {
        saw_false_exit = true;
        for p in 0..n_params {
            false_cs[p] = false_cs[p].union(cs[p]);
            false_haz[p] &= haz[p];
        }
    };

    while let Some(b_idx) = worklist.pop() {
        iters += 1;
        if iters > max_iters {
            // Budget exceeded: stay strictly conservative (no narrowing).
            return BoolValidatorSummary {
                has_concrete_body: true,
                params: vec![ParamPredicateFact::unconstrained(); n_params],
            };
        }
        let Some(mut st) = in_states[b_idx].clone() else {
            continue;
        };
        let blk = func.blocks[b_idx];
        let s = blk.inst_start as usize;
        let e = s
            .saturating_add(blk.inst_len as usize)
            .min(func.insts.len());

        let mut terminated_by_return = false;
        let mut branch_cond_var: Option<u16> = None;

        for (idx, inst) in func.insts.iter().enumerate().take(e).skip(s) {
            let span = func
                .inst_spans
                .get(idx)
                .copied()
                .unwrap_or((func.start_byte, func.end_byte));

            match inst.op {
                OP_KILL => {
                    if const_tag(inst.imm as i64) == CONST_INT {
                        st.const_int
                            .insert(inst.dst, unpack_const_int(inst.imm as i64));
                    } else {
                        st.const_int.remove(&inst.dst);
                    }
                    st.var_to_param.remove(&inst.dst);
                    st.call_polarity.remove(&inst.dst);
                }
                OP_COPY => {
                    if let Some(&c) = st.const_int.get(&inst.src1) {
                        st.const_int.insert(inst.dst, c);
                    } else {
                        st.const_int.remove(&inst.dst);
                    }
                    if let Some(&p) = st.var_to_param.get(&inst.src1) {
                        st.var_to_param.insert(inst.dst, p);
                    } else {
                        st.var_to_param.remove(&inst.dst);
                    }
                    if let Some(&cp) = st.call_polarity.get(&inst.src1) {
                        st.call_polarity.insert(inst.dst, cp);
                    } else {
                        st.call_polarity.remove(&inst.dst);
                    }
                }
                OP_CONST_BINOP => {
                    st.var_to_param.remove(&inst.dst);
                    let c1 = st.const_int.get(&inst.src1).copied();
                    let c2 = st.const_int.get(&inst.src2).copied();
                    let folded = match (inst.aux, c1, c2) {
                        (BIN_EQ, Some(a), Some(b)) => Some(i64::from(a == b)),
                        (BIN_NE, Some(a), Some(b)) => Some(i64::from(a != b)),
                        (BIN_AND, Some(a), Some(b)) => Some(i64::from(a != 0 && b != 0)),
                        (BIN_OR, Some(a), Some(b)) => Some(i64::from(a != 0 || b != 0)),
                        _ => None,
                    };
                    if let Some(v) = folded {
                        st.const_int.insert(inst.dst, v);
                    } else {
                        st.const_int.remove(&inst.dst);
                    }
                    let cp1 = st.call_polarity.get(&inst.src1).copied();
                    let cp2 = st.call_polarity.get(&inst.src2).copied();
                    let next_cp = match inst.aux {
                        BIN_EQ => match (cp1, c2, cp2, c1) {
                            (Some((cidx, neg)), Some(0), _, _)
                            | (_, _, Some((cidx, neg)), Some(0)) => Some((cidx, !neg)),
                            (Some((cidx, neg)), Some(1), _, _)
                            | (_, _, Some((cidx, neg)), Some(1)) => Some((cidx, neg)),
                            _ => None,
                        },
                        BIN_NE => match (cp1, c2, cp2, c1) {
                            (Some((cidx, neg)), Some(0), _, _)
                            | (_, _, Some((cidx, neg)), Some(0)) => Some((cidx, neg)),
                            (Some((cidx, neg)), Some(1), _, _)
                            | (_, _, Some((cidx, neg)), Some(1)) => Some((cidx, !neg)),
                            _ => None,
                        },
                        _ => None,
                    };
                    if let Some(ncp) = next_cp {
                        st.call_polarity.insert(inst.dst, ncp);
                    } else {
                        st.call_polarity.remove(&inst.dst);
                    }
                }
                OP_CHARSET_GUARD => {
                    // Soundness (3B): In C/C++, skip `lower.rs`'s whole-loop heuristic guard so
                    // ONLY our strictly verified `loop_exit_guard` (checking init=0, full bound,
                    // unit step, zero break/continue/nested-if, and CFG dominance) narrows loops!
                    let is_c_loop_guard = matches!(lang, "c" | "cpp") && {
                        let txt = slice_span_usize(full_src, span.0 as usize, span.1 as usize)
                            .trim_start();
                        txt.starts_with("for") || txt.starts_with("while")
                    };
                    if !is_c_loop_guard
                        && let Some(&mask) = func.charset_masks.get(inst.imm as usize)
                    {
                        for v in [Some(inst.src1), (inst.aux != 0).then_some(inst.dst)]
                            .into_iter()
                            .flatten()
                        {
                            if let Some(&p) = st.var_to_param.get(&v)
                                && !param_reassigned[p]
                            {
                                st.param_cs[p] = st.param_cs[p].intersect(mask);
                                st.param_haz[p] |= hazards_cleared_by_charset(st.param_cs[p]);
                            }
                        }
                    }
                }
                OP_GUARD_SANITIZE => {
                    let is_c_loop_guard = matches!(lang, "c" | "cpp") && {
                        let txt = slice_span_usize(full_src, span.0 as usize, span.1 as usize)
                            .trim_start();
                        txt.starts_with("for") || txt.starts_with("while")
                    };
                    if !is_c_loop_guard
                        && let Some(&p) = st.var_to_param.get(&inst.dst)
                        && !param_reassigned[p]
                    {
                        st.param_haz[p] |= inst.imm;
                    }
                }
                OP_CALL_SUMMARY => {
                    st.const_int.remove(&inst.dst);
                    st.var_to_param.remove(&inst.dst);
                    if let Some(&cs_idx) = call_at_inst.get(&(idx as u32)) {
                        st.call_polarity.insert(inst.dst, (cs_idx, false));
                    } else {
                        st.call_polarity.remove(&inst.dst);
                    }
                }
                OP_BRANCH_CONST => {
                    branch_cond_var = Some(inst.src1);
                }
                OP_RETURN => {
                    terminated_by_return = true;
                    let ret_var = inst.src1;
                    let ret_slice = slice_span_usize(full_src, span.0 as usize, span.1 as usize);

                    // 1. Known constant boolean return (`return true/1` vs `return false/0`)
                    let const_bool = st
                        .const_int
                        .get(&ret_var)
                        .copied()
                        .map(|v| v != 0)
                        .or_else(|| parse_literal_bool_return(ret_slice));
                    if let Some(bval) = const_bool {
                        if bval {
                            record_true(&st.param_cs, &st.param_haz);
                        } else {
                            record_false(&st.param_cs, &st.param_haz);
                        }
                        break;
                    }

                    // 2. Direct return of an already-summarized exact closed-world validator
                    if let Some(&(cs_idx, neg)) = st.call_polarity.get(&ret_var)
                        && let Some(cs) = func.call_sites.get(cs_idx)
                        && let Some(callee_params) =
                            join_target_summaries(&cs.resolved_targets, summaries)
                    {
                        let mut t_cs = st.param_cs;
                        let mut t_haz = st.param_haz;
                        let mut f_cs = st.param_cs;
                        let mut f_haz = st.param_haz;
                        for (cp_idx, cfact) in callee_params.iter().enumerate() {
                            if let Some(&av) = cs.arg_vars.get(cp_idx)
                                && let Some(&caller_p) = st.var_to_param.get(&av)
                                && !param_reassigned[caller_p]
                            {
                                let (on_t_cs, on_t_haz, on_f_cs, on_f_haz) = if !neg {
                                    (
                                        cfact.charset_on_true,
                                        cfact.clear_haz_on_true,
                                        cfact.charset_on_false,
                                        cfact.clear_haz_on_false,
                                    )
                                } else {
                                    (
                                        cfact.charset_on_false,
                                        cfact.clear_haz_on_false,
                                        cfact.charset_on_true,
                                        cfact.clear_haz_on_true,
                                    )
                                };
                                t_cs[caller_p] = t_cs[caller_p].intersect(on_t_cs);
                                t_haz[caller_p] |=
                                    on_t_haz | hazards_cleared_by_charset(t_cs[caller_p]);
                                f_cs[caller_p] = f_cs[caller_p].intersect(on_f_cs);
                                f_haz[caller_p] |=
                                    on_f_haz | hazards_cleared_by_charset(f_cs[caller_p]);
                            }
                        }
                        record_true(&t_cs, &t_haz);
                        record_false(&f_cs, &f_haz);
                        break;
                    }

                    // 3. Single-expression boolean regex, universal comprehension, or
                    //    canonicalized path-containment return expression
                    if let Some((p_idx, fact)) =
                        analyze_single_expr_bool_return(&clean_fn_src, ret_slice, lang, param_names)
                        && !param_reassigned[p_idx]
                    {
                        let mut t_cs = st.param_cs;
                        let mut t_haz = st.param_haz;
                        let mut f_cs = st.param_cs;
                        let mut f_haz = st.param_haz;
                        t_cs[p_idx] = t_cs[p_idx].intersect(fact.charset_on_true);
                        t_haz[p_idx] |=
                            fact.clear_haz_on_true | hazards_cleared_by_charset(t_cs[p_idx]);
                        f_cs[p_idx] = f_cs[p_idx].intersect(fact.charset_on_false);
                        f_haz[p_idx] |=
                            fact.clear_haz_on_false | hazards_cleared_by_charset(f_cs[p_idx]);
                        record_true(&t_cs, &t_haz);
                        record_false(&f_cs, &f_haz);
                        break;
                    }

                    // 4. Unconstrained dynamic return expression: could return EITHER true or false!
                    record_true(&st.param_cs, &st.param_haz);
                    record_false(&st.param_cs, &st.param_haz);
                    break;
                }
                _ => {}
            }
        }

        if terminated_by_return || func.noreturn_blocks.contains(&(b_idx as u16)) {
            continue;
        }
        if blk.succ_true == MAPLE_NO_BLOCK && blk.succ_false == MAPLE_NO_BLOCK {
            // Implicit fallthrough exit (returns falsy / undefined / None).
            record_false(&st.param_cs, &st.param_haz);
            continue;
        }

        // Propagate to successors, applying constant branch folding and any summarized exact
        // closed-world callee validator gating `branch_cond_var`.
        let mut true_st = st.clone();
        let mut false_st = st;
        let mut take_true = blk.succ_true != MAPLE_NO_BLOCK;
        let mut take_false = blk.succ_false != MAPLE_NO_BLOCK;

        if let Some(cvar) = branch_cond_var {
            if let Some(&cval) = true_st.const_int.get(&cvar) {
                take_true = take_true && cval != 0;
                take_false = take_false && cval == 0;
            } else if let Some(&(cs_idx, neg)) = true_st.call_polarity.get(&cvar)
                && let Some(cs) = func.call_sites.get(cs_idx)
                && let Some(callee_params) = join_target_summaries(&cs.resolved_targets, summaries)
            {
                for (cp_idx, cfact) in callee_params.iter().enumerate() {
                    if let Some(&av) = cs.arg_vars.get(cp_idx)
                        && let Some(&caller_p) = true_st.var_to_param.get(&av)
                        && !param_reassigned[caller_p]
                    {
                        let (t_edge_cs, t_edge_haz, f_edge_cs, f_edge_haz) = if !neg {
                            (
                                cfact.charset_on_true,
                                cfact.clear_haz_on_true,
                                cfact.charset_on_false,
                                cfact.clear_haz_on_false,
                            )
                        } else {
                            (
                                cfact.charset_on_false,
                                cfact.clear_haz_on_false,
                                cfact.charset_on_true,
                                cfact.clear_haz_on_true,
                            )
                        };
                        true_st.param_cs[caller_p] =
                            true_st.param_cs[caller_p].intersect(t_edge_cs);
                        true_st.param_haz[caller_p] |=
                            t_edge_haz | hazards_cleared_by_charset(true_st.param_cs[caller_p]);
                        false_st.param_cs[caller_p] =
                            false_st.param_cs[caller_p].intersect(f_edge_cs);
                        false_st.param_haz[caller_p] |=
                            f_edge_haz | hazards_cleared_by_charset(false_st.param_cs[caller_p]);
                    }
                }
            }
        }

        for (take, succ, mut edge_st) in [
            (take_true, blk.succ_true, true_st),
            (take_false, blk.succ_false, false_st),
        ] {
            if !take || succ == MAPLE_NO_BLOCK {
                continue;
            }
            let s_idx = succ as usize;
            if s_idx >= nblocks {
                continue;
            }
            // Soundness (3B): Apply universal character-loop charset EXCLUSIVELY on the exact
            // CFG natural-loop exit edge `(hdr -> exit_blk)`. Any path bypassing the loop skips
            // this edge and joins with `ALL`, automatically canceling narrowing!
            if let Some((hdr, exit_blk, lp, lcs)) = loop_exit_guard
                && b_idx == hdr
                && s_idx == exit_blk
            {
                edge_st.param_cs[lp] = edge_st.param_cs[lp].intersect(lcs);
                edge_st.param_haz[lp] |= hazards_cleared_by_charset(edge_st.param_cs[lp]);
            }
            match &mut in_states[s_idx] {
                None => {
                    in_states[s_idx] = Some(edge_st);
                    worklist.push(s_idx);
                }
                Some(existing) => {
                    if existing.join_from(&edge_st, n_params) {
                        worklist.push(s_idx);
                    }
                }
            }
        }
    }

    let mut params = Vec::with_capacity(n_params);
    for (p, &reassigned) in param_reassigned.iter().take(n_params).enumerate() {
        if reassigned {
            params.push(ParamPredicateFact::unconstrained());
            continue;
        }
        let cs_t = if saw_true_exit && !true_cs[p].is_empty() {
            true_cs[p]
        } else {
            MapleCharSet128::ALL
        };
        let haz_t = if saw_true_exit { true_haz[p] } else { 0 };
        let cs_f = if saw_false_exit && !false_cs[p].is_empty() {
            false_cs[p]
        } else {
            MapleCharSet128::ALL
        };
        let haz_f = if saw_false_exit { false_haz[p] } else { 0 };
        params.push(ParamPredicateFact {
            charset_on_true: cs_t,
            charset_on_false: cs_f,
            clear_haz_on_true: haz_t,
            clear_haz_on_false: haz_f,
        });
    }

    BoolValidatorSummary {
        has_concrete_body: true,
        params,
    }
}

fn parse_literal_bool_return(ret_slice: &str) -> Option<bool> {
    let inner = ret_slice
        .trim()
        .strip_prefix("return")
        .unwrap_or(ret_slice.trim())
        .trim()
        .trim_end_matches(';')
        .trim();
    let inner = strip_outer_parens_local(inner);
    match inner {
        "true" | "True" | "1" | "TRUE" => Some(true),
        "false" | "False" | "0" | "FALSE" => Some(false),
        _ => None,
    }
}

fn match_param_index(ident: &str, param_names: &[String]) -> Option<usize> {
    let norm = ident.trim().trim_start_matches('$');
    if norm.is_empty() {
        return None;
    }
    param_names
        .iter()
        .position(|p| p.trim_start_matches('$') == norm)
}

fn analyze_single_expr_bool_return(
    clean_fn_src: &str,
    ret_slice: &str,
    lang: &str,
    param_names: &[String],
) -> Option<(usize, ParamPredicateFact)> {
    let clean_ret = strip_comments_for_analysis(ret_slice, lang);
    let trimmed = clean_ret.trim().trim_end_matches(';').trim();
    let expr_raw = trimmed
        .strip_prefix("return")
        .filter(|rest| {
            rest.is_empty()
                || rest.starts_with(|c: char| c.is_ascii_whitespace() || matches!(c, '(' | '!'))
        })
        .map_or(trimmed, str::trim);
    if expr_raw.is_empty() {
        return None;
    }

    // 1. Single-expression anchored boolean regex return (`return (bool) preg_match(ANCHORED, $p)`,
    //    `return re.fullmatch(...) is not None`, `return /^[a-z0-9]+$/.test(p)`, `return p.matches(...)`).
    if let Some(res) = extract_single_expr_regex_return(expr_raw, lang, param_names) {
        return Some(res);
    }

    // 2. Python universal comprehension (`return all(PRED(c) for c in p)` or
    //    `return not any(BAD(c) for c in p)` — NEVER existential `return any(GOOD(c) for c in p)`!).
    if let Some(res) = extract_universal_comprehension_return(expr_raw, param_names) {
        return Some(res);
    }

    // 3. Canonicalized path-containment boolean return (symlink-resolving `realpath`/
    //    `getCanonicalPath`/`canonicalize`/`EvalSymlinks` + strict trailing-separator prefix check).
    if let Some(res) = extract_canonicalized_path_return(clean_fn_src, expr_raw, lang, param_names)
    {
        return Some(res);
    }

    None
}

fn strip_bool_wrappers(mut expr: &str) -> (&str, bool) {
    let mut negated = false;
    loop {
        let before = expr;
        expr = strip_outer_parens_local(expr.trim());
        if let Some(rest) = expr.strip_prefix('!')
            && !rest.starts_with('=')
        {
            negated = !negated;
            expr = rest.trim();
            continue;
        }
        if let Some(rest) = expr.strip_prefix("not ") {
            negated = !negated;
            expr = rest.trim();
            continue;
        }
        if let Some(rest) = expr.strip_prefix("(bool)") {
            expr = rest.trim();
            continue;
        }
        if let Some(inner) = expr
            .strip_prefix("bool(")
            .or_else(|| expr.strip_prefix("Boolean("))
            .or_else(|| expr.strip_prefix("boolval("))
            .and_then(|s| s.strip_suffix(')'))
        {
            expr = inner.trim();
            continue;
        }
        // Suffix boolean comparisons (`is not None`, `!= None`, `=== 1`, `!== false`, `== false`, etc.)
        for (suf, flip) in [
            (" is not None", false),
            (" != None", false),
            (" !== null", false),
            (" != null", false),
            (" !== false", false),
            (" != false", false),
            (" === true", false),
            (" == true", false),
            (" === 1", false),
            (" == 1", false),
            (" != 0", false),
            (" !== 0", false),
            (" > 0", false),
            (" is None", true),
            (" == None", true),
            (" === null", true),
            (" == null", true),
            (" === false", true),
            (" == false", true),
            (" === 0", true),
            (" == 0", true),
        ] {
            if let Some(lhs) = expr.strip_suffix(suf) {
                if flip {
                    negated = !negated;
                }
                expr = lhs.trim();
                break;
            }
        }
        if expr == before {
            break;
        }
    }
    (expr, negated)
}

/// Soundness (3D): Dedicated PHP `preg_match` wrapper stripper.
/// `preg_match` returns `1` on match, `0` on non-match, and `false` on error.
/// Therefore `preg_match(...) !== false` (`0 !== false` is TRUE!) and `preg_match(...) !== 0`
/// (`false !== 0` is TRUE!) are UNSOUND and MUST be rejected.
/// ONLY accepts exact match assertions: truthy / `(bool)` / `boolval(...)` / `!preg_match(...)` /
/// `=== 1` / `== 1` / `> 0` / `!= 0` (and symmetric left-hand literals `1 ===`, `1 ==`, `0 <`, `0 !=`).
fn strip_preg_match_bool_wrappers(mut expr: &str) -> Option<(&str, bool)> {
    let mut negated = false;
    loop {
        let before = expr;
        expr = strip_outer_parens_local(expr.trim());
        let lower = expr.to_ascii_lowercase();
        // Immediately reject any comparison against `false` or `=== 0` / `== 0` / `!== 0`.
        if lower.contains("false")
            || lower.ends_with("=== 0")
            || lower.ends_with("===0")
            || lower.ends_with("== 0")
            || lower.ends_with("==0")
            || lower.ends_with("!== 0")
            || lower.ends_with("!==0")
            || lower.starts_with("0 ===")
            || lower.starts_with("0===")
            || lower.starts_with("0 ==")
            || lower.starts_with("0==")
            || lower.starts_with("0 !==")
            || lower.starts_with("0!==")
        {
            return None;
        }
        if let Some(rest) = expr.strip_prefix('!')
            && !rest.starts_with('=')
        {
            negated = !negated;
            expr = rest.trim();
            continue;
        }
        if let Some(rest) = expr.strip_prefix("(bool)") {
            expr = rest.trim();
            continue;
        }
        if let Some(inner) = expr
            .strip_prefix("boolval(")
            .and_then(|s| s.strip_suffix(')'))
        {
            expr = inner.trim();
            continue;
        }
        for suf in [
            " === 1", "===1", " == 1", "==1", " > 0", ">0", " != 0", "!=0",
        ] {
            if let Some(lhs) = expr.strip_suffix(suf) {
                expr = lhs.trim();
                break;
            }
        }
        for pre in [
            "1 === ", "1===", "1 == ", "1==", "0 < ", "0<", "0 != ", "0!=",
        ] {
            if let Some(rhs) = expr.strip_prefix(pre) {
                expr = rhs.trim();
                break;
            }
        }
        if expr == before {
            break;
        }
    }
    Some((expr, negated))
}

fn extract_quoted_str_arg(s: &str) -> Option<String> {
    let t = s.trim();
    let (is_raw, body) = if let Some(rest) = t.strip_prefix(['r', 'R'])
        && (rest.starts_with('\'') || rest.starts_with('"'))
    {
        (true, rest)
    } else if let Some(rest) = t.strip_prefix('@')
        && rest.starts_with('"')
    {
        (true, rest)
    } else {
        (false, t)
    };
    let bytes = body.as_bytes();
    if bytes.len() < 2 {
        return None;
    }
    let q = bytes[0];
    if !matches!(q, b'\'' | b'"' | b'`') || bytes[bytes.len() - 1] != q {
        return None;
    }
    let inner = &body[1..bytes.len() - 1];
    if is_raw || q == b'`' {
        Some(inner.to_string())
    } else {
        let mut out = Vec::with_capacity(inner.len());
        let ib = inner.as_bytes();
        let mut i = 0usize;
        while i < ib.len() {
            if ib[i] == b'\\' && i + 1 < ib.len() {
                match ib[i + 1] {
                    b'\\' => {
                        out.push(b'\\');
                        i += 2;
                        continue;
                    }
                    b'\'' if q == b'\'' => {
                        out.push(b'\'');
                        i += 2;
                        continue;
                    }
                    b'"' if q == b'"' => {
                        out.push(b'"');
                        i += 2;
                        continue;
                    }
                    _ => {}
                }
            }
            out.push(ib[i]);
            i += 1;
        }
        String::from_utf8(out).ok()
    }
}

fn split_top_level_args(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let bytes = s.as_bytes();
    let mut depth = 0i32;
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    let mut start = 0usize;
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
            b'\'' | b'"' | b'`' => in_str = Some(b),
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b',' if depth == 0 => {
                out.push(s[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
    }
    if start <= s.len() {
        let tail = s[start..].trim();
        if !tail.is_empty() {
            out.push(tail);
        }
    }
    out
}

fn extract_single_expr_regex_return(
    expr_raw: &str,
    lang: &str,
    param_names: &[String],
) -> Option<(usize, ParamPredicateFact)> {
    // Soundness (3D): Detect PHP `preg_match` BEFORE stripping generic `!== false` wrappers!
    if expr_raw.to_ascii_lowercase().contains("preg_match") {
        let (expr, negated) = strip_preg_match_bool_wrappers(expr_raw)?;
        if let Some(open) = expr.find('(')
            && expr.ends_with(')')
        {
            let head = expr[..open].trim();
            let callee = head.trim_start_matches('\\').to_ascii_lowercase();
            let args = split_top_level_args(&expr[open + 1..expr.len() - 1]);
            if callee == "preg_match"
                && args.len() >= 2
                && let Some(pat) = extract_quoted_str_arg(args[0])
                && let Some(p_idx) = match_param_index(args[1], param_names)
            {
                let cs = compile_anchored_regex_charset_for_lang(&pat, "php", true, true)?;
                return Some(make_charset_predicate_fact(p_idx, cs, negated));
            }
        }
        return None;
    }

    let (expr, negated) = strip_bool_wrappers(expr_raw);

    // Case 1: JS/TS regex literal `/pattern/.test(p)`
    if let Some(test_pos) = expr.rfind(".test(")
        && expr.ends_with(')')
        && expr.starts_with('/')
    {
        let recv = expr[..test_pos].trim();
        let arg = expr[test_pos + 6..expr.len() - 1].trim();
        let p_idx = match_param_index(arg, param_names)?;
        if recv[1..].rfind('/').is_some() {
            let cs = compile_anchored_regex_charset_for_lang(recv, lang, true, true)?;
            return Some(make_charset_predicate_fact(p_idx, cs, negated));
        }
    }

    // Case 2: Method call `p.matches("pattern")` (Java/Kotlin fullmatch) or `re.fullmatch/match/search`
    if let Some(open) = expr.find('(')
        && expr.ends_with(')')
    {
        let head = expr[..open].trim();
        let args_str = &expr[open + 1..expr.len() - 1];
        let args = split_top_level_args(args_str);

        if let Some((recv, method)) = head.rsplit_once('.') {
            let recv_t = recv.trim();
            let method_t = method.trim();
            if method_t == "matches" && args.len() == 1 {
                if let Some(p_idx) = match_param_index(recv_t, param_names)
                    && let Some(pat) = extract_quoted_str_arg(args[0])
                {
                    let cs = compile_anchored_regex_charset_for_lang(&pat, lang, false, false)?;
                    return Some(make_charset_predicate_fact(p_idx, cs, negated));
                }
            } else if matches!(method_t, "fullmatch" | "match" | "search") && args.len() >= 2 {
                let (eff_lang, req_start, req_end) = match method_t {
                    // Python `re.fullmatch` requires consuming the entire string end-to-end, so
                    // `$` cannot match before an unconsumed trailing `\n` (unlike `match`/`search`).
                    "fullmatch" => ("", false, false),
                    "match" => (lang, false, true),
                    _ => (lang, true, true),
                };
                if let Some(pat) = extract_quoted_str_arg(args[0])
                    && let Some(p_idx) = match_param_index(args[1], param_names)
                {
                    let cs = compile_anchored_regex_charset_for_lang(
                        &pat, eff_lang, req_start, req_end,
                    )?;
                    return Some(make_charset_predicate_fact(p_idx, cs, negated));
                }
            } else if method_t == "MatchString" && args.len() == 2 {
                if let Some(pat) = extract_quoted_str_arg(args[0])
                    && let Some(p_idx) = match_param_index(args[1], param_names)
                {
                    let cs = compile_anchored_regex_charset_for_lang(&pat, lang, true, true)?;
                    return Some(make_charset_predicate_fact(p_idx, cs, negated));
                }
            } else if method_t == "IsMatch"
                && args.len() >= 2
                && let Some(p_idx) = match_param_index(args[0], param_names)
                && let Some(pat) = extract_quoted_str_arg(args[1])
            {
                let cs = compile_anchored_regex_charset_for_lang(&pat, lang, true, true)?;
                return Some(make_charset_predicate_fact(p_idx, cs, negated));
            }
        }
    }

    None
}

fn make_charset_predicate_fact(
    p_idx: usize,
    cs: MapleCharSet128,
    negated: bool,
) -> (usize, ParamPredicateFact) {
    let haz = hazards_cleared_by_charset(cs);
    let fact = if !negated {
        ParamPredicateFact {
            charset_on_true: cs,
            charset_on_false: MapleCharSet128::ALL,
            clear_haz_on_true: haz,
            clear_haz_on_false: 0,
        }
    } else {
        ParamPredicateFact {
            charset_on_true: MapleCharSet128::ALL,
            charset_on_false: cs,
            clear_haz_on_true: 0,
            clear_haz_on_false: haz,
        }
    };
    (p_idx, fact)
}

fn extract_universal_comprehension_return(
    expr_raw: &str,
    param_names: &[String],
) -> Option<(usize, ParamPredicateFact)> {
    let (expr, negated) = strip_bool_wrappers(expr_raw);

    // Universal `all(PRED(c) for c in param)` (SOUND) or negated existential
    // `not any(BAD(c) for c in param)` (when `negated == true`, `!(∃ c. BAD(c)) ≡ ∀ c. !BAD(c)`).
    // Bare existential `any(GOOD(c) for c in param)` with `!negated` is NEVER summarized!
    let (inner, is_all) =
        if let Some(rest) = expr.strip_prefix("all(").and_then(|s| s.strip_suffix(')')) {
            (rest.trim(), true)
        } else if negated
            && let Some(rest) = expr.strip_prefix("any(").and_then(|s| s.strip_suffix(')'))
        {
            (rest.trim(), false)
        } else {
            return None;
        };

    let (pred_expr, iter_part) = inner.split_once(" for ")?;
    let (loop_var, target_expr) = iter_part.split_once(" in ")?;
    let c_var = loop_var.trim();
    let p_idx = match_param_index(target_expr.trim(), param_names)?;
    if c_var.is_empty() || !c_var.bytes().all(is_ident_byte) {
        return None;
    }
    let pred_cs = eval_char_pred(pred_expr.trim(), c_var)?;
    if is_all {
        // `all(PRED(c) for c in p)` -> when `all(...)` is TRUE, every char is in `pred_cs`.
        Some(make_charset_predicate_fact(p_idx, pred_cs, negated))
    } else {
        // `not any(BAD(c) for c in p)` (`negated == true`) -> when `not any(...)` is TRUE,
        // every char is in `ALL \ pred_cs`!
        let allowed = MapleCharSet128::ALL.difference(pred_cs);
        Some(make_charset_predicate_fact(p_idx, allowed, false))
    }
}

/// Returns the argument slice of a **symlink-resolving** canonicalization call inside `expr`,
/// strictly rejecting symlink-blind normalizers (`os.path.abspath`, `path.resolve`, `filepath.Abs`,
/// `filepath.Clean`).
fn find_symlink_canonicalize_call_args(expr: &str) -> Option<&str> {
    let bytes = expr.as_bytes();
    for kw in [
        "realpath(",
        "realpathSync(",
        "getCanonicalPath(",
        "getCanonicalFile(",
        "canonicalize(",
        "EvalSymlinks(",
    ] {
        let mut search_from = 0usize;
        while let Some(rel) = expr[search_from..].find(kw) {
            let start = search_from + rel;
            let left_ok = start == 0 || !is_ident_byte(bytes[start - 1]);
            let open = start + kw.len() - 1;
            if left_ok && let Some(close) = find_matching_paren_in_src(expr, open) {
                return Some(expr[open + 1..close].trim());
            }
            search_from = open + 1;
        }
    }
    None
}

fn expr_appends_trailing_dir_sep(expr: &str) -> bool {
    let t = strip_outer_parens_local(expr.trim());
    if let Some(lit) = extract_quoted_str_arg(t) {
        return lit.ends_with('/') || lit.ends_with('\\');
    }
    for sep_tok in [
        "DIRECTORY_SEPARATOR",
        "os.sep",
        "File.separator",
        "path.sep",
        "os.PathSeparator",
        "Path.DirectorySeparatorChar",
    ] {
        if contains_ident_token(t, sep_tok) || (sep_tok.contains('.') && t.contains(sep_tok)) {
            // Ensure the separator token is concatenated onto the end of the base expression.
            let trimmed_end = t.trim_end_matches([')', ' ']);
            if trimmed_end.ends_with(sep_tok)
                || trimmed_end.ends_with(&format!("string({sep_tok})"))
            {
                return true;
            }
        }
    }
    // Literal `'/'`, `"/"`, `'\\'`, `"\\"` appended via `+` or `.`
    for op in ["+", "."] {
        if let Some((_, rhs)) = t.rsplit_once(op)
            && let Some(lit) = extract_quoted_str_arg(rhs.trim())
            && (lit == "/" || lit == "\\" || lit.ends_with('/') || lit.ends_with('\\'))
        {
            return true;
        }
    }
    false
}

fn normalize_simple_var_expr(expr: &str) -> Option<&str> {
    let mut t = strip_outer_parens_local(expr.trim());
    for wrapper in ["Path(", "str(", "String(", "std::string("] {
        if let Some(inner) = t.strip_prefix(wrapper).and_then(|s| s.strip_suffix(')')) {
            t = inner.trim();
        }
    }
    let clean = t.trim_start_matches('$');
    if !clean.is_empty() && clean.bytes().all(is_ident_byte) {
        Some(clean)
    } else {
        None
    }
}

/// Parses a single prefix-check clause into `(cand_operand, base_operand, is_is_relative_to, negated)`.
fn parse_path_prefix_clause<'a>(
    clause: &'a str,
    lang: &str,
) -> Option<(&'a str, &'a str, bool, bool)> {
    let t = strip_outer_parens_local(clause.trim());
    let is_strict_eq_lang = matches!(lang, "php" | "php_only" | "javascript" | "typescript");

    // 1. `strncmp(cand, base, len) === 0` or `strpos(cand, base) === 0`
    let lower = t.to_ascii_lowercase();
    if lower.contains("strncmp(") || lower.contains("strpos(") {
        // Soundness (3A): In PHP/JS/TS, strictly require `=== 0` (or `!== 0`) — REJECT loose `== 0`!
        let (call_part, negated) =
            if let Some(lhs) = t.strip_suffix("=== 0").or_else(|| t.strip_suffix("===0")) {
                (lhs.trim(), false)
            } else if let Some(rhs) = t.strip_prefix("0 ===").or_else(|| t.strip_prefix("0===")) {
                (rhs.trim(), false)
            } else if let Some(lhs) = t.strip_suffix("!== 0").or_else(|| t.strip_suffix("!==0")) {
                (lhs.trim(), true)
            } else if let Some(rhs) = t.strip_prefix("0 !==").or_else(|| t.strip_prefix("0!==")) {
                (rhs.trim(), true)
            } else if !is_strict_eq_lang {
                if let Some(lhs) = t.strip_suffix("== 0").or_else(|| t.strip_suffix("==0")) {
                    (lhs.trim(), false)
                } else if let Some(rhs) = t.strip_prefix("0 ==").or_else(|| t.strip_prefix("0==")) {
                    (rhs.trim(), false)
                } else if let Some(lhs) = t.strip_suffix("!= 0").or_else(|| t.strip_suffix("!=0")) {
                    (lhs.trim(), true)
                } else {
                    let rhs = t.strip_prefix("0 !=").or_else(|| t.strip_prefix("0!="))?;
                    (rhs.trim(), true)
                }
            } else {
                return None;
            };
        let call_clean = strip_outer_parens_local(call_part);
        let open = call_clean.find('(')?;
        if !call_clean.ends_with(')') {
            return None;
        }
        let callee = call_clean[..open]
            .trim()
            .trim_start_matches('\\')
            .to_ascii_lowercase();
        let args = split_top_level_args(&call_clean[open + 1..call_clean.len() - 1]);
        if callee == "strncmp" && args.len() == 3 {
            // Require `n` to derive from `base` (e.g. `strlen($prefix)` / `sizeof(...)`) or
            // match the exact length of a string-literal `base` so `strncmp($real, $prefix, 1)`
            // cannot bypass prefix containment!
            let base_arg = args[1].trim();
            let len_arg = args[2].trim();
            let base_var_ok = normalize_simple_var_expr(base_arg)
                .is_some_and(|bv| contains_ident_token(len_arg, bv));
            let lit_len_ok = extract_quoted_str_arg(base_arg)
                .is_some_and(|lit| len_arg.parse::<usize>().ok() == Some(lit.len()));
            if !base_var_ok && !lit_len_ok {
                return None;
            }
            return Some((args[0].trim(), base_arg, false, negated));
        }
        if callee == "strpos" && args.len() == 2 {
            return Some((args[0].trim(), args[1].trim(), false, negated));
        }
        return None;
    }

    // 2. Boolean prefix methods/functions: `str_starts_with(cand, base)`,
    //    `strings.HasPrefix(cand, base)`, `cand.startsWith(base)`, `cand.startswith(base)`,
    //    `cand.starts_with(base)`, `cand.is_relative_to(base)`.
    let (unwrapped, negated) = strip_bool_wrappers(t);
    let open = unwrapped.find('(')?;
    if !unwrapped.ends_with(')') {
        return None;
    }
    let head = unwrapped[..open].trim();
    let args = split_top_level_args(&unwrapped[open + 1..unwrapped.len() - 1]);

    if let Some((recv, method)) = head.rsplit_once('.') {
        let mlow = method.trim().to_ascii_lowercase();
        if args.len() == 1 && matches!(mlow.as_str(), "startswith" | "starts_with") {
            return Some((recv.trim(), args[0].trim(), false, negated));
        }
        if args.len() == 1 && mlow == "is_relative_to" {
            return Some((recv.trim(), args[0].trim(), true, negated));
        }
        if args.len() == 2 && mlow == "hasprefix" && recv.trim() == "strings" {
            return Some((args[0].trim(), args[1].trim(), false, negated));
        }
    } else if args.len() == 2 {
        let callee = head.trim_start_matches('\\').to_ascii_lowercase();
        if callee == "str_starts_with" {
            return Some((args[0].trim(), args[1].trim(), false, negated));
        }
    }

    None
}

fn extract_canonicalized_path_return(
    clean_fn_src: &str,
    expr_raw: &str,
    lang: &str,
    param_names: &[String],
) -> Option<(usize, ParamPredicateFact)> {
    // 1. Collect local assignments from comment-stripped function body:
    //    - `canon_vars[var] = params_used` for vars assigned from a symlink-resolving call.
    //    - `sole_base_params` for params canonicalized alone (`$realBase = realpath($base)`).
    //    - `vars_with_trailing_sep` for vars whose RHS appends a strict trailing directory separator.
    let mut canon_vars: HashMap<String, Vec<usize>> = HashMap::new();
    let mut sole_base_params: HashSet<usize> = HashSet::new();
    let mut vars_with_trailing_sep: HashSet<String> = HashSet::new();

    for raw_stmt in clean_fn_src.split([';', '\n']) {
        let stmt = raw_stmt.trim();
        let Some((lhs_raw, rhs_raw)) = stmt.split_once(":=").or_else(|| {
            let (l, r) = stmt.split_once('=')?;
            if r.starts_with('=') || l.ends_with(['!', '<', '>']) {
                return None;
            }
            Some((l, r))
        }) else {
            continue;
        };
        let lhs_first = lhs_raw.split(',').next().unwrap_or(lhs_raw).trim();
        let Some(var_tok) = lhs_first.split_whitespace().last() else {
            continue;
        };
        let var_clean = var_tok.trim_start_matches(['$', '*', '&']);
        if var_clean.is_empty() || !var_clean.bytes().all(is_ident_byte) {
            continue;
        }
        let rhs = rhs_raw.trim();

        if let Some(args_txt) = find_symlink_canonicalize_call_args(rhs) {
            let mut found = Vec::new();
            for (p_idx, pname) in param_names.iter().enumerate() {
                let norm = pname.trim_start_matches('$');
                if contains_ident_token(args_txt, norm) {
                    found.push(p_idx);
                }
            }
            if !found.is_empty() {
                if found.len() == 1
                    && args_txt.trim_start_matches('$')
                        == param_names[found[0]].trim_start_matches('$')
                {
                    sole_base_params.insert(found[0]);
                }
                canon_vars.insert(var_clean.to_string(), found);
            } else {
                canon_vars.remove(var_clean);
            }
        } else {
            canon_vars.remove(var_clean);
        }

        if expr_appends_trailing_dir_sep(rhs) {
            vars_with_trailing_sep.insert(var_clean.to_string());
        } else {
            vars_with_trailing_sep.remove(var_clean);
        }
    }

    // 2. Extract prefix-check clause from `expr_raw` (supporting top-level `&&` / `and` conjuncts
    //    such as `$real !== false && strncmp($real, $prefix, strlen($prefix)) === 0`, and exact
    //    `real === root || real.startsWith(root + sep)` disjunctions ONLY).
    let expr_t = strip_outer_parens_local(expr_raw.trim());
    let mut clauses: Vec<&str> = Vec::new();
    let mut cur = expr_t;
    while let Some((lhs, rhs)) =
        split_top_level_binop(cur, "&&").or_else(|| split_top_level_word_op(cur, "and"))
    {
        clauses.push(lhs);
        cur = rhs;
    }
    clauses.push(cur);

    let mut matched_prefix: Option<(&str, &str, bool, bool)> = None;
    let mut eq_other_operand: Option<&str> = None;
    for cl in clauses {
        let cl_t = strip_outer_parens_local(cl.trim());
        // If clause is a top-level `||` / `or`, ONLY accept `real === root || starts_with(real, root + sep)`!
        if let Some((or_l, or_r)) =
            split_top_level_binop(cl_t, "||").or_else(|| split_top_level_word_op(cl_t, "or"))
        {
            let (eq_side, pre_side) = if let Some(p) = parse_path_prefix_clause(or_r, lang) {
                (or_l, p)
            } else if let Some(p) = parse_path_prefix_clause(or_l, lang) {
                (or_r, p)
            } else {
                continue;
            };
            // Verify `eq_side` is an exact equality on the SAME canonicalized candidate operand!
            let is_strict_eq_lang =
                matches!(lang, "php" | "php_only" | "javascript" | "typescript");
            let eq_pair =
                split_top_level_binop(strip_outer_parens_local(eq_side), "===").or_else(|| {
                    if !is_strict_eq_lang {
                        split_top_level_binop(strip_outer_parens_local(eq_side), "==")
                    } else {
                        None
                    }
                });
            if let Some((el, er)) = eq_pair
                && let Some(cand_norm) = normalize_simple_var_expr(pre_side.0)
            {
                let other_opt = if normalize_simple_var_expr(el) == Some(cand_norm) {
                    Some(er.trim())
                } else if normalize_simple_var_expr(er) == Some(cand_norm) {
                    Some(el.trim())
                } else {
                    None
                };
                if let Some(other) = other_opt
                    && !pre_side.3
                {
                    matched_prefix = Some(pre_side);
                    eq_other_operand = Some(other);
                    break;
                }
            }
            continue;
        }
        if let Some(p) = parse_path_prefix_clause(cl_t, lang) {
            matched_prefix = Some(p);
            break;
        }
    }

    let (cand_op, base_op, is_is_relative_to, negated) = matched_prefix?;

    // 3. Verify `cand_op` (operand 0) flows from a symlink-resolving canonicalization of `param[p_idx]`.
    let cand_params: Vec<usize> = if let Some(cvar) = normalize_simple_var_expr(cand_op) {
        canon_vars.get(cvar)?.clone()
    } else {
        let inline_args = find_symlink_canonicalize_call_args(cand_op)?;
        param_names
            .iter()
            .enumerate()
            .filter_map(|(i, pn)| {
                contains_ident_token(inline_args, pn.trim_start_matches('$')).then_some(i)
            })
            .collect()
    };
    if cand_params.is_empty() {
        return None;
    }

    // Choose the validated candidate parameter: prefer a param NOT solely canonicalized as base
    // and NEVER appearing in `base_op`.
    let p_idx = cand_params
        .iter()
        .copied()
        .find(|&p| {
            !sole_base_params.contains(&p)
                && !contains_ident_token(base_op, param_names[p].trim_start_matches('$'))
        })
        .or_else(|| {
            cand_params
                .iter()
                .copied()
                .find(|&p| !contains_ident_token(base_op, param_names[p].trim_start_matches('$')))
        })?;

    // Soundness (R2): For `$realPath === X || str_starts_with($realPath, $prefix)`, require `X`
    // to be a trusted base (string literal, canonicalized base var not containing `p_idx`, or
    // inline symlink-resolving base call not containing `p_idx`), NEVER referencing `param[p_idx]`!
    if let Some(other_op) = eq_other_operand {
        let cand_p_norm = param_names[p_idx].trim_start_matches('$');
        if contains_ident_token(other_op, cand_p_norm) {
            return None;
        }
        let other_is_trusted_base = extract_quoted_str_arg(other_op).is_some()
            || normalize_simple_var_expr(other_op)
                .is_some_and(|ov| canon_vars.get(ov).is_some_and(|ps| !ps.contains(&p_idx)))
            || find_symlink_canonicalize_call_args(other_op)
                .is_some_and(|args| !contains_ident_token(args, cand_p_norm));
        if !other_is_trusted_base {
            return None;
        }
    }

    // 4. Verify `base_op` (operand 1) enforces a strict trailing directory separator (unless
    //    `Path.is_relative_to`, which checks path components natively).
    if !is_is_relative_to {
        let base_has_sep = expr_appends_trailing_dir_sep(base_op)
            || normalize_simple_var_expr(base_op)
                .is_some_and(|bv| vars_with_trailing_sep.contains(bv));
        if !base_has_sep {
            return None;
        }
    }

    let fact = if !negated {
        ParamPredicateFact {
            charset_on_true: MapleCharSet128::ALL,
            charset_on_false: MapleCharSet128::ALL,
            clear_haz_on_true: HAZ_PATH,
            clear_haz_on_false: 0,
        }
    } else {
        ParamPredicateFact {
            charset_on_true: MapleCharSet128::ALL,
            charset_on_false: MapleCharSet128::ALL,
            clear_haz_on_true: 0,
            clear_haz_on_false: HAZ_PATH,
        }
    };
    Some((p_idx, fact))
}

fn contains_ident_token(haystack: &str, needle: &str) -> bool {
    if needle.is_empty() {
        return false;
    }
    let bytes = haystack.as_bytes();
    let nlen = needle.len();
    let mut pos = 0usize;
    while let Some(rel) = haystack[pos..].find(needle) {
        let start = pos + rel;
        let end = start + nlen;
        let left_ok = start == 0 || !is_ident_byte(bytes[start - 1]);
        let right_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
        if left_ok && right_ok {
            return true;
        }
        pos = end;
    }
    false
}

/// Analyzes a function body for a universal character-checking `for` loop over formal parameter `p_idx`:
/// - `for (int i = 0; s[i] != '\0'; i++) { if (REJECT_COND) return false/0; }` (C/C++/JS/TS/Java/PHP/Go/C#)
/// - `for ch in param: if REJECT_COND: return False` (Python)
///
/// **CHALLENGER + RED-TEAM SOUNDNESS INVARIANTS**:
/// - 100% UTF-8 safe (`&[u8]` scanning; NEVER slices `&str[pos..]` at an arbitrary byte index!).
/// - Strictly validates `init = 0`, full-string bound (`s[i] != '\0'` / `i < len`), and unit step (`i++`).
/// - NEVER matches existential `any` loops (any `return` other than `false`/`False`/`0`).
/// - NEVER matches loops containing `break`, `continue`, `goto`, or index mutation inside the body.
/// - NEVER matches nested conditional checks (`if (strict) { if (!isalnum(s[i])) return false; }`).
/// - Returns `(param_idx, allowed_charset, loop_start_abs, loop_end_abs)` so the caller binds
///   the charset EXCLUSIVELY to the dominating CFG natural-loop exit edge!
fn extract_universal_char_loop_validator(
    fn_src: &str,
    fn_start_byte: u32,
    lang: &str,
    param_names: &[String],
) -> Option<(usize, MapleCharSet128, u32, u32)> {
    if lang == "python" {
        return extract_python_universal_char_loop(fn_src, fn_start_byte, param_names);
    }

    let bytes = fn_src.as_bytes();
    let allow_hash_comments = matches!(lang, "php" | "php_only" | "ruby" | "bash");
    let mut pos = 0usize;
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    while pos < bytes.len() {
        let b = bytes[pos];
        if let Some(q) = in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == q {
                in_str = None;
            }
            pos += 1;
            continue;
        }
        if matches!(b, b'\'' | b'"' | b'`') {
            in_str = Some(b);
            pos += 1;
            continue;
        }
        // Skip comments while preserving exact byte offsets into `fn_src`!
        if b == b'/' && pos + 1 < bytes.len() {
            if bytes[pos + 1] == b'/' {
                pos += 2;
                while pos < bytes.len() && bytes[pos] != b'\n' {
                    pos += 1;
                }
                continue;
            }
            if bytes[pos + 1] == b'*' {
                pos += 2;
                while pos + 1 < bytes.len() && !(bytes[pos] == b'*' && bytes[pos + 1] == b'/') {
                    pos += 1;
                }
                pos = (pos + 2).min(bytes.len());
                continue;
            }
        }
        if allow_hash_comments && b == b'#' {
            pos += 1;
            while pos < bytes.len() && bytes[pos] != b'\n' {
                pos += 1;
            }
            continue;
        }
        // Fast-skip non-ASCII UTF-8 bytes so we never even inspect them.
        if b >= 0x80 {
            pos += 1;
            continue;
        }

        // Strict ASCII byte comparison (100% UTF-8 safe!).
        let is_for = bytes[pos..].starts_with(b"for")
            && (pos == 0 || !is_ident_byte(bytes[pos - 1]))
            && bytes
                .get(pos + 3)
                .is_some_and(|&nb| nb.is_ascii_whitespace() || nb == b'(');
        if !is_for {
            pos += 1;
            continue;
        }
        let mut cur = pos + 3;
        while cur < bytes.len() && bytes[cur].is_ascii_whitespace() {
            cur += 1;
        }
        if cur >= bytes.len() || bytes[cur] != b'(' {
            pos += 3;
            continue;
        }
        let Some(hdr_close) = find_matching_paren_in_src(fn_src, cur) else {
            break;
        };
        let header = &fn_src[cur + 1..hdr_close];

        let mut body_start = hdr_close + 1;
        while body_start < bytes.len() && bytes[body_start].is_ascii_whitespace() {
            body_start += 1;
        }
        if body_start >= bytes.len() || bytes[body_start] != b'{' {
            pos = hdr_close + 1;
            continue;
        }
        let Some(body_close) = find_matching_brace_in_src(fn_src, body_start) else {
            break;
        };
        let body = &fn_src[body_start + 1..body_close];

        if let Some((p_idx, allowed_cs)) =
            analyze_universal_loop_parts(header, body, lang, param_names)
        {
            let loop_start_abs = fn_start_byte.saturating_add(pos as u32);
            let loop_end_abs = fn_start_byte.saturating_add((body_close + 1) as u32);
            return Some((p_idx, allowed_cs, loop_start_abs, loop_end_abs));
        }

        pos = body_close + 1;
    }

    None
}

fn find_matching_brace_in_src(src: &str, open_idx: usize) -> Option<usize> {
    let bytes = src.as_bytes();
    if bytes.get(open_idx) != Some(&b'{') {
        return None;
    }
    let mut depth = 0usize;
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    let mut i = open_idx;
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
        if b == b'/' && i + 1 < bytes.len() {
            if bytes[i + 1] == b'/' {
                i += 2;
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            if bytes[i + 1] == b'*' {
                i += 2;
                while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                    i += 1;
                }
                i = (i + 2).min(bytes.len());
                continue;
            }
        }
        match b {
            b'\'' | b'"' | b'`' => in_str = Some(b),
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

fn loop_body_contains_unsafe_control_flow(clean_body: &str) -> bool {
    // Reject ANY `break`, `continue`, or `goto` inside the loop body!
    if contains_ident_token(clean_body, "break")
        || contains_ident_token(clean_body, "continue")
        || contains_ident_token(clean_body, "goto")
    {
        return true;
    }
    // Check EVERY `return` inside the loop body: MUST ONLY be `return false` / `return False` / `return 0`!
    let mut pos = 0usize;
    let bytes = clean_body.as_bytes();
    while let Some(rel) = clean_body[pos..].find("return") {
        let start = pos + rel;
        let left_ok = start == 0 || !is_ident_byte(bytes[start - 1]);
        let after = start + 6;
        let right_ok = after == bytes.len() || !is_ident_byte(bytes[after]);
        if left_ok && right_ok {
            let rest = clean_body[after..].trim_start();
            let val = rest.split([';', '\n', '}']).next().unwrap_or("").trim();
            let val = strip_outer_parens_local(val);
            if !matches!(val, "false" | "False" | "0" | "FALSE") {
                return true;
            }
        }
        pos = after;
    }
    false
}

fn compact_ascii_ws(s: &str) -> String {
    s.chars().filter(|c| !c.is_ascii_whitespace()).collect()
}

fn is_valid_full_string_loop_cond(cond: &str, pname: &str, idx_var: &str) -> bool {
    let c = compact_ascii_ws(strip_outer_parens_local(cond.trim()));
    let p_norm = pname.trim_start_matches('$');
    let iv_norm = idx_var.trim_start_matches('$');
    // Accept both raw `pname`/`idx_var` and `$`-prefixed forms (PHP).
    for p_form in [pname, p_norm] {
        for iv_form in [idx_var, iv_norm] {
            let elem = format!("{p_form}[{iv_form}]");
            if c == elem
                || c == format!("{elem}!='\\0'")
                || c == format!("'\\0'!={elem}")
                || c == format!("{elem}!=0")
                || c == format!("0!={elem}")
            {
                return true;
            }
            for len_expr in [
                format!("strlen({p_form})"),
                format!("mb_strlen({p_form})"),
                format!("len({p_form})"),
                format!("{p_form}.length"),
                format!("{p_form}.length()"),
                format!("{p_form}.size()"),
                format!("{p_form}.len()"),
                format!("{p_form}.Length"),
            ] {
                if c == format!("{iv_form}<{len_expr}") || c == format!("{len_expr}>{iv_form}") {
                    return true;
                }
            }
        }
    }
    false
}

fn is_valid_unit_step(step: &str, idx_var: &str) -> bool {
    let s = compact_ascii_ws(strip_outer_parens_local(step.trim()));
    let iv_norm = idx_var.trim_start_matches('$');
    for iv_form in [idx_var, iv_norm] {
        if s == format!("{iv_form}++")
            || s == format!("++{iv_form}")
            || s == format!("{iv_form}+=1")
            || s == format!("{iv_form}={iv_form}+1")
            || s == format!("{iv_form}=1+{iv_form}")
        {
            return true;
        }
    }
    false
}

fn body_mutates_ident(clean_body: &str, ident: &str) -> bool {
    let norm = ident.trim_start_matches('$');
    if norm.is_empty() {
        return false;
    }
    let bytes = clean_body.as_bytes();
    let mut pos = 0usize;
    while let Some(rel) = clean_body[pos..].find(norm) {
        let start = pos + rel;
        let end = start + norm.len();
        let left_ok = start == 0 || !is_ident_byte(bytes[start - 1]);
        let right_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
        if left_ok && right_ok {
            // Check `++ident` / `--ident` before `start`
            let mut l = start;
            if l > 0 && bytes[l - 1] == b'$' {
                l -= 1;
            }
            while l > 0 && bytes[l - 1].is_ascii_whitespace() {
                l -= 1;
            }
            if l >= 2 && (&bytes[l - 2..l] == b"++" || &bytes[l - 2..l] == b"--") {
                return true;
            }
            // Check `ident++`, `ident--`, `ident =`, `ident +=`, `ident -=`, etc. after `end`
            let mut r = end;
            while r < bytes.len() && bytes[r].is_ascii_whitespace() {
                r += 1;
            }
            if r + 1 < bytes.len()
                && (&bytes[r..r + 2] == b"++"
                    || &bytes[r..r + 2] == b"--"
                    || &bytes[r..r + 2] == b"+="
                    || &bytes[r..r + 2] == b"-="
                    || &bytes[r..r + 2] == b"*="
                    || &bytes[r..r + 2] == b"/=")
            {
                return true;
            }
            if r < bytes.len() && bytes[r] == b'=' && bytes.get(r + 1) != Some(&b'=') {
                return true;
            }
        }
        pos = end;
    }
    false
}

fn analyze_universal_loop_parts(
    header: &str,
    body: &str,
    lang: &str,
    param_names: &[String],
) -> Option<(usize, MapleCharSet128)> {
    let clean_header = strip_comments_for_analysis(header, lang);
    let clean_body = strip_comments_for_analysis(body, lang);
    if loop_body_contains_unsafe_control_flow(&clean_body) {
        return None;
    }

    // Identify which formal parameter `p_idx` is iterated in `clean_header`, strictly validating
    // full-string iteration (`init = 0`, full-string bound, unit step `i++`, OR exact for-each
    // over the un-sliced formal parameter).
    let mut target_p: Option<(usize, String, Option<String>)> = None;
    for (p_idx, pname) in param_names.iter().enumerate() {
        let norm = pname.trim_start_matches('$');
        if !contains_ident_token(&clean_header, norm) {
            continue;
        }
        // Form A: For-each `for (char c : s.toCharArray())` / `for (const c of s)`
        if !clean_header.contains(';')
            && let Some((lhs, rhs)) = clean_header
                .split_once(':')
                .or_else(|| clean_header.split_once(" of "))
            && let Some(c_var) = lhs.split_whitespace().last()
        {
            let rhs_t = compact_ascii_ws(rhs.trim());
            let exact_rhs = rhs_t == *pname
                || rhs_t == norm
                || rhs_t == format!("{pname}.toCharArray()")
                || rhs_t == format!("{norm}.toCharArray()")
                || rhs_t == format!("{norm}.chars()")
                || rhs_t == format!("{norm}.as_bytes()")
                || rhs_t == format!("Array.from({norm})");
            let c_clean = c_var.trim_start_matches(['*', '&', '$']);
            if exact_rhs && !c_clean.is_empty() && c_clean.bytes().all(is_ident_byte) {
                target_p = Some((p_idx, c_clean.to_string(), None));
                break;
            }
        }

        // Form B: 3-part C-style `for (init; cond; step)` — MUST have exact init=0, full bound, unit step!
        let parts: Vec<&str> = clean_header.split(';').collect();
        if parts.len() == 3 {
            let init = parts[0].trim();
            let cond = parts[1].trim();
            let step = parts[2].trim();
            if let Some((init_lhs, init_rhs)) = init.split_once('=')
                && !init_rhs.starts_with('=')
                && let Some(iv_raw) = init_lhs.split_whitespace().last()
            {
                let init_val = compact_ascii_ws(init_rhs.trim());
                let is_zero_init = matches!(
                    init_val.as_str(),
                    "0" | "0u" | "0U" | "0l" | "0L" | "0ul" | "0UL" | "(size_t)0"
                );
                let iv_clean = iv_raw.trim_start_matches(['*', '&']);
                let iv_norm = iv_clean.trim_start_matches('$');
                if is_zero_init
                    && !iv_norm.is_empty()
                    && iv_norm.bytes().all(is_ident_byte)
                    && is_valid_full_string_loop_cond(cond, pname, iv_clean)
                    && is_valid_unit_step(step, iv_clean)
                {
                    target_p = Some((
                        p_idx,
                        format!("{pname}[{iv_clean}]"),
                        Some(iv_clean.to_string()),
                    ));
                    break;
                }
            }
        }
    }
    let (p_idx, mut char_expr, idx_var_opt) = target_p?;

    // Reject if the loop body mutates the index variable (e.g. `i++` inside body skipping chars)
    // or mutates the parameter itself!
    if let Some(ref iv) = idx_var_opt
        && body_mutates_ident(&clean_body, iv)
    {
        return None;
    }
    if body_mutates_ident(&clean_body, &param_names[p_idx]) {
        return None;
    }

    // Handle top-level local char alias inside the loop body (`const c = s[i];` / `char c = s[i];`).
    let mut brace_d = 0usize;
    for raw_line in clean_body.lines() {
        let line = raw_line.trim().trim_end_matches(';').trim();
        if brace_d == 0
            && let Some((lhs, rhs)) = line.split_once('=')
            && !rhs.starts_with('=')
            && !lhs.ends_with(['!', '<', '>'])
        {
            let rhs_norm = compact_ascii_ws(strip_char_casts(rhs.trim()));
            let exact_char_alias = rhs_norm == compact_ascii_ws(&char_expr)
                || idx_var_opt.as_deref().is_some_and(|iv| {
                    rhs_norm == format!("{}.charAt({iv})", param_names[p_idx])
                        || rhs_norm == format!("{}.charCodeAt({iv})", param_names[p_idx])
                });
            if exact_char_alias && let Some(alias) = lhs.split_whitespace().last() {
                let a = alias.trim_start_matches(['*', '$']);
                if !a.is_empty() && a.bytes().all(is_ident_byte) {
                    char_expr = a.to_string();
                    break;
                }
            }
        }
        for &b in raw_line.as_bytes() {
            if b == b'{' {
                brace_d += 1;
            } else if b == b'}' {
                brace_d = brace_d.saturating_sub(1);
            }
        }
    }

    // Soundness (3B) + P0 UTF-8 Safety:
    // Scan `clean_body` via `&[u8]` tracking brace nesting depth (`brace_depth == 0`) AND
    // skipping ANY nested conditional (`if (strict) { if (!isalnum(s[i])) return false; }`,
    // `if (strict) if (...) return false;`, or `else { ... }`) so ONLY unconditional top-level
    // `if (REJECT_COND) return false;` checks are accepted!
    let bbytes = clean_body.as_bytes();
    let mut bpos = 0usize;
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    let mut brace_depth = 0usize;
    let mut pending_unbraced_ctrl = false;
    let mut allowed = MapleCharSet128::ALL;
    let mut found_check = false;

    while bpos < bbytes.len() {
        let b = bbytes[bpos];
        if let Some(q) = in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == q {
                in_str = None;
            }
            bpos += 1;
            continue;
        }
        if matches!(b, b'\'' | b'"' | b'`') {
            in_str = Some(b);
            bpos += 1;
            continue;
        }
        if b >= 0x80 {
            bpos += 1;
            continue;
        }
        if b == b'{' {
            if pending_unbraced_ctrl {
                // Skip the entire braced block belonging to a wrapping control statement!
                if let Some(close) = find_matching_brace_in_src(&clean_body, bpos) {
                    pending_unbraced_ctrl = false;
                    bpos = close + 1;
                    continue;
                }
                break;
            }
            brace_depth += 1;
            bpos += 1;
            continue;
        }
        if b == b'}' {
            brace_depth = brace_depth.saturating_sub(1);
            bpos += 1;
            continue;
        }
        if b == b';' {
            pending_unbraced_ctrl = false;
            bpos += 1;
            continue;
        }

        // Skip `else` branches completely so checks inside `else` are never treated as unconditional.
        if brace_depth == 0
            && bbytes[bpos..].starts_with(b"else")
            && (bpos == 0 || !is_ident_byte(bbytes[bpos - 1]))
            && bbytes
                .get(bpos + 4)
                .is_some_and(|&nb| nb.is_ascii_whitespace() || nb == b'{')
        {
            pending_unbraced_ctrl = true;
            bpos += 4;
            continue;
        }

        let is_if = brace_depth == 0
            && bbytes[bpos..].starts_with(b"if")
            && (bpos == 0 || !is_ident_byte(bbytes[bpos - 1]))
            && bbytes
                .get(bpos + 2)
                .is_some_and(|&nb| nb.is_ascii_whitespace() || nb == b'(');
        if !is_if {
            bpos += 1;
            continue;
        }

        let mut cur = bpos + 2;
        while cur < bbytes.len() && bbytes[cur].is_ascii_whitespace() {
            cur += 1;
        }
        if cur >= bbytes.len() || bbytes[cur] != b'(' {
            bpos += 2;
            continue;
        }
        let Some(c_close) = find_matching_paren_in_src(&clean_body, cur) else {
            break;
        };

        // If we are inside an unbraced wrapping `if (strict) ...`, skip this nested `if`!
        if pending_unbraced_ctrl {
            bpos = c_close + 1;
            continue;
        }

        let cond = clean_body[cur + 1..c_close].trim();
        let mut after_pos = c_close + 1;
        while after_pos < bbytes.len() && bbytes[after_pos].is_ascii_whitespace() {
            after_pos += 1;
        }
        if after_pos >= bbytes.len() {
            break;
        }

        if bbytes[after_pos] == b'{' {
            let Some(blk_close) = find_matching_brace_in_src(&clean_body, after_pos) else {
                break;
            };
            let block_body = clean_body[after_pos + 1..blk_close].trim();
            if parse_literal_bool_return(block_body) == Some(false)
                && let Some(reject_cs) = eval_char_pred(cond, &char_expr)
            {
                let keep = MapleCharSet128::ALL.difference(reject_cs);
                allowed = allowed.intersect(keep);
                found_check = true;
            }
            // Always jump PAST the `{ ... }` block so any nested `if` inside a wrapping
            // `if (strict) { if (!isalnum(s[i])) return false; }` is NEVER inspected!
            bpos = blk_close + 1;
            continue;
        }

        // Unbraced single statement after `if (...)`:
        if let Some(semi_rel) = bbytes[after_pos..].iter().position(|&x| x == b';') {
            let semi_pos = after_pos + semi_rel;
            let stmt = clean_body[after_pos..semi_pos].trim();
            // Reject nested `if (strict) if (!isalnum(s[i])) return false;`!
            if !stmt.starts_with("if")
                && !stmt.contains('{')
                && parse_literal_bool_return(stmt) == Some(false)
                && let Some(reject_cs) = eval_char_pred(cond, &char_expr)
            {
                let keep = MapleCharSet128::ALL.difference(reject_cs);
                allowed = allowed.intersect(keep);
                found_check = true;
                bpos = semi_pos + 1;
                continue;
            }
        }
        // This `if` did not immediately return false — treat its body as a wrapping conditional!
        pending_unbraced_ctrl = true;
        bpos = after_pos;
    }

    if found_check && allowed != MapleCharSet128::ALL && !allowed.is_empty() {
        Some((p_idx, allowed))
    } else {
        None
    }
}

fn extract_python_universal_char_loop(
    fn_src: &str,
    fn_start_byte: u32,
    param_names: &[String],
) -> Option<(usize, MapleCharSet128, u32, u32)> {
    let lines: Vec<(usize, &str)> = {
        let mut out = Vec::new();
        let mut off = 0usize;
        for line in fn_src.split_inclusive('\n') {
            out.push((off, line));
            off += line.len();
        }
        out
    };

    for (li, &(line_off, raw_line)) in lines.iter().enumerate() {
        let indent = raw_line.len() - raw_line.trim_start().len();
        let trimmed = raw_line.trim();
        let Some(rest) = trimmed.strip_prefix("for ") else {
            continue;
        };
        let Some((c_var_raw, target_raw)) = rest.split_once(" in ") else {
            continue;
        };
        let c_var = c_var_raw.trim();
        // Strip inline `# ...` comment on the `for` header line cleanly.
        let target_no_comment = target_raw.split('#').next().unwrap_or(target_raw).trim();
        let target = target_no_comment.trim_end_matches(':').trim();
        let Some(p_idx) = match_param_index(target, param_names) else {
            continue;
        };
        if c_var.is_empty() || !c_var.bytes().all(is_ident_byte) {
            continue;
        }

        // Collect all lines belonging to this Python loop body (`indent > loop indent`),
        // preserving exact indentation so nested `if strict:` blocks are NEVER misread!
        let mut body_end = line_off + raw_line.len();
        let mut body_lines: Vec<(usize, &str)> = Vec::new();
        for &(boff, bline) in &lines[li + 1..] {
            let bt = bline.trim();
            if bt.is_empty() || bt.starts_with('#') {
                body_end = boff + bline.len();
                continue;
            }
            let bindent = bline.len() - bline.trim_start().len();
            if bindent <= indent {
                break;
            }
            body_lines.push((bindent, bt));
            body_end = boff + bline.len();
        }

        let Some(&(top_body_indent, _)) = body_lines.first() else {
            continue;
        };

        let body_joined: String = body_lines
            .iter()
            .map(|(_, l)| *l)
            .collect::<Vec<_>>()
            .join("\n");
        let clean_body = strip_comments_for_analysis(&body_joined, "python");
        if loop_body_contains_unsafe_control_flow(&clean_body) {
            continue;
        }

        let mut allowed = MapleCharSet128::ALL;
        let mut found_check = false;
        for (bi, &(bindent, bt)) in body_lines.iter().enumerate() {
            // Soundness (3B): ONLY inspect `if` statements at the EXACT top-level indentation
            // of the loop body (`bindent == top_body_indent`)!
            if bindent != top_body_indent {
                continue;
            }
            if let Some(after_if) = bt.strip_prefix("if ") {
                let (cond, inline_raw) = match after_if.split_once(':') {
                    Some((c, s)) => (c.trim(), s.trim()),
                    None => continue,
                };
                let inline_stmt = inline_raw.split('#').next().unwrap_or(inline_raw).trim();
                let is_direct_return_false = if !inline_stmt.is_empty() {
                    parse_literal_bool_return(inline_stmt) == Some(false)
                } else if let Some(&(next_indent, next_bt)) = body_lines.get(bi + 1) {
                    let next_clean = next_bt.split('#').next().unwrap_or(next_bt).trim();
                    let following_is_same_block = body_lines
                        .get(bi + 2)
                        .is_some_and(|&(ind2, _)| ind2 > top_body_indent);
                    next_indent > top_body_indent
                        && !following_is_same_block
                        && parse_literal_bool_return(next_clean) == Some(false)
                } else {
                    false
                };
                if is_direct_return_false && let Some(reject_cs) = eval_char_pred(cond, c_var) {
                    allowed = allowed.intersect(MapleCharSet128::ALL.difference(reject_cs));
                    found_check = true;
                }
            }
        }
        if found_check && allowed != MapleCharSet128::ALL && !allowed.is_empty() {
            let loop_start_abs = fn_start_byte.saturating_add(line_off as u32);
            let loop_end_abs = fn_start_byte.saturating_add(body_end as u32);
            return Some((p_idx, allowed, loop_start_abs, loop_end_abs));
        }
    }

    None
}

/// Evaluates a single-character boolean predicate expression over `c_var`, returning the EXACT
/// set of ASCII bytes in `0..128` for which `expr` evaluates to **TRUE** (or `None` if unknown).
fn eval_char_pred(raw: &str, c_var: &str) -> Option<MapleCharSet128> {
    let expr = strip_outer_parens_local(raw.trim());
    if expr.is_empty() {
        return None;
    }

    // 1. Lowest precedence: logical OR (`||`, ` or `)
    if let Some((lhs, rhs)) =
        split_top_level_binop(expr, "||").or_else(|| split_top_level_word_op(expr, "or"))
    {
        return Some(eval_char_pred(lhs, c_var)?.union(eval_char_pred(rhs, c_var)?));
    }

    // 2. Next precedence: logical AND (`&&`, ` and `)
    if let Some((lhs, rhs)) =
        split_top_level_binop(expr, "&&").or_else(|| split_top_level_word_op(expr, "and"))
    {
        return Some(eval_char_pred(lhs, c_var)?.intersect(eval_char_pred(rhs, c_var)?));
    }

    // 3. Unary logical NOT (`!`, `not `)
    if let Some(rest) = expr.strip_prefix('!')
        && !rest.starts_with('=')
    {
        let inner = eval_char_pred(rest, c_var)?;
        return Some(MapleCharSet128::ALL.difference(inner));
    }
    if let Some(rest) = expr.strip_prefix("not ") {
        let inner = eval_char_pred(rest, c_var)?;
        return Some(MapleCharSet128::ALL.difference(inner));
    }

    // 4. Builtin char-class predicates (`isalnum(c)`, `c.isalnum()`, `Character.isLetterOrDigit(c)`, etc.)
    if let Some(cs) = eval_builtin_char_class_pred(expr, c_var) {
        return Some(cs);
    }

    // 5. Python / JS membership (`c in "abc"`, `c not in "abc"`)
    if let Some((lhs, rhs)) = split_top_level_word_op(expr, "not in")
        && strip_char_casts(lhs) == c_var
        && let Some(lit) = extract_quoted_str_arg(rhs)
    {
        let bytes = unescape_literal_bytes(&lit);
        return Some(MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(&bytes)));
    }
    if let Some((lhs, rhs)) = split_top_level_word_op(expr, "in")
        && strip_char_casts(lhs) == c_var
        && let Some(lit) = extract_quoted_str_arg(rhs)
    {
        let bytes = unescape_literal_bytes(&lit);
        return Some(MapleCharSet128::from_bytes(&bytes));
    }

    // 6. Python chained comparison `'a' <= c <= 'z'`
    if let Some(cs) = eval_chained_char_range(expr, c_var) {
        return Some(cs);
    }

    // 7. Binary comparison (`==`, `===`, `!=`, `!==`, `<=`, `>=`, `<`, `>`)
    for op in ["===", "!==", "==", "!=", "<=", ">=", "<", ">"] {
        if let Some((lhs, rhs)) = split_top_level_binop(expr, op) {
            let l = strip_char_casts(lhs);
            let r = strip_char_casts(rhs);
            if l == c_var
                && let Some(b) = parse_ascii_char_literal(r)
            {
                return Some(charset_for_cmp(op, b, false));
            }
            if r == c_var
                && let Some(b) = parse_ascii_char_literal(l)
            {
                return Some(charset_for_cmp(op, b, true));
            }
        }
    }

    None
}

fn strip_char_casts(s: &str) -> &str {
    let mut cur = strip_outer_parens_local(s.trim());
    for cast in [
        "(unsigned char)",
        "(char)",
        "(int)",
        "(unsigned int)",
        "(uint8_t)",
    ] {
        if let Some(rest) = cur.strip_prefix(cast) {
            cur = strip_outer_parens_local(rest.trim());
        }
    }
    cur
}

fn eval_builtin_char_class_pred(expr: &str, c_var: &str) -> Option<MapleCharSet128> {
    // Method form: `c.isalnum()`, `c.is_ascii_alphanumeric()`, etc.
    if let Some((recv, rest)) = expr.split_once('.')
        && strip_char_casts(recv) == c_var
        && let Some(method) = rest.strip_suffix("()")
    {
        return char_class_from_name(method.trim());
    }
    // Call form: `isalnum((unsigned char)c)`, `Character.isLetterOrDigit(c)`, `ctype_alnum(c)`
    if let Some(open) = expr.find('(')
        && expr.ends_with(')')
    {
        let callee = expr[..open].trim();
        let arg = strip_char_casts(&expr[open + 1..expr.len() - 1]);
        if arg == c_var {
            let leaf = callee.rsplit(['.', ':']).next().unwrap_or(callee).trim();
            return char_class_from_name(leaf);
        }
    }
    None
}

fn char_class_from_name(name: &str) -> Option<MapleCharSet128> {
    match name {
        "isalnum"
        | "ctype_alnum"
        | "isLetterOrDigit"
        | "IsLetterOrDigit"
        | "is_ascii_alphanumeric"
        | "is_alphanumeric" => Some(MapleCharSet128::alnum()),
        "isalpha"
        | "ctype_alpha"
        | "isLetter"
        | "IsLetter"
        | "is_ascii_alphabetic"
        | "is_alphabetic" => Some(MapleCharSet128::alpha()),
        "isdigit" | "isdecimal" | "isnumeric" | "ctype_digit" | "isDigit" | "IsDigit"
        | "is_ascii_digit" | "is_numeric" => Some(MapleCharSet128::digits()),
        "isxdigit" | "ctype_xdigit" | "is_ascii_hexdigit" => Some(MapleCharSet128::hex()),
        "islower" | "ctype_lower" | "isLowerCase" | "IsLower" | "is_ascii_lowercase" => {
            Some(MapleCharSet128::from_range(b'a', b'z'))
        }
        "isupper" | "ctype_upper" | "isUpperCase" | "IsUpper" | "is_ascii_uppercase" => {
            Some(MapleCharSet128::from_range(b'A', b'Z'))
        }
        _ => None,
    }
}

fn parse_ascii_char_literal(s: &str) -> Option<u8> {
    let t = s.trim();
    if let Some(inner) = t
        .strip_prefix('\'')
        .and_then(|x| x.strip_suffix('\''))
        .or_else(|| t.strip_prefix('"').and_then(|x| x.strip_suffix('"')))
    {
        let unesc = unescape_literal_bytes(inner);
        if unesc.len() == 1 && unesc[0] < 128 {
            return Some(unesc[0]);
        }
    }
    if let Some(rest) = t.strip_prefix("b'").and_then(|x| x.strip_suffix('\'')) {
        let unesc = unescape_literal_bytes(rest);
        if unesc.len() == 1 && unesc[0] < 128 {
            return Some(unesc[0]);
        }
    }
    if let Ok(n) = t.parse::<u8>()
        && n < 128
    {
        return Some(n);
    }
    None
}

fn charset_for_cmp(op: &str, val: u8, flipped: bool) -> MapleCharSet128 {
    let eff_op = if !flipped {
        op
    } else {
        match op {
            "<" => ">",
            "<=" => ">=",
            ">" => "<",
            ">=" => "<=",
            other => other,
        }
    };
    match eff_op {
        "==" | "===" => MapleCharSet128::from_bytes(&[val]),
        "!=" | "!==" => MapleCharSet128::ALL.difference(MapleCharSet128::from_bytes(&[val])),
        "<=" => MapleCharSet128::from_range(0, val),
        "<" => {
            if val == 0 {
                MapleCharSet128::EMPTY
            } else {
                MapleCharSet128::from_range(0, val - 1)
            }
        }
        ">=" => MapleCharSet128::from_range(val, 127),
        ">" => {
            if val >= 127 {
                MapleCharSet128::EMPTY
            } else {
                MapleCharSet128::from_range(val + 1, 127)
            }
        }
        _ => MapleCharSet128::ALL,
    }
}

fn eval_chained_char_range(expr: &str, c_var: &str) -> Option<MapleCharSet128> {
    let (left_part, rest) = split_top_level_binop(expr, "<=")?;
    let (mid_part, right_part) = split_top_level_binop(rest, "<=")?;
    if strip_char_casts(mid_part) != c_var {
        return None;
    }
    let lo = parse_ascii_char_literal(left_part)?;
    let hi = parse_ascii_char_literal(right_part)?;
    if lo <= hi {
        Some(MapleCharSet128::from_range(lo, hi))
    } else {
        Some(MapleCharSet128::EMPTY)
    }
}

fn split_top_level_binop<'a>(s: &'a str, op: &str) -> Option<(&'a str, &'a str)> {
    let bytes = s.as_bytes();
    let op_bytes = op.as_bytes();
    let mut depth = 0i32;
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    let mut i = 0usize;
    while i + op_bytes.len() <= bytes.len() {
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
        if b >= 0x80 {
            i += 1;
            continue;
        }
        match b {
            b'\'' | b'"' | b'`' => {
                in_str = Some(b);
                i += 1;
                continue;
            }
            b'(' | b'[' | b'{' => {
                depth += 1;
                i += 1;
                continue;
            }
            b')' | b']' | b'}' => {
                depth -= 1;
                i += 1;
                continue;
            }
            _ => {}
        }
        if depth == 0 && &bytes[i..i + op_bytes.len()] == op_bytes {
            // Avoid matching `<` inside `<=` or `=` inside `==`/`===`/`!=`
            let prev = i.checked_sub(1).map(|p| bytes[p]);
            let next = bytes.get(i + op_bytes.len()).copied();
            let boundary_conflict = (op.len() == 1
                && matches!(op.as_bytes()[0], b'<' | b'>')
                && next == Some(b'='))
                || (op == "==" && (prev == Some(b'=') || prev == Some(b'!') || next == Some(b'=')))
                || (op == "!=" && next == Some(b'='));
            if !boundary_conflict {
                let lhs = s[..i].trim();
                let rhs = s[i + op_bytes.len()..].trim();
                if !lhs.is_empty() && !rhs.is_empty() {
                    return Some((lhs, rhs));
                }
            }
        }
        i += 1;
    }
    None
}

fn split_top_level_word_op<'a>(s: &'a str, word: &str) -> Option<(&'a str, &'a str)> {
    let bytes = s.as_bytes();
    let wbytes = word.as_bytes();
    let mut depth = 0i32;
    let mut in_str: Option<u8> = None;
    let mut esc = false;
    let mut i = 0usize;
    while i + wbytes.len() <= bytes.len() {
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
        if b >= 0x80 {
            i += 1;
            continue;
        }
        match b {
            b'\'' | b'"' | b'`' => {
                in_str = Some(b);
                i += 1;
                continue;
            }
            b'(' | b'[' | b'{' => {
                depth += 1;
                i += 1;
                continue;
            }
            b')' | b']' | b'}' => {
                depth -= 1;
                i += 1;
                continue;
            }
            _ => {}
        }
        if depth == 0 && &bytes[i..i + wbytes.len()] == wbytes {
            let left_ok = i > 0 && bytes[i - 1].is_ascii_whitespace();
            let right_ok =
                i + wbytes.len() < bytes.len() && bytes[i + wbytes.len()].is_ascii_whitespace();
            if left_ok && right_ok {
                let lhs = s[..i].trim();
                let rhs = s[i + wbytes.len()..].trim();
                if !lhs.is_empty() && !rhs.is_empty() {
                    return Some((lhs, rhs));
                }
            }
        }
        i += 1;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn html_output_or_rendering_call_general_theorem() {
        // Pure non-output calls / parsers / disk writers / domain constructors MUST NOT fire
        // zero-catalog HTML proving (with ZERO framework/library names hardcoded!).
        for (callee, method, recv, lang) in [
            ("SolvedDependency", "SolvedDependency", "", "python"),
            ("new HtmlTagProcessor", "HtmlTagProcessor", "", "php"),
            ("HtmlParser", "HtmlParser", "", "python"),
            ("xml_parse", "xml_parse", "", "php"),
            ("parser.parse", "parse", "parser", "python"),
            ("dispatch_hook", "dispatch_hook", "", "php"),
            ("bus.emit", "emit", "bus", "javascript"),
            ("events.dispatch", "dispatch", "events", "typescript"),
            ("fwrite", "fwrite", "", "php"),
            ("write_file", "write_file", "", "python"),
            ("fs.writeFileSync", "writeFileSync", "fs", "javascript"),
            ("errors.append", "append", "errors", "python"),
        ] {
            assert!(
                !is_html_output_or_rendering_call(callee, method, recv, "", 1, lang),
                "expected non-rendering call ({callee}, {method}) to be excluded"
            );
        }

        // Rendering / DOM / HTTP response helpers (including `new Response(...)`) MUST stay active!
        for (callee, method, recv, lang) in [
            ("new Response", "Response", "", "typescript"),
            ("render_html", "render_html", "", "python"),
            ("send_html", "send_html", "", "python"),
            ("mountHtml", "mountHtml", "", "javascript"),
            ("mountFragment", "mountFragment", "", "javascript"),
            ("RenderHtml", "RenderHtml", "", "typescript"),
            ("ui.display_panel", "display_panel", "ui", "javascript"),
            ("res.send", "send", "res", "javascript"),
            ("response.write", "write", "response", "python"),
            (
                "el.insertAdjacentHTML",
                "insertAdjacentHTML",
                "el",
                "javascript",
            ),
        ] {
            assert!(
                is_html_output_or_rendering_call(callee, method, recv, "", 1, lang),
                "expected rendering/output call ({callee}, {method}) to stay active"
            );
        }
    }

    #[test]
    fn universal_vs_existential_char_loop_validator_soundness() {
        let params = vec!["s".to_string()];
        // Multi-byte UTF-8 characters (`—`, `’`, `→`, `¤`, `👋`, `日本語`) MUST NEVER panic!
        let universal_c = r#"
// Validate digits — safe’s arrow → ¤ 👋 日本語
bool only_digits(const char *s) {
    const char *msg = "hello — ’ → ¤ 👋 日本語";
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] < '0' || s[i] > '9') return false;
    }
    return true;
}
"#;
        let (p, cs, _, _) = extract_universal_char_loop_validator(universal_c, 0, "c", &params)
            .expect("universal digit loop with UTF-8 comments/strings must be summarized");
        assert_eq!(p, 0);
        assert_eq!(cs, MapleCharSet128::digits());

        // Existential `any` loop (`return true` inside loop) MUST NEVER be summarized!
        let existential_c = r#"
bool has_any_digit(const char *s) {
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] >= '0' && s[i] <= '9') return true;
    }
    return false;
}
"#;
        assert!(
            extract_universal_char_loop_validator(existential_c, 0, "c", &params).is_none(),
            "existential loop returning true inside loop MUST be rejected"
        );

        // Loop with `break` MUST NEVER be summarized!
        let break_c = r#"
bool broken_check(const char *s) {
    for (int i = 0; s[i] != '\0'; i++) {
        if (s[i] == 'a') break;
        if (!isalnum(s[i])) return false;
    }
    return true;
}
"#;
        assert!(
            extract_universal_char_loop_validator(break_c, 0, "c", &params).is_none(),
            "loop containing break MUST be rejected"
        );

        // Red-Team 3B bypasses: `i = 1`, `i += 2`, `continue`, nested `if (strict)` MUST ALL be rejected!
        for (label, bad_c) in [
            (
                "init_one",
                "bool f(const char *s) { for (int i = 1; s[i] != '\\0'; i++) { if (!isalnum(s[i])) return false; } return true; }",
            ),
            (
                "step_two",
                "bool f(const char *s) { for (int i = 0; s[i] != '\\0'; i += 2) { if (!isalnum(s[i])) return false; } return true; }",
            ),
            (
                "continue_skip",
                "bool f(const char *s) { for (int i = 0; s[i] != '\\0'; i++) { if (i == 0) continue; if (!isalnum(s[i])) return false; } return true; }",
            ),
            (
                "nested_braced_if",
                "bool f(const char *s) { for (int i = 0; s[i] != '\\0'; i++) { if (strict) { if (!isalnum(s[i])) return false; } } return true; }",
            ),
            (
                "nested_unbraced_if",
                "bool f(const char *s) { for (int i = 0; s[i] != '\\0'; i++) { if (strict) if (!isalnum(s[i])) return false; } return true; }",
            ),
            (
                "partial_bound",
                "bool f(const char *s) { for (int i = 0; i < 4; i++) { if (!isalnum(s[i])) return false; } return true; }",
            ),
        ] {
            assert!(
                extract_universal_char_loop_validator(bad_c, 0, "c", &params).is_none(),
                "Red-Team 3B bypass `{label}` MUST be rejected"
            );
        }

        // R1 adversarial bypasses: `char c = s.charAt(0);` (always index 0) and
        // `char c = (s[i] == '\'') ? 'a' : s[i];` (masking `'`) MUST be rejected, while
        // exact `char c = s.charAt(i);` is accepted!
        let bad_char_at_zero = r#"
boolean f(String s) {
    for (int i = 0; i < s.length(); i++) {
        char c = s.charAt(0);
        if (!Character.isLetterOrDigit(c)) return false;
    }
    return true;
}
"#;
        assert!(
            extract_universal_char_loop_validator(bad_char_at_zero, 0, "java", &params).is_none(),
            "R1 bypass `s.charAt(0)` MUST be rejected"
        );
        let bad_ternary_mask = r#"
bool f(const char *s) {
    for (int i = 0; s[i] != '\0'; i++) {
        char c = (s[i] == '\'') ? 'a' : s[i];
        if (!isalnum(c)) return false;
    }
    return true;
}
"#;
        assert!(
            extract_universal_char_loop_validator(bad_ternary_mask, 0, "c", &params).is_none(),
            "R1 bypass ternary masking `'` MUST be rejected"
        );
        let good_char_at_i = r#"
boolean f(String s) {
    for (int i = 0; i < s.length(); i++) {
        char c = s.charAt(i);
        if (!Character.isLetterOrDigit(c)) return false;
    }
    return true;
}
"#;
        let (gp, gcs, _, _) =
            extract_universal_char_loop_validator(good_char_at_i, 0, "java", &params)
                .expect("exact `char c = s.charAt(i);` must be accepted");
        assert_eq!(gp, 0);
        assert_eq!(gcs, MapleCharSet128::alnum());

        // Python nested `if strict:` MUST be rejected!
        let py_nested = r#"
def bad_py(s):
    for c in s:
        if strict:
            if not c.isdigit():
                return False
    return True
"#;
        assert!(
            extract_universal_char_loop_validator(py_nested, 0, "python", &params).is_none(),
            "Python loop with nested conditional check MUST be rejected"
        );
    }

    #[test]
    fn red_team_3a_3c_3d_validator_unit_checks() {
        // 3C: De Morgan branch-mode flipping
        assert_eq!(flip_branch_mode(BranchMode::Both), BranchMode::Both);
        assert_eq!(
            flip_branch_mode(BranchMode::TrueOnly),
            BranchMode::FalseOnly
        );
        assert_eq!(
            flip_branch_mode(BranchMode::FalseOnly),
            BranchMode::TrueOnly
        );

        // 3D: PHP `preg_match(...) !== false` MUST be rejected (`0 !== false` is TRUE!); `=== 1` accepted
        let php_params = vec!["$p".to_string()];
        assert!(
            extract_single_expr_regex_return(
                "preg_match('/^[0-9]+$/D', $p) !== false",
                "php",
                &php_params
            )
            .is_none(),
            "PHP preg_match !== false MUST be rejected"
        );
        assert!(
            extract_single_expr_regex_return(
                "preg_match('/^[0-9]+$/D', $p) !== 0",
                "php",
                &php_params
            )
            .is_none(),
            "PHP preg_match !== 0 MUST be rejected"
        );
        let (_, fact) = extract_single_expr_regex_return(
            "preg_match('/^[0-9]+$/D', $p) === 1",
            "php",
            &php_params,
        )
        .expect("PHP preg_match === 1 must be accepted");
        assert_eq!(fact.charset_on_true, MapleCharSet128::digits());

        // 3A: Canonicalized path containment soundness
        let path_params = vec!["$base".to_string(), "$p".to_string()];
        // Missing trailing directory separator -> REJECTED!
        let no_slash_php = r#"
function in_root($base, $p) {
    $realBase = realpath($base);
    $realPath = realpath($base . '/' . $p);
    return $realPath !== false && strncmp($realPath, $realBase, strlen($realBase)) === 0;
}
"#;
        assert!(
            extract_canonicalized_path_return(
                no_slash_php,
                "$realPath !== false && strncmp($realPath, $realBase, strlen($realBase)) === 0",
                "php",
                &path_params
            )
            .is_none(),
            "realpath + strncmp WITHOUT trailing separator MUST be rejected"
        );
        // PHP loose `== 0` -> REJECTED!
        let loose_php = r#"
function in_root($base, $p) {
    $realBase = realpath($base);
    $realPath = realpath($base . '/' . $p);
    $prefix = $realBase . DIRECTORY_SEPARATOR;
    return $realPath !== false && strncmp($realPath, $prefix, strlen($prefix)) == 0;
}
"#;
        assert!(
            extract_canonicalized_path_return(
                loose_php,
                "$realPath !== false && strncmp($realPath, $prefix, strlen($prefix)) == 0",
                "php",
                &path_params
            )
            .is_none(),
            "PHP loose strncmp == 0 MUST be rejected"
        );
        // Strict `DIRECTORY_SEPARATOR` + `=== 0` -> ACCEPTED!
        let safe_php = r#"
function in_root($base, $p) {
    $realBase = realpath($base);
    $realPath = realpath($base . '/' . $p);
    $prefix = $realBase . DIRECTORY_SEPARATOR;
    return $realPath !== false && strncmp($realPath, $prefix, strlen($prefix)) === 0;
}
"#;
        let (p_idx, p_fact) = extract_canonicalized_path_return(
            safe_php,
            "$realPath !== false && strncmp($realPath, $prefix, strlen($prefix)) === 0",
            "php",
            &path_params,
        )
        .expect("realpath + DIRECTORY_SEPARATOR + strict === 0 must be accepted");
        assert_eq!(p_idx, 1);
        assert_eq!(p_fact.clear_haz_on_true, HAZ_PATH);

        // R2 adversarial bypasses:
        // 1. Reassigned `$prefix` removing trailing separator MUST be rejected!
        let reassigned_prefix_php = r#"
function in_root($base, $p) {
    $realBase = realpath($base);
    $realPath = realpath($base . '/' . $p);
    $prefix = $realBase . DIRECTORY_SEPARATOR;
    $prefix = $realBase;
    return $realPath !== false && strncmp($realPath, $prefix, strlen($prefix)) === 0;
}
"#;
        assert!(
            extract_canonicalized_path_return(
                reassigned_prefix_php,
                "$realPath !== false && strncmp($realPath, $prefix, strlen($prefix)) === 0",
                "php",
                &path_params
            )
            .is_none(),
            "R2 bypass: reassigned $prefix without trailing separator MUST be rejected"
        );
        // 2. Reassigned `$realPath = $p;` after `realpath` MUST be rejected!
        let reassigned_real_php = r#"
function in_root($base, $p) {
    $realBase = realpath($base);
    $realPath = realpath($base . '/' . $p);
    $realPath = $p;
    $prefix = $realBase . DIRECTORY_SEPARATOR;
    return $realPath !== false && strncmp($realPath, $prefix, strlen($prefix)) === 0;
}
"#;
        assert!(
            extract_canonicalized_path_return(
                reassigned_real_php,
                "$realPath !== false && strncmp($realPath, $prefix, strlen($prefix)) === 0",
                "php",
                &path_params
            )
            .is_none(),
            "R2 bypass: reassigned $realPath MUST invalidate canonicalization"
        );
        // 3. `$realPath === $p || str_starts_with($realPath, $prefix)` (`$p = "/etc/passwd"`) MUST be rejected!
        let eq_attacker_php = r#"
function in_root($base, $p) {
    $realBase = realpath($base);
    $realPath = realpath($base . '/' . $p);
    $prefix = $realBase . DIRECTORY_SEPARATOR;
    return $realPath !== false && ($realPath === $p || str_starts_with($realPath, $prefix));
}
"#;
        assert!(
            extract_canonicalized_path_return(
                eq_attacker_php,
                "$realPath !== false && ($realPath === $p || str_starts_with($realPath, $prefix))",
                "php",
                &path_params
            )
            .is_none(),
            "R2 bypass: `$realPath === $p || str_starts_with(...)` MUST be rejected"
        );
        // 4. Legitimate `$realPath === $realBase || str_starts_with($realPath, $prefix)` IS accepted!
        let eq_base_php = r#"
function in_root($base, $p) {
    $realBase = realpath($base);
    $realPath = realpath($base . '/' . $p);
    $prefix = $realBase . DIRECTORY_SEPARATOR;
    return $realPath !== false && ($realPath === $realBase || str_starts_with($realPath, $prefix));
}
"#;
        let (ep, efact) = extract_canonicalized_path_return(
            eq_base_php,
            "$realPath !== false && ($realPath === $realBase || str_starts_with($realPath, $prefix))",
            "php",
            &path_params,
        )
        .expect("legitimate `$realPath === $realBase || str_starts_with($realPath, $prefix)` must be accepted");
        assert_eq!(ep, 1);
        assert_eq!(efact.clear_haz_on_true, HAZ_PATH);

        // Symlink-blind `os.path.abspath` -> REJECTED!
        let py_params = vec!["base".to_string(), "p".to_string()];
        let abspath_py = r#"
def in_root(base, p):
    root = os.path.abspath(base) + os.sep
    cand = os.path.abspath(os.path.join(base, p))
    return cand.startswith(root)
"#;
        assert!(
            extract_canonicalized_path_return(
                abspath_py,
                "cand.startswith(root)",
                "python",
                &py_params
            )
            .is_none(),
            "symlink-blind os.path.abspath MUST be rejected"
        );
    }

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
