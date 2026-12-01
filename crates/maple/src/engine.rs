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

use std::borrow::Cow;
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
use maple_lower::{LoweredFile, LoweredFunction, link_workspace, lower_file, rule_by_id};
use maple_runtime::{
    SolverScratch, compose_summaries, index_lines, scan_bytes, solve_cfg_summary_only_with_masks,
    solve_cfg_with_masks,
};
use maple_verify::{
    IacFinding, SinkVerdict, all_iac_rules, analyze_iac_file, default_required_charset_for_rule,
    format_witness_chars, verify_bash_sink, verify_html_sink, verify_sql_sink,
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
// Public Entrypoints
// -----------------------------------------------------------------------------

/// Scans a file or directory on disk using Maple's full assembly-powered pipeline.
pub fn scan_path(target: &Path, config: &ScanConfig) -> Result<ScanReport, String> {
    if !target.exists() {
        return Err(format!("scan target does not exist: {}", target.display()));
    }

    let mut paths = Vec::new();
    collect_files(target, config, &mut paths)?;
    paths.sort();

    let mut inputs: Vec<(String, &'static str, String)> = Vec::with_capacity(paths.len());
    for p in paths {
        let Some(lang_name) = Language::name_for_path(&p) else {
            continue;
        };
        if let Some(ref allow) = config.languages
            && !allow
                .iter()
                .any(|a| a.eq_ignore_ascii_case(lang_name) || matches_lang_alias(a, lang_name))
        {
            continue;
        }
        let Ok(meta) = fs::metadata(&p) else {
            continue;
        };
        if meta.len() as usize > config.max_file_bytes {
            continue;
        }
        let Ok(content) = fs::read_to_string(&p) else {
            continue;
        };
        let display_path = format_display_path(target, &p);
        inputs.push((display_path, lang_name, content));
    }

    let target_display = normalize_uri_path(&target.to_string_lossy());
    run_pipeline(&target_display, &inputs, config)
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
        filtered.push((normalize_uri_path(path), *lang_name, src.clone()));
    }
    run_pipeline(target_label, &filtered, config)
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

fn run_pipeline(
    target_label: &str,
    inputs: &[(String, &'static str, String)],
    config: &ScanConfig,
) -> Result<ScanReport, String> {
    let started = Instant::now();
    let mut stats = ScanStats {
        files_scanned: inputs.len(),
        ..ScanStats::default()
    };

    let mut language_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut max_len = 0usize;
    for (_, lang_name, src) in inputs {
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
    let parse_sources: Vec<Cow<'_, str>> = inputs
        .iter()
        .map(|(_, lang_name, src)| {
            if *lang_name == "python" && has_leading_tab(src) {
                Cow::Owned(expand_leading_tabs(src))
            } else {
                Cow::Borrowed(src.as_str())
            }
        })
        .collect();
    let parse_max_len = parse_sources
        .iter()
        .map(|s| s.len())
        .max()
        .unwrap_or(max_len);

    // -------------------------------------------------------------------------
    // Phase 1: Parallel CST Parsing + Assembly Line Indexing + SIMD Prefilter
    //          + Micro-IR Lowering + Unified IaC Property Graph + Optional IR
    // -------------------------------------------------------------------------
    let jobs: Vec<(Language<'static>, &str)> = inputs
        .iter()
        .enumerate()
        .map(|(idx, (_, lang_name, _))| {
            (
                Language::by_name(lang_name).expect("validated Ironoak language"),
                parse_sources[idx].as_ref(),
            )
        })
        .collect();

    let parallel_cfg = ParallelConfig {
        max_workers: config.max_workers,
        limits: limits_for_source(parse_max_len),
        ..ParallelConfig::default()
    };

    let parsed_items: Vec<ParsedFileWork> = parse_polyglot_map(&jobs, parallel_cfg, |idx, res| {
        let (ref path, lang_name, _) = inputs[idx];
        let src = parse_sources[idx].as_ref();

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
                    Some(lower_file(idx as u32, path.clone(), lang_name, &tree))
                } else {
                    None
                };

                let iac_findings =
                    if should_run_iac(lang_name, prefilter_mask, run_cdk, run_docker, run_iac) {
                        analyze_iac_file(lang_name, &tree, src)
                    } else {
                        Vec::new()
                    };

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
    });

    // Collect per-file metadata, lowered files, IaC findings, and optional IR files.
    let mut line_tables: Vec<Vec<u32>> = vec![Vec::new(); inputs.len()];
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
        let (ref path, lang_name, _) = inputs[idx];
        let src = parse_sources[idx].as_ref();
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
    // Phase 2: Cross-File Linking + 3-Pass Assembly CFG & Summary Engine
    // -------------------------------------------------------------------------
    if run_sast && !lowered_files.is_empty() {
        let linked = link_workspace(&mut lowered_files);
        stats.functions_analyzed = linked.total_functions;
        stats.cross_file_edges = linked.summary_edges.len();

        let mut summaries = vec![MapleFuncSummary::default(); linked.total_functions];
        let mut scratch = SolverScratch::new();

        // Pass 1 (Bottom-Up over Tarjan SCC topo_order):
        // Extract per-function algebraic Kleene bit-matrix summaries directly from
        // canonical `func.insts` via `maple_runtime::solve_cfg_summary_only` (zero adapter).
        for &gid in &linked.topo_order {
            let (lf_idx, fn_idx) = linked.func_locations[gid];
            let func = &lowered_files[lf_idx].functions[fn_idx];
            if func.blocks.is_empty() || func.num_vars == 0 {
                continue;
            }

            let mut summary = MapleFuncSummary {
                num_params: func.num_params.min(MAPLE_MAX_PARAMS as u32),
                ..MapleFuncSummary::default()
            };

            let _ = solve_cfg_summary_only_with_masks(
                &func.blocks,
                &func.insts,
                func.num_vars as usize,
                &summaries,
                &func.charset_masks,
                0,
                &mut scratch,
                Some(&mut summary),
            );
            summaries[gid] = summary;
        }

        // Pass 2: Full transitive Kleene bit-matrix closure across arbitrary call depths
        // and mutual recursion via `maple_runtime::compose_summaries`.
        if !linked.summary_edges.is_empty() {
            let _ = compose_summaries(&linked.summary_edges, &mut summaries);
        }

        // Compute workspace call-graph in-degree and per-file explicit entrypoint presence
        // so standalone public library APIs (files with no web route decorators and no
        // callers in the workspace) are analyzed as root API entrypoints while called helpers
        // remain strictly caller-context-sensitive.
        let mut has_caller = vec![false; linked.total_functions];
        for edge in &linked.summary_edges {
            if (edge.callee_idx as usize) < linked.total_functions {
                has_caller[edge.callee_idx as usize] = true;
            }
        }
        let mut file_has_explicit_entrypoint = vec![false; inputs.len()];
        for lf in &lowered_files {
            if lf.functions.iter().any(|f| f.is_entrypoint)
                && (lf.file_id as usize) < file_has_explicit_entrypoint.len()
            {
                file_has_explicit_entrypoint[lf.file_id as usize] = true;
            }
        }

        // Pass 3: Final hit collection across all functions using converged summaries
        // + secondary Ironoak SQL/HTML/Bash AST verification.
        for (gid, &called) in has_caller.iter().enumerate().take(linked.total_functions) {
            let (lf_idx, fn_idx) = linked.func_locations[gid];
            let lf = &lowered_files[lf_idx];
            let func = &lf.functions[fn_idx];
            if func.blocks.is_empty() || func.num_vars == 0 {
                continue;
            }
            let func_insts = &func.insts;

            let file_idx = lf.file_id as usize;
            let (ref path, lang_name, _) = inputs[file_idx];
            let src = parse_sources[file_idx].as_ref();
            let line_offsets = &line_tables[file_idx];

            let allow_library_root_param_hits = !file_has_explicit_entrypoint[file_idx]
                && !called
                && func.num_params > 0
                && is_public_library_api_name(&func.name);

            let Ok(_) = solve_cfg_with_growth(
                &func.blocks,
                func_insts,
                func.num_vars as usize,
                &summaries,
                &func.charset_masks,
                &mut scratch,
                None,
            ) else {
                continue;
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
                            stats.secondary_suppressed += 1;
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
                                stats.secondary_suppressed += 1;
                                suppressed = true;
                            } else {
                                stats.secondary_verified += 1;
                                let detail = if !witness.is_empty() {
                                    format!(
                                        "{context}; witness chars {}",
                                        format_witness_chars(witness)
                                    )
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
                    stats.secondary_suppressed += 1;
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
                    if let Some(&(callee_lf_idx, callee_fn_idx)) =
                        linked.func_locations.get(callee_gid)
                    {
                        let callee_lf = &lowered_files[callee_lf_idx];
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
                            inputs,
                            &line_tables,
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

                if let Some((sec_lang, ctx)) = verified_ctx {
                    message.push_str(&format!(
                        " [verified via Ironoak {} AST: {}]",
                        sec_lang.to_ascii_uppercase(),
                        ctx
                    ));
                }

                findings.push(Finding {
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
                    stats.secondary_suppressed += 1;
                    continue;
                }

                stats.secondary_verified += 1;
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

                findings.push(Finding {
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

        // Convert direct semantic AST findings (weak cipher/hash/PRNG, TLS bypass, insecure cookie, hardcoded secret).
        for lf in &lowered_files {
            let file_idx = lf.file_id as usize;
            let (ref path, lang_name, _) = inputs[file_idx];
            let src = parse_sources[file_idx].as_ref();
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
        let mut file_sources: HashMap<&str, (&str, &[u32])> = HashMap::with_capacity(inputs.len());
        for (idx, (path, _, src)) in inputs.iter().enumerate() {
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
    line_tables: &[Vec<u32>],
) {
    let c_file_idx = callee_lf.file_id as usize;
    let Some((c_path, _, c_src)) = inputs.get(c_file_idx) else {
        return;
    };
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
    let meta = all_iac_rules().iter().find(|r| r.id == iac.rule_id);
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
        _ => false,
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
