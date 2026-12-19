//! Bi-directional Stage 2A pure-assembly 12-class AST vulnerability discovery.

#![forbid(unsafe_code)]

use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use std::time::Instant;

use maple_nn::{MapleNnModel, NnScratch, format_discover_ast_input, rule_id_to_claim};

use crate::engine::FileRecord;
use crate::{Confidence, Finding, Location, RulePack, Severity, sast_remediation};

pub const MAX_DISCOVER_SEQ_LEN: usize = 256;
pub const DEFAULT_DISCOVER_THRESHOLD: f32 = 0.80;
const PARALLEL_THRESHOLD: usize = 4;

/// Exact 12-class discovery schema matching the Colab A100 trainer byte-for-byte.
pub const DISCOVERY_CLASSES: &[(&str, &str, &str)] = &[
    // (class_name, maple_rule_id, cwe_label)
    ("safe", "none", "CWE-0"),                                 // 0
    ("sqli", "maple/sqli", "CWE-89"),                          // 1
    ("xss", "maple/xss", "CWE-79"),                            // 2
    ("path_traversal", "maple/path-traversal", "CWE-22"),      // 3
    ("cmdi_code_exec", "maple/cmdi", "CWE-78"),                // 4
    ("memory_bounds", "maple/buffer-overflow", "CWE-787"),     // 5
    ("null_deref", "maple/null-deref", "CWE-476"),             // 6
    ("memory_lifecycle", "maple/use-after-free", "CWE-416"),   // 7
    ("numeric_state", "maple/int-overflow", "CWE-190"),        // 8
    ("deser_xxe_ssrf", "maple/ssrf", "CWE-918"),               // 9
    ("resource_conc", "maple/resource-exhaustion", "CWE-400"), // 10
    ("crypto_auth", "maple/weak-crypto", "CWE-327"),           // 11
];

#[derive(Clone, Debug)]
pub struct NnDiscoverConfig {
    pub model_path: PathBuf,
    pub threshold: f32,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NnDiscoverStats {
    pub files_scanned: usize,
    pub prompts_evaluated: usize,
    pub elapsed_ms: u64,
    pub findings_emitted: usize,
    pub safe_predictions: usize,
    pub below_threshold: usize,
    pub skipped_existing_claim: usize,
}

impl NnDiscoverStats {
    /// Average wall-clock milliseconds per non-empty prompt evaluated.
    pub fn avg_ms_per_prompt(&self) -> f64 {
        if self.prompts_evaluated == 0 {
            0.0
        } else {
            self.elapsed_ms as f64 / self.prompts_evaluated as f64
        }
    }

    /// Formats a single-line pure-assembly discovery throughput summary.
    pub fn format_telemetry(&self) -> String {
        format!(
            "Maple-NN discover: {} prompt(s) in {} ms ({:.2} ms/prompt) | files={} emitted={} safe={} below_thr={} skipped={}",
            self.prompts_evaluated,
            self.elapsed_ms,
            self.avg_ms_per_prompt(),
            self.files_scanned,
            self.findings_emitted,
            self.safe_predictions,
            self.below_threshold,
            self.skipped_existing_claim
        )
    }
}

/// Runs 12-class neural AST discovery over `(path, lang, src)` tuples, skipping
/// any `(file, class_name)` whose claim family already exists in `findings`.
pub fn apply_nn_discover(
    findings: &mut Vec<Finding>,
    files: &[(&str, &'static str, &str)],
    cfg: &NnDiscoverConfig,
) -> Result<NnDiscoverStats, String> {
    let mut stats = NnDiscoverStats {
        files_scanned: files.len(),
        ..NnDiscoverStats::default()
    };
    if files.is_empty() {
        return Ok(stats);
    }
    let model = MapleNnModel::from_file(&cfg.model_path)
        .map_err(|e| format!("failed to load NN discover model: {e}"))?;
    let n_labels = model.config().num_labels;
    if n_labels != DISCOVERY_CLASSES.len() {
        return Err(format!(
            "NN discover model has num_labels={n_labels}; expected 12"
        ));
    }
    let max_seq = model.config().max_seq_len().clamp(1, MAX_DISCOVER_SEQ_LEN);
    let mut existing: HashMap<String, HashSet<&'static str>> = HashMap::new();
    for f in findings.iter() {
        existing
            .entry(f.location.path.clone())
            .or_default()
            .insert(rule_id_to_claim(&f.rule_id));
    }
    let work: Vec<_> = files
        .iter()
        .enumerate()
        .filter(|(_, (_, _, s))| !s.trim().is_empty())
        .map(|(i, (_, l, s))| (i, format_discover_ast_input(l, s)))
        .collect();
    stats.prompts_evaluated = work.len();
    let started = Instant::now();
    let predictions = classify_batch(&model, max_seq, &work)?;
    stats.elapsed_ms = started.elapsed().as_millis() as u64;
    for ((fi, _), (cls, prob)) in work.iter().zip(predictions) {
        if cls == 0 || cls >= DISCOVERY_CLASSES.len() {
            stats.safe_predictions += 1;
            continue;
        }
        if prob < cfg.threshold {
            stats.below_threshold += 1;
            continue;
        }
        let (path, lang, src) = files[*fi];
        let class = DISCOVERY_CLASSES[cls];
        if existing.get(path).is_some_and(|c| c.contains(class.0)) {
            stats.skipped_existing_claim += 1;
        } else {
            existing.entry(path.into()).or_default().insert(class.0);
            findings.push(build_finding(path, lang, src, class, prob));
            stats.findings_emitted += 1;
        }
    }
    Ok(stats)
}

pub(crate) fn apply_to_files(
    findings: &mut Vec<Finding>,
    files: &[FileRecord],
    cfg: &NnDiscoverConfig,
) -> Result<NnDiscoverStats, String> {
    let refs: Vec<_> = files
        .iter()
        .map(|f| (f.path.as_str(), f.lang, f.src.as_str()))
        .collect();
    apply_nn_discover(findings, &refs, cfg)
}

struct DiscoverSlot {
    label: AtomicUsize,
    prob_bits: AtomicU32,
}

/// Returns work indices sorted by prompt byte-length descending (LPT scheduling)
/// with ascending index tie-breaking for deterministic dispatch order.
fn lpt_work_order(work: &[(usize, String)]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..work.len()).collect();
    order.sort_unstable_by(|&a, &b| {
        work[b]
            .1
            .len()
            .cmp(&work[a].1.len())
            .then_with(|| a.cmp(&b))
    });
    order
}

fn classify_batch(
    model: &MapleNnModel,
    max_seq: usize,
    work: &[(usize, String)],
) -> Result<Vec<(usize, f32)>, String> {
    if work.is_empty() {
        return Ok(Vec::new());
    }
    let hw = std::thread::available_parallelism().map_or(1, usize::from);
    let workers = if work.len() >= PARALLEL_THRESHOLD {
        hw
    } else {
        1
    }
    .min(work.len());
    if workers <= 1 {
        let mut out = vec![(0usize, 0.0_f32); work.len()];
        let mut sc: NnScratch = model.new_scratch(max_seq);
        for (slot, (_, prompt)) in work.iter().enumerate() {
            let res = model
                .classify_text(prompt, &mut sc)
                .map_err(|e| format!("NN discover failed: {e}"))?;
            let prob = res.class_probs().get(res.label).copied().unwrap_or(0.0);
            out[slot] = (res.label, prob);
        }
        return Ok(out);
    }

    let order = lpt_work_order(work);
    let slots: Vec<DiscoverSlot> = (0..work.len())
        .map(|_| DiscoverSlot {
            label: AtomicUsize::new(0),
            prob_bits: AtomicU32::new(0),
        })
        .collect();
    let next = AtomicUsize::new(0);
    let errors: Vec<Result<(), String>> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..workers)
            .map(|_| {
                let next_ref = &next;
                let order_ref = &order;
                let slots_ref = &slots;
                s.spawn(move || {
                    let mut sc: NnScratch = model.new_scratch(max_seq);
                    loop {
                        let pos = next_ref.fetch_add(1, Ordering::Relaxed);
                        if pos >= order_ref.len() {
                            return Ok(());
                        }
                        let slot = order_ref[pos];
                        let res = model
                            .classify_text(&work[slot].1, &mut sc)
                            .map_err(|e| format!("NN discover failed: {e}"))?;
                        let prob = res.class_probs().get(res.label).copied().unwrap_or(0.0);
                        slots_ref[slot].label.store(res.label, Ordering::Relaxed);
                        slots_ref[slot]
                            .prob_bits
                            .store(prob.to_bits(), Ordering::Relaxed);
                    }
                })
            })
            .collect();
        hs.into_iter()
            .map(|h| {
                h.join()
                    .unwrap_or_else(|_| Err("NN discover worker panicked".into()))
            })
            .collect()
    });
    for res in errors {
        res?;
    }
    Ok(slots
        .into_iter()
        .map(|slot| {
            (
                slot.label.into_inner(),
                f32::from_bits(slot.prob_bits.into_inner()),
            )
        })
        .collect())
}

fn build_finding(
    path: &str,
    lang: &'static str,
    src: &str,
    class: (&str, &str, &str),
    prob: f32,
) -> Finding {
    let (class_name, rule_id, cwe) = class;
    let lookup = if rule_id == "maple/weak-crypto" {
        "maple/weak-cipher"
    } else {
        rule_id
    };
    let meta = maple_lower::all_sast_rules()
        .iter()
        .find(|r| r.id == lookup);
    let (location, snippet) = first_executable_location(path, src);
    let message = format!(
        "Neural AST discovery: potential {class_name} ({cwe}) [Maple-NN-Discover: class={class_name}, p={prob:.3}]"
    );
    let remediation = meta.map_or("Validate and sanitize untrusted input before use.", |m| {
        sast_remediation(m.rule_id)
    });
    Finding {
        rule_id: rule_id.into(),
        rule_name: meta.map_or(class_name, |m| m.name).into(),
        cwe: cwe.into(),
        severity: meta.map_or(Severity::Medium, |m| Severity::from_sast_str(m.severity)),
        confidence: Confidence::Medium,
        pack: RulePack::Sast,
        language: lang,
        location,
        message,
        remediation: remediation.into(),
        snippet,
        trace: Vec::new(),
    }
}

fn first_executable_location(path: &str, src: &str) -> (Location, String) {
    let (mut in_block, mut off) = (false, 0usize);
    let mut fallback: Option<(Location, String)> = None;
    let mk_loc = |ln, start: usize, len: usize| Location {
        path: path.into(),
        start_line: ln,
        start_col: 1,
        end_line: ln,
        end_col: len as u32 + 1,
        start_byte: start.min(u32::MAX as usize) as u32,
        end_byte: start.saturating_add(len).min(u32::MAX as usize) as u32,
    };
    let mk_snip = |l: &str| {
        let t = l.trim();
        if t.chars().count() <= 220 {
            t.into()
        } else {
            format!("{}...", t.chars().take(217).collect::<String>())
        }
    };
    for (idx, chunk) in src.split_inclusive('\n').enumerate() {
        let line = chunk.trim_end_matches(['\r', '\n']);
        let loc = mk_loc(idx as u32 + 1, off, line.len());
        off += chunk.len();
        fallback.get_or_insert_with(|| (loc.clone(), mk_snip(line)));
        let mut rest = line;
        while let Some(p) = rest.find(if in_block { "*/" } else { "/*" }) {
            if !in_block && !rest[..p].trim().is_empty() {
                break;
            }
            in_block = !in_block;
            rest = &rest[p + 2..];
        }
        let t = rest.trim();
        if !in_block
            && !t.is_empty()
            && !t.starts_with("//")
            && !t.starts_with('#')
            && !t.starts_with("--")
        {
            return (loc, mk_snip(line));
        }
    }
    fallback.unwrap_or_else(|| (mk_loc(1, 0, 0), String::new()))
}

#[cfg(test)]
#[path = "nn_discover_tests.rs"]
mod tests;
