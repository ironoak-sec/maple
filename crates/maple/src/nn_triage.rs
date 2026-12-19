//! Pure-assembly CPU neural triage (`maple-nn`) for inconclusive SAST findings.
//!
//! Proven findings carrying `[Maple-VM witness:`, `vs attack=`,
//! `Maple-CEGAR witness`, or `[Maple-VM non-interfering]` always survive
//! untouched. Remaining eligible findings are scored on a tight 29-line focused
//! source window (marking the exact flagged line with `">>> "`) formatted with
//! [`maple_nn::format_ast_sast_input`] using LPT (longest-processing-time-first)
//! lock-free work-stealing and reusable per-worker [`NnScratch`] buffers.

#![forbid(unsafe_code)]

use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use std::time::Instant;

use maple_nn::{MapleNnModel, format_ast_sast_input};

use crate::Finding;
use crate::engine::FileRecord;

const MAX_TRIAGE_SEQ_LEN: usize = 256;
const WINDOW_RADIUS_LINES: usize = 14;
const FOCUS_MARKER: &str = ">>> ";
const PARALLEL_THRESHOLD: usize = 4;
const PROVEN_WITNESS_TAGS: &[&str] = &[
    "[Maple-VM witness:",
    "vs attack=",
    "Maple-CEGAR witness",
    "[Maple-VM non-interfering]",
];

/// Over-approximating memory, numeric, and return-check rules where Stage 2
/// neural triage eliminates abstract-interpretation false positives without
/// overriding deterministic P1 taint/crypto/posture proofs.
const STAGE2_ELIGIBLE_RULES: &[&str] = &[
    "maple/wrong-return-check",
    "maple/unchecked-return",
    "maple/null-deref",
    "maple/int-overflow",
    "maple/buffer-overflow",
    "maple/oob-read",
    "maple/uninitialized-var",
    "maple/improper-init",
    "maple/use-after-free",
    "maple/double-free",
    "maple/invalid-free-offset",
    "maple/memory-leak",
    "maple/resource-leak",
    "maple/resource-exhaustion",
    "maple/reachable-assertion",
    "maple/uncontrolled-allocation",
    "maple/uncontrolled-recursion",
    "maple/div-by-zero",
];

fn is_stage2_bypassed(rule_id: &str, msg: &str) -> bool {
    PROVEN_WITNESS_TAGS.iter().any(|tag| msg.contains(tag))
        || !STAGE2_ELIGIBLE_RULES.contains(&rule_id)
}

/// Configuration controlling optional `MAPLENN1` neural post-triage.
#[derive(Clone, Debug)]
pub struct NnTriageConfig {
    pub model_path: PathBuf,
    pub threshold: f32,
}

/// Telemetry returned by [`apply_nn_triage`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NnTriageStats {
    pub total: usize,
    pub unique_prompts: usize,
    pub elapsed_ms: u64,
    pub proven_kept: usize,
    pub nn_kept: usize,
    pub nn_filtered: usize,
    pub nn_unmatched: usize,
}

impl NnTriageStats {
    /// Average wall-clock milliseconds per unique prompt evaluated.
    pub fn avg_ms_per_prompt(&self) -> f64 {
        if self.unique_prompts == 0 {
            0.0
        } else {
            self.elapsed_ms as f64 / self.unique_prompts as f64
        }
    }

    /// Formats a single-line pure-assembly neural triage throughput summary.
    pub fn format_telemetry(&self) -> String {
        format!(
            "Maple-NN triage: {} unique prompt(s) in {} ms ({:.2} ms/prompt) | total={} proven_kept={} nn_kept={} nn_filtered={} unmatched={}",
            self.unique_prompts,
            self.elapsed_ms,
            self.avg_ms_per_prompt(),
            self.total,
            self.proven_kept,
            self.nn_kept,
            self.nn_filtered,
            self.nn_unmatched
        )
    }
}

/// Scores inconclusive findings with a pure-assembly `MAPLENN1`/`MAPLENN2` classifier.
///
/// Findings whose message already carries a proven witness tag (or whose rule is
/// outside [`STAGE2_ELIGIBLE_RULES`]) are preserved verbatim regardless of
/// `cfg.threshold`. Findings with missing source entries fail open (preserved untagged).
pub fn apply_nn_triage(
    findings: &mut Vec<Finding>,
    sources: &HashMap<String, (String, String)>,
    cfg: &NnTriageConfig,
) -> Result<NnTriageStats, String> {
    let mut stats = NnTriageStats {
        total: findings.len(),
        ..NnTriageStats::default()
    };
    if findings.is_empty() {
        return Ok(stats);
    }

    let model = MapleNnModel::from_file(&cfg.model_path).map_err(|e| {
        format!(
            "failed to load NN model '{}': {e}",
            cfg.model_path.display()
        )
    })?;
    let max_seq = model.config().max_seq_len().clamp(1, MAX_TRIAGE_SEQ_LEN);

    let (unique_prompts, finding_slot, is_proven) = deduplicate_prompts(findings, sources);
    stats.unique_prompts = unique_prompts.len();
    let started = Instant::now();
    let unique_scores = score_prompts(&model, max_seq, &unique_prompts)?;
    stats.elapsed_ms = started.elapsed().as_millis() as u64;

    let mut kept = Vec::with_capacity(findings.len());
    for (idx, mut f) in findings.drain(..).enumerate() {
        if is_proven[idx] {
            stats.proven_kept += 1;
            kept.push(f);
            continue;
        }
        let Some(slot) = finding_slot[idx] else {
            stats.nn_unmatched += 1;
            kept.push(f);
            continue;
        };
        let prob = unique_scores[slot];
        if prob >= cfg.threshold {
            stats.nn_kept += 1;
            f.message.push_str(&format!(" [Maple-NN: p={prob:.3}]"));
            kept.push(f);
        } else {
            stats.nn_filtered += 1;
        }
    }
    *findings = kept;
    Ok(stats)
}

fn deduplicate_prompts(
    findings: &[Finding],
    sources: &HashMap<String, (String, String)>,
) -> (Vec<String>, Vec<Option<usize>>, Vec<bool>) {
    let mut unique_prompts: Vec<String> = Vec::new();
    let mut prompt_index: HashMap<String, usize> = HashMap::new();
    let mut finding_slot: Vec<Option<usize>> = vec![None; findings.len()];
    let mut is_proven: Vec<bool> = vec![false; findings.len()];

    for (idx, f) in findings.iter().enumerate() {
        if is_stage2_bypassed(&f.rule_id, &f.message) {
            is_proven[idx] = true;
            continue;
        }
        let Some((src, lang)) = sources.get(&f.location.path) else {
            continue;
        };
        let window = extract_focused_window(src, f.location.start_line, WINDOW_RADIUS_LINES);
        let prompt = format_ast_sast_input(lang, &f.rule_id, &window);
        let slot = match prompt_index.get(&prompt) {
            Some(&existing) => existing,
            None => {
                let next_slot = unique_prompts.len();
                prompt_index.insert(prompt.clone(), next_slot);
                unique_prompts.push(prompt);
                next_slot
            }
        };
        finding_slot[idx] = Some(slot);
    }

    (unique_prompts, finding_slot, is_proven)
}

pub(crate) fn apply_to_files(
    findings: &mut Vec<Finding>,
    files: &[FileRecord],
    config: &crate::ScanConfig,
    scan_stats: &mut crate::ScanStats,
) -> Result<(), String> {
    if let Some(ref cfg) = config.nn_triage {
        let stats = if findings.is_empty() {
            NnTriageStats::default()
        } else {
            let mut sources = HashMap::with_capacity(files.len());
            for f in files {
                sources.insert(f.path.clone(), (f.src.clone(), f.lang.to_string()));
            }
            apply_nn_triage(findings, &sources, cfg)?
        };
        scan_stats.nn_triage_stats = Some(stats);
    }
    if let Some(ref discover_cfg) = config.nn_discover {
        let before = findings.len();
        let d_stats = crate::nn_discover::apply_to_files(findings, files, discover_cfg)?;
        scan_stats.nn_discover_stats = Some(d_stats);
        if config.min_severity > crate::Severity::Info {
            let mut idx = 0usize;
            findings.retain(|f| {
                let keep = idx < before || f.severity >= config.min_severity;
                idx += 1;
                keep
            });
        }
    }
    Ok(())
}

/// Returns prompt indices sorted by byte-length descending (LPT scheduling)
/// with ascending index tie-breaking for deterministic dispatch order.
fn lpt_prompt_order(prompts: &[String]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..prompts.len()).collect();
    order.sort_unstable_by(|&a, &b| {
        prompts[b]
            .len()
            .cmp(&prompts[a].len())
            .then_with(|| a.cmp(&b))
    });
    order
}

fn score_prompts(
    model: &MapleNnModel,
    max_seq: usize,
    prompts: &[String],
) -> Result<Vec<f32>, String> {
    if prompts.is_empty() {
        return Ok(Vec::new());
    }
    let hw = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1);
    let workers = if prompts.len() >= PARALLEL_THRESHOLD {
        hw.min(prompts.len())
    } else {
        1
    };
    if workers <= 1 {
        let mut scores = vec![0.0_f32; prompts.len()];
        let mut scratch = model.new_scratch(max_seq);
        for (slot, prompt) in prompts.iter().enumerate() {
            let res = model
                .classify_text(prompt, &mut scratch)
                .map_err(|e| format!("NN inference failed: {e}"))?;
            scores[slot] = res.prob_vuln;
        }
        return Ok(scores);
    }

    let order = lpt_prompt_order(prompts);
    let slots: Vec<AtomicU32> = (0..prompts.len()).map(|_| AtomicU32::new(0)).collect();
    let next = AtomicUsize::new(0);
    let errors: Vec<Result<(), String>> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                let next_ref = &next;
                let order_ref = &order;
                let slots_ref = &slots;
                scope.spawn(move || {
                    let mut scratch = model.new_scratch(max_seq);
                    loop {
                        let pos = next_ref.fetch_add(1, Ordering::Relaxed);
                        if pos >= order_ref.len() {
                            break;
                        }
                        let slot = order_ref[pos];
                        let res = model
                            .classify_text(&prompts[slot], &mut scratch)
                            .map_err(|e| format!("NN inference failed: {e}"))?;
                        slots_ref[slot].store(res.prob_vuln.to_bits(), Ordering::Relaxed);
                    }
                    Ok(())
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().map_err(|_| "NN worker panicked".to_string())?)
            .collect()
    });
    for res in errors {
        res?;
    }
    Ok(slots
        .into_iter()
        .map(|s| f32::from_bits(s.into_inner()))
        .collect())
}

fn extract_focused_window(src: &str, center_line_1based: u32, radius: usize) -> String {
    if src.is_empty() {
        return String::new();
    }
    let lines: Vec<&str> = src.split_inclusive('\n').collect();
    let target = (center_line_1based.saturating_sub(1) as usize).min(lines.len() - 1);
    let mut lo = target.saturating_sub(radius);
    let mut hi = target.saturating_add(radius).min(lines.len() - 1);
    while lo < target && lines[lo].trim().is_empty() {
        lo += 1;
    }
    while hi > target && lines[hi].trim().is_empty() {
        hi -= 1;
    }
    let slice = &lines[lo..=hi];
    let capacity = slice.iter().map(|l| l.len()).sum::<usize>() + FOCUS_MARKER.len();
    let mut out = String::with_capacity(capacity);
    for (idx, line) in slice.iter().enumerate() {
        if lo + idx == target {
            out.push_str(FOCUS_MARKER);
        }
        out.push_str(line);
    }
    out
}

#[cfg(test)]
#[path = "nn_triage_tests.rs"]
mod tests;
