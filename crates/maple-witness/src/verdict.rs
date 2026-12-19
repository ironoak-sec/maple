//! Soundness-preserving verdict aggregator for concrete MIR witness runs.

use maple_ir::{Callee, MirFn, MirInstKind, MirModule};

use crate::libc_models::is_security_critical_call;
use crate::noninterf::{
    all_reader_dsts_dead, all_reader_dsts_definitely_preinit, has_external_input_call,
    is_output_only_call, is_pure_discarded_alloc_call, is_reader_call, is_wrong_sentinel_message,
    target_call_info,
};
use crate::synth::{self, ExecutedCase};
use crate::{
    CandidateFinding, FaultKind, ObservedFault, RULE_BUFFER_OVERFLOW, RULE_DIV_BY_ZERO,
    RULE_DOUBLE_FREE, RULE_IMPROPER_INIT, RULE_INT_OVERFLOW, RULE_INVALID_FREE_OFFSET,
    RULE_NULL_DEREF, RULE_OOB_READ, RULE_UNCHECKED_RETURN, RULE_UNINIT_VAR, RULE_USE_AFTER_FREE,
    RULE_WRONG_RETURN_CHECK, VerificationOutcome, WitnessVerdict,
};

/// Maps a Maple rule ID to the concrete [`FaultKind`] modeled by `maple-witness`.
///
/// Returns `None` in O(1) for rules outside concrete memory/numeric/return-check
/// execution (e.g., P1 web-taint, P4 posture, P5 authz).
pub const fn fault_kind_for_rule(rule_id: u32) -> Option<FaultKind> {
    match rule_id {
        RULE_NULL_DEREF => Some(FaultKind::NullDeref),
        RULE_USE_AFTER_FREE => Some(FaultKind::UseAfterFree),
        RULE_DOUBLE_FREE => Some(FaultKind::DoubleFree),
        RULE_BUFFER_OVERFLOW => Some(FaultKind::BufferOverflow),
        RULE_OOB_READ => Some(FaultKind::OobRead),
        RULE_DIV_BY_ZERO => Some(FaultKind::DivByZero),
        RULE_INVALID_FREE_OFFSET => Some(FaultKind::InvalidFree),
        RULE_INT_OVERFLOW => Some(FaultKind::IntOverflow),
        RULE_WRONG_RETURN_CHECK | RULE_UNCHECKED_RETURN => Some(FaultKind::WrongReturnCheck),
        RULE_UNINIT_VAR | RULE_IMPROPER_INIT => Some(FaultKind::UninitRead),
        _ => None,
    }
}

/// Finds the narrowest [`MirFn`] enclosing `(file_id, span)`.
pub(crate) fn find_enclosing_fn(
    modules: &[MirModule],
    file_id: u32,
    span: (u32, u32),
) -> Option<&MirFn> {
    let module = modules.iter().find(|m| m.file_id == file_id)?;
    let mut best: Option<&MirFn> = None;
    for func in &module.functions {
        if func.span.0 <= span.0 && span.1 <= func.span.1 {
            let width = func.span.1.saturating_sub(func.span.0);
            let replace = best.is_none_or(|b| width < b.span.1.saturating_sub(b.span.0));
            if replace {
                best = Some(func);
            }
        }
    }
    best
}

fn fault_matches_target(target: FaultKind, observed: FaultKind) -> bool {
    match target {
        FaultKind::IntOverflow | FaultKind::IntUnderflow => {
            matches!(observed, FaultKind::IntOverflow | FaultKind::IntUnderflow)
        }
        FaultKind::WrongReturnCheck => matches!(
            observed,
            FaultKind::UninitRead
                | FaultKind::NullDeref
                | FaultKind::BufferOverflow
                | FaultKind::OobRead
                | FaultKind::InvalidFree
                | FaultKind::UseAfterFree
                | FaultKind::DoubleFree
                | FaultKind::DivByZero
        ),
        other => other == observed,
    }
}

/// Verifies one candidate static finding by bounded concrete MIR execution.
pub fn verify_candidate(modules: &[MirModule], cand: &CandidateFinding) -> VerificationOutcome {
    let Some(target_kind) = fault_kind_for_rule(cand.rule_id) else {
        return VerificationOutcome {
            verdict: WitnessVerdict::Inconclusive,
            observed: Vec::new(),
        };
    };
    let Some(func) = find_enclosing_fn(modules, cand.file_id, cand.span) else {
        return VerificationOutcome {
            verdict: WitnessVerdict::Inconclusive,
            observed: Vec::new(),
        };
    };

    let runs = synth::run_with_synth(modules, func, target_kind, cand.span, |k| {
        fault_matches_target(target_kind, k)
    });
    let mut all_observed = Vec::new();
    for r in &runs {
        for o in &r.report.observed {
            if !all_observed.contains(o) {
                all_observed.push(o.clone());
            }
        }
    }

    let verdict = if target_kind == FaultKind::WrongReturnCheck {
        decide_wrong_return_check(func, cand, &runs)
    } else {
        decide_direct_fault(modules, func, target_kind, &runs)
    };

    VerificationOutcome {
        verdict,
        observed: all_observed,
    }
}

fn has_workspace_caller(modules: &[MirModule], callee: &MirFn) -> bool {
    for m in modules {
        for caller in &m.functions {
            if caller.file_id == callee.file_id && caller.id == callee.id {
                continue;
            }
            for bb in &caller.blocks {
                for inst in &bb.insts {
                    if let MirInstKind::Call { callee: target, .. } = &inst.kind {
                        let matched = match target {
                            Callee::Direct(n) => {
                                let leaf = n.rsplit("::").next().unwrap_or(n);
                                callee.qualified_name == *n || callee.name == leaf
                            }
                            Callee::Method { method, .. } => callee.name == *method,
                            Callee::Indirect(_) => false,
                        };
                        if matched {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

fn decide_direct_fault(
    modules: &[MirModule],
    func: &MirFn,
    target: FaultKind,
    runs: &[ExecutedCase],
) -> WitnessVerdict {
    for run in runs {
        if let Some(obs) = run
            .report
            .observed
            .iter()
            .find(|o| fault_matches_target(target, o.kind))
        {
            return WitnessVerdict::Proven {
                witness: format_witness(run, obs),
            };
        }
    }

    // Sound under-approximation: bounded concrete execution over <= 12 vectors
    // proves bugs but cannot refute memory/numeric faults when any free external
    // input (parameters, external input calls, or workspace callers) exists.
    if !func.params.is_empty()
        || has_external_input_call(modules, func)
        || has_workspace_caller(modules, func)
    {
        return WitnessVerdict::Inconclusive;
    }

    let reached_any = runs.iter().any(|r| r.report.reached_target);
    let any_unknown = runs.iter().any(|r| r.report.saw_unknown);
    let any_limit = runs.iter().any(|r| r.report.hit_step_limit);
    let all_clean = runs.iter().all(|r| r.report.observed.is_empty());
    if reached_any && !any_unknown && !any_limit && all_clean {
        WitnessVerdict::Refuted {
            reason: format!(
                "reached target across {} clean concrete run(s) with zero {:?} faults",
                runs.len(),
                target
            ),
        }
    } else {
        WitnessVerdict::Inconclusive
    }
}

fn find_baseline_run<'a>(
    runs: &'a [ExecutedCase],
    injected: &ExecutedCase,
) -> Option<&'a ExecutedCase> {
    runs.iter()
        .find(|r| !r.report.injected_failure && r.case.args == injected.case.args)
        .or_else(|| {
            runs.iter()
                .find(|r| !r.report.injected_failure && r.case.label == "baseline_normal")
        })
}

fn decide_wrong_return_check(
    func: &MirFn,
    cand: &CandidateFinding,
    runs: &[ExecutedCase],
) -> WitnessVerdict {
    // Differential failure-injection (Run A = Normal vs Run B = FailureInjected at cand.span).
    // Only faults present *before* the target call in the baseline are pre-existing; a fault
    // observed at or after the target call (even if baseline also hit the function's natural
    // failure sentinel, e.g. `strchr("hello", ':') == NULL`) proves an unchecked return!
    let mut any_post_fault = false;
    for run in runs {
        if !run.report.injected_failure {
            continue;
        }
        let baseline = find_baseline_run(runs, run);
        let from = run.report.failed_call_observed_from.unwrap_or(0);
        let post_slice = run.report.observed.get(from..).unwrap_or(&[]);
        if post_slice
            .iter()
            .any(|o| fault_matches_target(FaultKind::WrongReturnCheck, o.kind))
        {
            any_post_fault = true;
        }
        if let Some(obs) = post_slice.iter().find(|o| {
            fault_matches_target(FaultKind::WrongReturnCheck, o.kind)
                && baseline.is_none_or(|b| {
                    let pre_end = b
                        .report
                        .target_call_observed_from
                        .unwrap_or(b.report.observed.len());
                    let pre_slice = b.report.observed.get(..pre_end).unwrap_or(&[]);
                    !pre_slice
                        .iter()
                        .any(|bo| bo.kind == o.kind && bo.span == o.span)
                })
        }) {
            return WitnessVerdict::Proven {
                witness: format_witness(run, obs),
            };
        }
    }

    let call_info = target_call_info(func, cand.span);
    let call_name = runs
        .iter()
        .find_map(|r| r.report.failed_call_name.clone())
        .or_else(|| call_info.as_ref().map(|c| c.leaf.clone()));
    if call_name.as_deref().is_some_and(is_security_critical_call) {
        return WitnessVerdict::Inconclusive;
    }

    let any_wrong_sentinel = runs.iter().any(|r| r.report.wrong_sentinel_cmp.is_some());
    if any_wrong_sentinel || is_wrong_sentinel_message(&cand.message) {
        return WitnessVerdict::Inconclusive;
    }

    let discarded = call_info.as_ref().is_some_and(|c| c.discarded);
    if discarded {
        if matches!(call_name.as_deref(), Some("snprintf" | "vsnprintf")) {
            return WitnessVerdict::Refuted {
                reason:
                    "[Maple-VM non-interfering] discarded snprintf return cannot cause OOB/uninit"
                        .to_string(),
            };
        }
        if call_name.as_deref().is_some_and(is_output_only_call) {
            return WitnessVerdict::Refuted {
                reason: "[Maple-VM non-interfering] discarded output-call return causes no downstream fault".to_string(),
            };
        }
        if call_name
            .as_deref()
            .is_some_and(is_pure_discarded_alloc_call)
        {
            return WitnessVerdict::Refuted {
                reason: "[Maple-VM non-interfering] discarded allocation/handle return is never dereferenced or read".to_string(),
            };
        }
    }

    let any_dst_uninit = runs.iter().any(|r| r.report.failed_dst_uninit);
    if any_dst_uninit {
        return WitnessVerdict::Inconclusive;
    }

    let any_injected = runs.iter().any(|r| r.report.injected_failure);
    let any_dst_preinit = runs.iter().any(|r| r.report.failed_dst_preinit);
    if discarded && call_name.as_deref().is_some_and(is_reader_call) {
        if call_info
            .as_ref()
            .is_some_and(|c| all_reader_dsts_dead(func, c))
        {
            return WitnessVerdict::Refuted {
                reason: "[Maple-VM non-interfering] dead-destination non-interference: every buffer/var written by discarded fallible read is never read".to_string(),
            };
        }
        let vm_verified = any_injected && any_dst_preinit;
        let mir_verified = !any_injected
            && call_info
                .as_ref()
                .is_some_and(|c| all_reader_dsts_definitely_preinit(func, c));
        if vm_verified || mir_verified {
            return WitnessVerdict::Refuted {
                reason: "[Maple-VM non-interfering] destination buffer/var pre-initialized before fallible read".to_string(),
            };
        }
    }

    let any_unknown = runs.iter().any(|r| r.report.saw_unknown);
    let any_limit = runs.iter().any(|r| r.report.hit_step_limit);
    let any_param_branch_after_fail = runs
        .iter()
        .any(|r| r.report.injected_failure && r.report.branched_on_param_after_fail);
    if any_injected && !any_post_fault && !any_unknown && !any_limit && !any_param_branch_after_fail
    {
        let name = call_name.as_deref().unwrap_or("call");
        WitnessVerdict::Refuted {
            reason: format!(
                "[Maple-VM non-interfering] failure injection at '{name}' completed cleanly across {} run(s) with zero downstream faults",
                runs.len()
            ),
        }
    } else {
        WitnessVerdict::Inconclusive
    }
}

fn format_witness(run: &ExecutedCase, obs: &ObservedFault) -> String {
    let args_desc = if run.case.args.is_empty() {
        "()".to_string()
    } else {
        let parts: Vec<String> = run
            .case
            .args
            .iter()
            .enumerate()
            .map(|(i, a)| {
                let name = run.report.param_names.get(i).map_or("arg", String::as_str);
                format!("{name}={}", a.fmt_short())
            })
            .collect();
        format!("({})", parts.join(", "))
    };
    let fail = run
        .report
        .failed_call_name
        .as_deref()
        .map(|n| format!(", fail={n}"))
        .unwrap_or_default();
    format!(
        "{} [{}]{fail} => {:?}: {}",
        args_desc, run.case.label, obs.kind, obs.detail
    )
}
