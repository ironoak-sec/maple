//! Single Unified Maple MIR Verifier — Path-Sensitive Symbolic, Memory,
//! Interval, CharSet, Typestate, Bi-Abductive Summary, SMT, and Differential
//! Noninterference Engine.
//!
//! Every SAST finding across all 23 Ironoak languages is produced by this
//! single engine over [`MirModule`], handling single-file (`1` module) and
//! multi-file (`N` modules) workspaces identically.

mod builtins_mem;
mod builtins_pred;
mod builtins_val;
mod calls;
mod channels;
pub(crate) mod exec;
mod exec_ops;
mod exec_state;
mod faults;
mod helpers;
mod inline;
mod obligations;
mod partition;
mod polyglot_ops;
mod resource_life;
mod sinks;
mod str_transducers;

#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_shapes;

use std::collections::HashSet;

use ironoak_hir::BinOp;
use maple_abi::{ALL_INJECTION_HAZ, BIT_CLI_ARG, BIT_HTTP_PARAM};
use maple_dataflow::oracle::SinkGrammar;
use maple_lower::catalog;
use maple_lower::host_context::HtmlHostContextMap;

use crate::ir::{AllocKind, Callee, LocalId, MirFn, MirModule, MirType, Operand};
use crate::state::{FloatState, InitState, MirState, MirVal, NumInterval, PtrVal, RegionId};
use crate::summary::{
    SymFnKey, WorkspaceSummaries, build_workspace_summaries, fn_explicit_params, fn_this_local,
};
use crate::tomography::{WorkspaceTomography, reconstruct_workspace_tomography};

use exec::ExecState;
use helpers::{i64_type, mir_type_hint_str, u64_type};

// =============================================================================
// 1. Public API Types & Entrypoints
// =============================================================================

/// Single step in an intra- or cross-file taint / memory-safety witness trace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirTraceStep {
    pub file_id: u32,
    pub span: (u32, u32),
    pub label: String,
}

/// Verified security or memory-safety finding emitted by the unified MIR verifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MirFinding {
    pub file_id: u32,
    pub rule_id: u32,
    pub span: (u32, u32),
    pub message: String,
    pub witness: String,
    pub verified: bool,
    pub trace: Vec<MirTraceStep>,
}

/// Complete workspace verification result.
#[derive(Clone, Debug, Default)]
pub struct MirAnalysisResult {
    pub findings: Vec<MirFinding>,
    pub functions_analyzed: usize,
    pub resolved_edges: usize,
    pub verified_count: usize,
    pub refuted_count: usize,
}

/// Lowers a parsed Ironoak CST (`tree`) and its backing `source` into a [`MirModule`].
pub fn lower_file_to_mir(
    file_id: u32,
    language: &'static str,
    path: &str,
    tree: &ironoak::Tree<'_>,
    source: &str,
) -> MirModule {
    let hir = ironoak_hir::lower_to_hir(language, tree, source);
    crate::lower::lower_hir_to_mir(file_id, path, &hir, source)
}

/// Verifies a 1-to-N module workspace using the single unified Maple MIR engine.
///
/// Works identically for single-file (`modules.len() == 1`) and whole-workspace
/// (`modules.len() >= 2`) scans. Parallelizes across 8 MiB worker threads when
/// `modules.len() >= 16 && max_workers != 1` and returns deterministically sorted,
/// deduplicated findings.
pub fn analyze_workspace_mir(
    modules: &[MirModule],
    host_contexts: &[Option<HtmlHostContextMap>],
    max_workers: usize,
) -> MirAnalysisResult {
    if modules.is_empty() {
        return MirAnalysisResult::default();
    }

    let summaries = build_workspace_summaries(modules);
    let tomography = reconstruct_workspace_tomography(modules);
    let resolved_edges = summaries.resolved_edges;

    let use_parallel = modules.len() >= 16 && max_workers != 1;
    let per_module: Vec<ModuleOutcome> = if use_parallel {
        let hw = std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1);
        let workers = if max_workers == 0 {
            hw.min(modules.len())
        } else {
            max_workers.min(hw).min(modules.len())
        }
        .max(1);
        let chunk_size = modules.len().div_ceil(workers);
        let mut results: Vec<Vec<ModuleOutcome>> = (0..workers).map(|_| Vec::new()).collect();

        std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(workers);
            for (wi, slot) in results.iter_mut().enumerate().take(workers) {
                let start = wi * chunk_size;
                if start >= modules.len() {
                    continue;
                }
                let end = (start + chunk_size).min(modules.len());
                let summaries_ref = &summaries;
                let tomography_ref = &tomography;
                let handle = std::thread::Builder::new()
                    .name(format!("maple-mir-{wi}"))
                    .stack_size(8 * 1024 * 1024)
                    .spawn_scoped(scope, move || {
                        let mut local = Vec::with_capacity(end - start);
                        for idx in start..end {
                            let host = host_contexts.get(idx).and_then(|h| h.as_ref());
                            local.push(analyze_module(
                                &modules[idx],
                                modules,
                                summaries_ref,
                                tomography_ref,
                                host,
                            ));
                        }
                        local
                    });
                match handle {
                    Ok(h) => handles.push((wi, h)),
                    Err(_) => {
                        for idx in start..end {
                            let host = host_contexts.get(idx).and_then(|h| h.as_ref());
                            slot.push(analyze_module(
                                &modules[idx],
                                modules,
                                summaries_ref,
                                tomography_ref,
                                host,
                            ));
                        }
                    }
                }
            }
            for (wi, h) in handles {
                if let Ok(local) = h.join() {
                    results[wi] = local;
                }
            }
        });

        results.into_iter().flatten().collect()
    } else {
        modules
            .iter()
            .enumerate()
            .map(|(idx, module)| {
                let host = host_contexts.get(idx).and_then(|h| h.as_ref());
                analyze_module(module, modules, &summaries, &tomography, host)
            })
            .collect()
    };

    let mut all_findings = Vec::new();
    let mut functions_analyzed = 0usize;
    let mut verified_count = 0usize;
    let mut refuted_count = 0usize;

    for outcome in per_module {
        functions_analyzed += outcome.functions_analyzed;
        verified_count += outcome.verified_count;
        refuted_count += outcome.refuted_count;
        all_findings.extend(outcome.findings);
    }

    // Deterministic sort & deduplication by `(file_id, rule_id, span)`.
    all_findings.sort_by(|a, b| {
        (a.file_id, a.span.0, a.span.1, a.rule_id, !a.verified).cmp(&(
            b.file_id,
            b.span.0,
            b.span.1,
            b.rule_id,
            !b.verified,
        ))
    });

    let mut deduped: Vec<MirFinding> = Vec::with_capacity(all_findings.len());
    let mut seen: HashSet<(u32, u32, (u32, u32))> = HashSet::with_capacity(all_findings.len());
    for f in all_findings {
        if seen.insert((f.file_id, f.rule_id, f.span)) {
            deduped.push(f);
        }
    }

    apply_concrete_witness_verification(modules, &mut deduped);

    MirAnalysisResult {
        findings: deduped,
        functions_analyzed,
        resolved_edges,
        verified_count,
        refuted_count,
    }
}

fn apply_concrete_witness_verification(modules: &[MirModule], findings: &mut Vec<MirFinding>) {
    findings.retain_mut(|f| {
        let cand = maple_witness::CandidateFinding {
            file_id: f.file_id,
            rule_id: f.rule_id,
            span: f.span,
            message: f.message.clone(),
        };
        let outcome = maple_witness::verify_candidate(modules, &cand);
        match outcome.verdict {
            maple_witness::WitnessVerdict::Proven { witness } => {
                if !witness.is_empty() && !f.message.contains("[Maple-VM witness:") {
                    f.message
                        .push_str(&format!(" [Maple-VM witness: {witness}]"));
                }
                true
            }
            maple_witness::WitnessVerdict::Refuted { .. } => false,
            maple_witness::WitnessVerdict::Inconclusive => true,
        }
    });
}

// =============================================================================
// 2. Authoritative Rule IDs & Verifier Bounds
// =============================================================================

pub(super) const RULE_CMDI: u32 = 2;
pub(super) const RULE_XSS: u32 = 3;
pub(super) const RULE_DESER: u32 = 6;
pub(super) const RULE_REDIRECT: u32 = 11;
pub(super) const RULE_HEADER: u32 = 12;
pub(super) const RULE_TLS_BYPASS: u32 = 19;
pub(super) const RULE_HARDCODED_SECRET: u32 = 21;
pub(super) const RULE_NULL_DEREF: u32 = 22;
pub(super) const RULE_UAF: u32 = 23;
pub(super) const RULE_DOUBLE_FREE: u32 = 24;
pub(super) const RULE_FORMAT_STRING: u32 = 25;
pub(super) const RULE_BUFFER_OVERFLOW: u32 = 26;
pub(super) const RULE_OOB_READ: u32 = 27;
pub(super) const RULE_DIV_BY_ZERO: u32 = 28;
pub(super) const RULE_MEMORY_LEAK: u32 = 29;
pub(super) const RULE_INVALID_FREE_OFFSET: u32 = 30;
pub(super) const RULE_INT_OVERFLOW: u32 = 31;
pub(crate) const RULE_CLEARTEXT_STORAGE: u32 = 35;
pub(crate) const RULE_CLEARTEXT_TRANSPORT: u32 = 36;
pub(crate) const RULE_UNINIT_VAR: u32 = 38;
pub(super) const RULE_RESOURCE_EXHAUSTION: u32 = 39;
pub(super) const RULE_UNCONTROLLED_ALLOC: u32 = 40;

/// Maximum distinct path-sensitive states kept per basic block before joining.
pub(super) const MAX_STATES_PER_BLOCK: usize = 4;
/// Maximum basic-block execution steps per function (bounds worst-case runtime).
pub(super) const MAX_TOTAL_STEPS: usize = 2048;
/// Maximum loop iteration bound considered safe for external/tainted bounds.
pub(super) const MAX_SAFE_LOOP_BOUND: i128 = 10_000;
/// Maximum single allocation size (bytes) considered safe for external/tainted counts.
pub(super) const MAX_SAFE_ALLOC_BYTES: i128 = 256 * 1024 * 1024;
/// Maximum exact unrolled back-edge iterations per loop header before widening.
pub(super) const MAX_LOOP_UNROLL: u8 = 2;
/// Maximum widened back-edge visits per loop header before stopping loop re-expansion.
pub(super) const MAX_LOOP_WIDEN: usize = 4;

// =============================================================================
// 4. Per-Module & Per-Function Analysis Driver
// =============================================================================

struct ModuleOutcome {
    findings: Vec<MirFinding>,
    functions_analyzed: usize,
    verified_count: usize,
    refuted_count: usize,
}

fn analyze_module(
    module: &MirModule,
    modules: &[MirModule],
    summaries: &WorkspaceSummaries,
    tomography: &WorkspaceTomography,
    host_ctx: Option<&HtmlHostContextMap>,
) -> ModuleOutcome {
    let mut out = ModuleOutcome {
        findings: Vec::new(),
        functions_analyzed: 0,
        verified_count: 0,
        refuted_count: 0,
    };

    for func in &module.functions {
        if func.blocks.is_empty() || func.is_test {
            continue;
        }
        if inline::is_skippable_called_helper(module, modules, func, summaries) {
            continue;
        }
        out.functions_analyzed += 1;
        let mut analyzer = FnAnalyzer::new(module, modules, func, summaries, tomography, host_ctx);
        analyzer.run();
        analyzer.check_unbounded_stream_copy_loops();
        out.verified_count += analyzer.verified_count;
        out.refuted_count += analyzer.refuted_count;
        out.findings.extend(analyzer.findings);
    }

    out
}

pub(crate) struct FnAnalyzer<'a> {
    pub(crate) module: &'a MirModule,
    pub(super) modules: &'a [MirModule],
    pub(super) func: &'a MirFn,
    pub(super) summaries: &'a WorkspaceSummaries,
    pub(super) tomography: &'a WorkspaceTomography,
    pub(super) host_ctx: Option<&'a HtmlHostContextMap>,
    pub(super) this_local: Option<LocalId>,
    pub(super) rpo_rank: Vec<usize>,
    pub(super) loop_headers: Vec<bool>,
    pub(super) inline_depth: u8,
    pub(super) inline_budget: usize,
    pub(super) inline_calls_left: usize,
    pub(super) call_stack: Vec<SymFnKey>,
    pub(super) faulted_regions: HashSet<RegionId>,
    pub(super) findings: Vec<MirFinding>,
    pub(crate) verified_count: usize,
    pub(super) refuted_count: usize,
}

impl<'a> FnAnalyzer<'a> {
    fn new(
        module: &'a MirModule,
        modules: &'a [MirModule],
        func: &'a MirFn,
        summaries: &'a WorkspaceSummaries,
        tomography: &'a WorkspaceTomography,
        host_ctx: Option<&'a HtmlHostContextMap>,
    ) -> Self {
        let root_key = SymFnKey {
            file_id: module.file_id,
            fn_id: func.id,
        };
        Self::new_inlined(
            module,
            modules,
            func,
            summaries,
            tomography,
            host_ctx,
            InlineContext {
                depth: 0,
                budget: inline::MAX_TOTAL_INLINE_STEPS,
                calls_left: inline::MAX_TOTAL_INLINE_CALLS,
                call_stack: vec![root_key],
                faulted_regions: HashSet::new(),
            },
        )
    }

    pub(super) fn new_inlined(
        module: &'a MirModule,
        modules: &'a [MirModule],
        func: &'a MirFn,
        summaries: &'a WorkspaceSummaries,
        tomography: &'a WorkspaceTomography,
        host_ctx: Option<&'a HtmlHostContextMap>,
        inline_ctx: InlineContext,
    ) -> Self {
        let n = func.blocks.len();
        let rpo = func.rpo_order();
        let mut rpo_rank = vec![usize::MAX; n];
        for (pos, &bb) in rpo.iter().enumerate() {
            if bb.index() < n {
                rpo_rank[bb.index()] = pos;
            }
        }
        let mut loop_headers = vec![false; n];
        for bb in &func.blocks {
            let u = bb.id.index();
            if rpo_rank[u] == usize::MAX {
                continue;
            }
            for succ in bb.term.successors() {
                let v = succ.index();
                if v < n && rpo_rank[v] <= rpo_rank[u] {
                    loop_headers[v] = true;
                }
            }
        }

        Self {
            module,
            modules,
            func,
            summaries,
            tomography,
            host_ctx,
            this_local: fn_this_local(func),
            rpo_rank,
            loop_headers,
            inline_depth: inline_ctx.depth,
            inline_budget: inline_ctx.budget,
            inline_calls_left: inline_ctx.calls_left,
            call_stack: inline_ctx.call_stack,
            faulted_regions: inline_ctx.faulted_regions,
            findings: Vec::new(),
            verified_count: 0,
            refuted_count: 0,
        }
    }

    /// Builds the entry [`ExecState`] for `self.func`, seeding globals, parameters,
    /// `this` object fields, reference parameter regions, and stack arrays.
    fn build_entry_state(&self) -> ExecState {
        let mut mir = MirState::from_fn(self.func, self.module);

        // 1. Seed globals from `summaries.global_init_effects` when not already constant-initialized.
        for g in &self.module.globals {
            if let Some(eff) = self
                .summaries
                .global_init_effects
                .get(&(self.module.file_id, g.name.clone()))
            {
                let v = self.effect_to_val(eff, &mut mir, g.span);
                mir.globals.insert(g.name.clone(), v);
            }
        }
        channels::seed_module_request_globals(self.module, self.func, &mut mir);

        // 2. Determine whether `self.func` is an external/HTTP entrypoint or closed-world uncalled root.
        let self_key = SymFnKey {
            file_id: self.module.file_id,
            fn_id: self.func.id,
        };
        let param_meta: Vec<(String, Option<String>, Vec<String>)> = fn_explicit_params(self.func)
            .iter()
            .filter_map(|pid| self.func.locals.get(pid.index()))
            .map(|l| {
                (
                    l.name.clone(),
                    l.type_name.clone().or_else(|| mir_type_hint_str(&l.ty)),
                    Vec::new(),
                )
            })
            .collect();
        let is_internal_linkage = self
            .func
            .annotations
            .iter()
            .any(|a| a == "@internal_linkage");
        let is_uncalled_root = !self.summaries.called_fns.contains(&self_key)
            && !is_internal_linkage
            && !self.func.is_constructor
            && self.func.name != "<module>"
            && !self.func.name.starts_with("<closure#");
        let is_called_helper = self.summaries.called_fns.contains(&self_key)
            && self.func.annotations.is_empty()
            && !matches!(
                self.func.name.as_str(),
                "main" | "doGet" | "doPost" | "doPut" | "doDelete" | "service" | "__invoke"
            );
        let is_entry = (!is_called_helper
            && catalog::is_entrypoint_fn(
                self.module.language,
                &self.func.name,
                &self.func.annotations,
                &param_meta,
            ))
            || self.func.name == "main"
            || is_uncalled_root;

        // 3. Seed implicit `this` receiver region with class field initializers & ctor writes.
        if let Some(this_id) = self.this_local
            && let Some(rid) = mir.alloc_region(
                AllocKind::Object,
                1,
                None,
                None,
                self.func.class_name.clone(),
                self.func.span,
            )
        {
            if let Some(ref cls) = self.func.class_name {
                if let Some(cmeta) = self.module.classes.iter().find(|c| &c.name == cls) {
                    for (fname, fty, init_op) in &cmeta.fields {
                        let fv = match init_op {
                            Some(op) => mir.eval_operand(op, self.module).0,
                            None => MirVal::unknown(fty.clone()),
                        };
                        mir.regions[rid.index()].write_field(fname.clone(), fv);
                    }
                }
                for ((c, fkey), eff) in &self.summaries.class_field_inits {
                    if c == cls {
                        let fv = self.effect_to_val(eff, &mut mir, self.func.span);
                        mir.regions[rid.index()].write_field(fkey.clone(), fv);
                    }
                }
            }
            if this_id.index() < mir.locals.len() {
                mir.locals[this_id.index()] =
                    MirVal::from_ptr(PtrVal::new(rid), MirType::Aggregate);
            }
        }

        // 4. Configure parameters (ref-param backing regions + entrypoint taint/external bounds).
        for local in &self.func.locals {
            if !local.is_param || Some(local.id) == self.this_local {
                continue;
            }
            let ty_hint = local
                .type_name
                .clone()
                .or_else(|| mir_type_hint_str(&local.ty));
            let is_req = catalog::is_request_param(self.module.language, ty_hint.as_deref(), &[]);
            let is_infra = catalog::is_infra_param(&local.name, ty_hint.as_deref());
            let scalar_safe = local.ty.is_numeric()
                || matches!(local.ty, MirType::Bool)
                || ty_hint
                    .as_deref()
                    .is_some_and(|t| catalog::is_typed_scalar_safe(self.module.language, t));

            let mut pval = if (is_entry || is_req) && !is_infra {
                let src_bit = if self.func.name == "main" {
                    BIT_CLI_ARG
                } else {
                    BIT_HTTP_PARAM
                };
                if scalar_safe {
                    // Type theorem: typed numeric/bool params cannot carry string injection,
                    // but they CAN carry external numeric bounds for overflow/div0/resource-exhaustion.
                    let mut v = MirVal::tainted_int(
                        local.ty.clone(),
                        Some(format!("local_{}", local.id.0)),
                    );
                    if local.ty.is_float() {
                        v.flt = Some(FloatState::top(true));
                    }
                    v
                } else {
                    let mut v = MirVal::tainted_str(
                        src_bit,
                        ALL_INJECTION_HAZ,
                        Some(local.name.clone()),
                        Some(local.span),
                    );
                    v.ty = local.ty.clone();
                    v.num = NumInterval::top(local.ty.clone(), true)
                        .with_sym(format!("local_{}", local.id.0));
                    v
                }
            } else {
                let mut v = MirVal::unknown(local.ty.clone());
                v.num.sym = Some(format!("local_{}", local.id.0));
                v
            };

            let has_route_ann = !self.func.annotations.is_empty()
                && catalog::is_entrypoint_fn(
                    self.module.language,
                    &self.func.name,
                    &self.func.annotations,
                    &[],
                );
            channels::seed_param_channel(
                self.module.language,
                &local.name,
                ty_hint.as_deref(),
                &[],
                has_route_ann,
                &mut pval,
            );
            if pval.channel == crate::state::ChannelKind::None
                && helpers::is_dual_http_context_param(self.func, local.id)
            {
                pval.channel = crate::state::ChannelKind::InputHttp;
            }

            if local.is_ref_param {
                let elem_bytes = local.ty.byte_width().unwrap_or(8).max(1);
                if let Some(rid) = mir.alloc_region(
                    AllocKind::Param,
                    elem_bytes,
                    Some(NumInterval::exact(1, u64_type())),
                    Some(NumInterval::exact(i128::from(elem_bytes), u64_type())),
                    None,
                    local.span,
                ) {
                    let zero = NumInterval::exact(0, i64_type());
                    mir.regions[rid.index()].write_elem(&zero, pval);
                    mir.regions[rid.index()].init = InitState::Init;
                    let ptr_ty = MirType::Ptr {
                        elem_bits: u8::try_from(elem_bytes * 8).ok(),
                    };
                    pval = MirVal::from_ptr(PtrVal::new(rid), ptr_ty);
                }
            }

            if local.id.index() < mir.locals.len() {
                mir.locals[local.id.index()] = pval;
            }
        }

        ExecState::from_mir(mir)
    }
}

pub(super) struct InlineContext {
    pub(super) depth: u8,
    pub(super) budget: usize,
    pub(super) calls_left: usize,
    pub(super) call_stack: Vec<SymFnKey>,
    pub(super) faulted_regions: HashSet<RegionId>,
}

pub(crate) struct ResolvedCalleeInfo {
    pub(crate) full_callee: String,
    pub(crate) method_leaf: String,
    pub(crate) recv_expr_lower: Option<String>,
    pub(crate) recv_type_lower: Option<String>,
    pub(crate) recv_class_hint: Option<String>,
    pub(crate) recv_raw_class: Option<String>,
    pub(crate) resolve_name: Option<String>,
}

pub(super) struct IndexAccessCtx<'a> {
    pub(super) reg: &'a crate::state::MemoryRegion,
    pub(super) ptr: &'a PtrVal,
    pub(super) index_op: &'a Operand,
    pub(super) idx_val: &'a MirVal,
    pub(super) is_write: bool,
    pub(super) span: (u32, u32),
}

pub(super) struct BinOpSpec<'a> {
    pub(super) op: BinOp,
    pub(super) left: &'a Operand,
    pub(super) right: &'a Operand,
    pub(super) ty: &'a MirType,
    pub(super) span: (u32, u32),
}

pub(crate) struct CallCtx<'a> {
    pub(crate) dest: Option<LocalId>,
    pub(crate) callee: &'a Callee,
    pub(crate) args: &'a [Operand],
    pub(crate) arg_names: &'a [Option<String>],
    pub(crate) arg_vals: &'a [MirVal],
    pub(crate) is_new: bool,
    pub(crate) span: (u32, u32),
}

pub(super) struct SinkCheckSpec<'a> {
    pub(super) rule_id: u32,
    pub(super) hazard_mask: u64,
    pub(super) grammar: Option<SinkGrammar>,
    pub(super) recv_expr_lower: Option<&'a str>,
    pub(super) span: (u32, u32),
    pub(super) custom_trace: Option<Vec<MirTraceStep>>,
}
