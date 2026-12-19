//! Counterexample witness synthesizer and branch-directed concolic flipper.

use std::collections::BTreeSet;

use ironoak_hir::BinOp;
use maple_ir::{
    Callee, LocalId, MirFn, MirInstKind, MirModule, MirTerm, MirType, Operand, Place, Rvalue,
};

use crate::FaultKind;
use crate::value::{ConcreteVal, int_bounds};
use crate::vm::{FailureInjection, MirVm, RunReport, callee_leaf, spans_match};

/// Hard upper bound on concrete VM runs per candidate finding.
pub const MAX_RUNS: usize = 12;

/// Declarative input argument specification materialized freshly per VM run.
#[derive(Clone, Debug, PartialEq)]
pub enum SynthArg {
    Int(i128, u8, bool),
    Float(f64),
    Bool(bool),
    Str(String),
    Buffer {
        elem_bytes: usize,
        cap_elems: usize,
        init_str: Option<String>,
        zeroed: bool,
    },
    Null,
}

impl SynthArg {
    pub fn fmt_short(&self) -> String {
        match self {
            Self::Int(v, bits, signed) => format!("{v}:{}{bits}", if *signed { 'i' } else { 'u' }),
            Self::Float(x) => format!("{x}"),
            Self::Bool(b) => format!("{b}"),
            Self::Str(s) if s.len() > 24 => format!("\"{}...\"(len={})", &s[..16], s.len()),
            Self::Str(s) => format!("{s:?}"),
            Self::Buffer {
                cap_elems,
                init_str: Some(s),
                ..
            } if s.len() > 24 => format!("buf[{cap_elems}]=\"{}...\"(len={})", &s[..16], s.len()),
            Self::Buffer {
                cap_elems,
                init_str: Some(s),
                ..
            } => format!("buf[{cap_elems}]={s:?}"),
            Self::Buffer {
                cap_elems,
                zeroed: true,
                ..
            } => format!("buf[{cap_elems}]=0"),
            Self::Buffer { cap_elems, .. } => format!("buf[{cap_elems}]"),
            Self::Null => "NULL".to_string(),
        }
    }
}

/// Single synthesized test case driving one [`MirVm`] run.
#[derive(Clone, Debug)]
pub struct SynthCase {
    pub label: String,
    pub args: Vec<SynthArg>,
    pub injection: FailureInjection,
}

/// Outcome of one synthesized execution paired with the inputs that drove it.
pub struct ExecutedCase {
    pub case: SynthCase,
    pub report: RunReport,
}

#[derive(Default)]
struct FnProfile {
    cmp_consts: Vec<i128>,
    alloc_caps: Vec<usize>,
    stack_alloc_caps: Vec<usize>,
    target_call_name: Option<String>,
    target_snprintf_cap: Option<usize>,
    dst_params: BTreeSet<LocalId>,
    src_str_params: BTreeSet<LocalId>,
    stream_params: BTreeSet<LocalId>,
}

fn collect_fn_profile(func: &MirFn, target_span: (u32, u32)) -> FnProfile {
    let mut prof = FnProfile::default();
    let param_set: BTreeSet<LocalId> = func.params.iter().copied().collect();
    let mut cmp_set = BTreeSet::new();
    let mut cap_set = BTreeSet::new();
    let mut stack_cap_set = BTreeSet::new();

    for bb in &func.blocks {
        for inst in &bb.insts {
            match &inst.kind {
                MirInstKind::Assign {
                    rvalue: Rvalue::BinaryOp { left, right, .. },
                    ..
                } => {
                    for op in [left, right] {
                        if let Operand::ConstInt(c, _) = *op {
                            cmp_set.insert(c);
                            if let Some(m) = c.checked_sub(1) {
                                cmp_set.insert(m);
                            }
                            if let Some(p) = c.checked_add(1) {
                                cmp_set.insert(p);
                            }
                        }
                    }
                }
                MirInstKind::Assign {
                    rvalue:
                        Rvalue::Alloc {
                            count: Operand::ConstInt(n, _),
                            ..
                        },
                    ..
                } if *n > 0 => {
                    let cap = (*n).min(4096) as usize;
                    cap_set.insert(cap);
                    stack_cap_set.insert(cap);
                }
                MirInstKind::Call { callee, args, .. } => {
                    let leaf = match callee {
                        Callee::Direct(n) => callee_leaf(n),
                        Callee::Method { method, .. } => callee_leaf(method),
                        Callee::Indirect(_) => String::new(),
                    };
                    if spans_match(inst.span, target_span) && prof.target_call_name.is_none() {
                        prof.target_call_name = Some(leaf.clone());
                        if matches!(leaf.as_str(), "snprintf" | "vsnprintf")
                            && let Some(Operand::ConstInt(n, _)) = args.get(1)
                            && *n > 0
                        {
                            prof.target_snprintf_cap = Some((*n).min(4096) as usize);
                        }
                    }
                    mark_param_roles(&mut prof, &param_set, &leaf, args);
                    for a in args {
                        if let Operand::ConstInt(n, _) = *a
                            && n > 0
                            && n <= 4096
                        {
                            cap_set.insert(n as usize);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    prof.cmp_consts = cmp_set.into_iter().take(16).collect();
    prof.alloc_caps = cap_set.into_iter().take(8).collect();
    prof.stack_alloc_caps = stack_cap_set.into_iter().take(8).collect();
    prof
}

fn mark_param_roles(
    prof: &mut FnProfile,
    param_set: &BTreeSet<LocalId>,
    leaf: &str,
    args: &[Operand],
) {
    let local_at = |idx: usize| match args.get(idx) {
        Some(Operand::Copy(Place::Local(id))) if param_set.contains(id) => Some(*id),
        _ => None,
    };
    match leaf {
        "strcpy" | "strncpy" | "strcat" | "strncat" | "memcpy" | "memmove" => {
            if let Some(d) = local_at(0) {
                prof.dst_params.insert(d);
            }
            if let Some(s) = local_at(1) {
                prof.src_str_params.insert(s);
            }
        }
        "memset" | "sprintf" | "snprintf" | "vsnprintf" | "gets" => {
            if let Some(d) = local_at(0) {
                prof.dst_params.insert(d);
            }
        }
        "memcmp" | "bcmp" => {
            if let Some(a) = local_at(0) {
                prof.dst_params.insert(a);
            }
            if let Some(b) = local_at(1) {
                prof.dst_params.insert(b);
            }
        }
        "memchr" => {
            if let Some(a) = local_at(0) {
                prof.dst_params.insert(a);
            }
        }
        "strlen" | "strcmp" | "strncmp" | "strchr" | "strrchr" | "strstr" | "atoi" | "atol"
        | "atoll" | "strtol" | "strtoul" | "strdup" | "puts" => {
            if let Some(s) = local_at(0) {
                prof.src_str_params.insert(s);
            }
            if matches!(leaf, "strcmp" | "strncmp" | "strstr")
                && let Some(s) = local_at(1)
            {
                prof.src_str_params.insert(s);
            }
        }
        "fgets" => {
            if let Some(d) = local_at(0) {
                prof.dst_params.insert(d);
            }
            if let Some(fp) = local_at(2) {
                prof.stream_params.insert(fp);
            }
        }
        "fread" | "fwrite" => {
            if let Some(d) = local_at(0) {
                prof.dst_params.insert(d);
            }
            if let Some(fp) = local_at(3) {
                prof.stream_params.insert(fp);
            }
        }
        "fgetc" | "getc" | "fclose" | "fflush" | "fseek" | "ftell" | "fprintf" | "fscanf" => {
            if let Some(fp) = local_at(0) {
                prof.stream_params.insert(fp);
            }
        }
        "fputs" | "fputc" | "putc" => {
            if let Some(fp) = local_at(1) {
                prof.stream_params.insert(fp);
            }
        }
        _ => {}
    }
}

fn default_arg_for_param(
    func: &MirFn,
    param_id: LocalId,
    prof: &FnProfile,
    long_str: bool,
) -> SynthArg {
    let local = func.locals.get(param_id.index());
    let ty = local.map_or(&MirType::Unknown, |l| &l.ty);
    let elem_bytes = match ty {
        MirType::Ptr { elem_bits: Some(b) } => (b / 8).max(1) as usize,
        _ => 1,
    };
    let dst_cap = prof
        .stack_alloc_caps
        .first()
        .copied()
        .unwrap_or(16)
        .clamp(8, 128);
    match ty {
        MirType::Int { bits, signed } => SynthArg::Int(0, *bits, *signed),
        MirType::Float { .. } => SynthArg::Float(1.0),
        MirType::Bool => SynthArg::Bool(true),
        MirType::Str => SynthArg::Str(if long_str {
            "A".repeat(128)
        } else {
            "hello".to_string()
        }),
        MirType::Ptr { .. } => {
            if prof.stream_params.contains(&param_id) {
                SynthArg::Buffer {
                    elem_bytes: 8,
                    cap_elems: 1,
                    init_str: None,
                    zeroed: true,
                }
            } else if prof.src_str_params.contains(&param_id) {
                let s = if long_str {
                    "A".repeat(128)
                } else {
                    "hello".to_string()
                };
                SynthArg::Buffer {
                    elem_bytes: 1,
                    cap_elems: s.len() + 1,
                    init_str: Some(s),
                    zeroed: false,
                }
            } else {
                SynthArg::Buffer {
                    elem_bytes,
                    cap_elems: dst_cap,
                    init_str: None,
                    zeroed: true,
                }
            }
        }
        MirType::Aggregate => SynthArg::Buffer {
            elem_bytes: 8,
            cap_elems: 16,
            init_str: None,
            zeroed: true,
        },
        MirType::Void | MirType::Unknown => {
            if prof.src_str_params.contains(&param_id) {
                let s = if long_str {
                    "A".repeat(128)
                } else {
                    "hello".to_string()
                };
                SynthArg::Buffer {
                    elem_bytes: 1,
                    cap_elems: s.len() + 1,
                    init_str: Some(s),
                    zeroed: false,
                }
            } else if prof.dst_params.contains(&param_id) || prof.stream_params.contains(&param_id)
            {
                SynthArg::Buffer {
                    elem_bytes: 1,
                    cap_elems: dst_cap,
                    init_str: None,
                    zeroed: true,
                }
            } else {
                SynthArg::Int(0, 32, true)
            }
        }
    }
}

fn baseline_args(func: &MirFn, prof: &FnProfile, long_str: bool) -> Vec<SynthArg> {
    func.params
        .iter()
        .map(|pid| default_arg_for_param(func, *pid, prof, long_str))
        .collect()
}

fn build_seed_cases(func: &MirFn, fault: FaultKind, target_span: (u32, u32)) -> Vec<SynthCase> {
    let prof = collect_fn_profile(func, target_span);
    let mut cases = Vec::new();
    let push = |cases: &mut Vec<SynthCase>, c: SynthCase| {
        if cases.len() < MAX_RUNS {
            cases.push(c);
        }
    };

    if fault == FaultKind::WrongReturnCheck {
        // Run A: non-failing baseline for differential failure-injection comparison.
        push(
            &mut cases,
            SynthCase {
                label: "baseline_normal".to_string(),
                args: baseline_args(func, &prof, false),
                injection: FailureInjection::default(),
            },
        );
        let is_snprintf = prof
            .target_call_name
            .as_deref()
            .is_some_and(|n| matches!(n, "snprintf" | "vsnprintf"));
        if is_snprintf {
            let cap = prof.target_snprintf_cap.unwrap_or(64);
            let inj = FailureInjection {
                fail_call_span: Some(target_span),
                fail_all_fallible: false,
                snprintf_trunc_return: Some((cap + 32) as i128),
            };
            push(
                &mut cases,
                SynthCase {
                    label: format!("snprintf_trunc_return({})", cap + 32),
                    args: baseline_args(func, &prof, false),
                    injection: inj.clone(),
                },
            );
            if !prof.src_str_params.is_empty() {
                push(
                    &mut cases,
                    SynthCase {
                        label: format!("snprintf_trunc_return_long_str({})", cap + 32),
                        args: baseline_args(func, &prof, true),
                        injection: inj,
                    },
                );
            }
        }
        push(
            &mut cases,
            SynthCase {
                label: "fail_target_call".to_string(),
                args: baseline_args(func, &prof, false),
                injection: FailureInjection {
                    fail_call_span: Some(target_span),
                    fail_all_fallible: false,
                    snprintf_trunc_return: None,
                },
            },
        );
        if !prof.src_str_params.is_empty() {
            push(
                &mut cases,
                SynthCase {
                    label: "baseline_normal_long_str".to_string(),
                    args: baseline_args(func, &prof, true),
                    injection: FailureInjection::default(),
                },
            );
            push(
                &mut cases,
                SynthCase {
                    label: "fail_target_call_long_str".to_string(),
                    args: baseline_args(func, &prof, true),
                    injection: FailureInjection {
                        fail_call_span: Some(target_span),
                        fail_all_fallible: false,
                        snprintf_trunc_return: None,
                    },
                },
            );
        }
        let base_args = baseline_args(func, &prof, false);
        let alt_args: Vec<SynthArg> = base_args
            .iter()
            .map(|a| match a {
                SynthArg::Int(0, b, s) => SynthArg::Int(1, *b, *s),
                SynthArg::Bool(true) => SynthArg::Bool(false),
                other => other.clone(),
            })
            .collect();
        if alt_args != base_args {
            push(
                &mut cases,
                SynthCase {
                    label: "baseline_alt_scalars".to_string(),
                    args: alt_args.clone(),
                    injection: FailureInjection::default(),
                },
            );
            push(
                &mut cases,
                SynthCase {
                    label: "fail_target_call_alt_scalars".to_string(),
                    args: alt_args,
                    injection: FailureInjection {
                        fail_call_span: Some(target_span),
                        fail_all_fallible: false,
                        snprintf_trunc_return: None,
                    },
                },
            );
        }
        return cases;
    }

    match fault {
        FaultKind::BufferOverflow | FaultKind::OobRead => {
            push(
                &mut cases,
                SynthCase {
                    label: "long_str_128".to_string(),
                    args: baseline_args(func, &prof, true),
                    injection: FailureInjection::default(),
                },
            );
            push(
                &mut cases,
                SynthCase {
                    label: "short_str".to_string(),
                    args: baseline_args(func, &prof, false),
                    injection: FailureInjection::default(),
                },
            );
            let mut idx_probes = vec![0i128, -1, 1];
            for cap in &prof.alloc_caps {
                idx_probes.push(*cap as i128);
                idx_probes.push((*cap + 1) as i128);
                idx_probes.push((*cap + 32) as i128);
            }
            for &c in &prof.cmp_consts {
                idx_probes.push(c);
            }
            for v in idx_probes {
                if cases.len() >= MAX_RUNS {
                    break;
                }
                let mut args = baseline_args(func, &prof, false);
                let mut changed = false;
                for a in &mut args {
                    if let SynthArg::Int(_, b, s) = a {
                        *a = SynthArg::Int(v, *b, *s);
                        changed = true;
                    }
                }
                if changed {
                    push(
                        &mut cases,
                        SynthCase {
                            label: format!("idx={v}"),
                            args,
                            injection: FailureInjection::default(),
                        },
                    );
                }
            }
        }
        FaultKind::NullDeref => {
            push(
                &mut cases,
                SynthCase {
                    label: "baseline_non_null".to_string(),
                    args: baseline_args(func, &prof, false),
                    injection: FailureInjection::default(),
                },
            );
            push(
                &mut cases,
                SynthCase {
                    label: "fail_fallible_calls".to_string(),
                    args: baseline_args(func, &prof, false),
                    injection: FailureInjection {
                        fail_call_span: None,
                        fail_all_fallible: true,
                        snprintf_trunc_return: None,
                    },
                },
            );
            let base = baseline_args(func, &prof, false);
            for (i, a) in base.iter().enumerate() {
                if matches!(a, SynthArg::Buffer { .. } | SynthArg::Str(_)) {
                    let mut args = base.clone();
                    args[i] = SynthArg::Null;
                    push(
                        &mut cases,
                        SynthCase {
                            label: format!("param[{i}]=NULL"),
                            args,
                            injection: FailureInjection::default(),
                        },
                    );
                }
            }
        }
        FaultKind::IntOverflow | FaultKind::IntUnderflow => {
            let base = baseline_args(func, &prof, false);
            let int_indices: Vec<(usize, u8, bool)> = base
                .iter()
                .enumerate()
                .filter_map(|(i, a)| match a {
                    SynthArg::Int(_, b, s) => Some((i, *b, *s)),
                    _ => None,
                })
                .collect();
            if int_indices.len() >= 2 {
                let mut max_plus = base.clone();
                let (i0, b0, s0) = int_indices[0];
                let (i1, b1, s1) = int_indices[1];
                max_plus[i0] = SynthArg::Int(int_bounds(b0, s0).1, b0, s0);
                max_plus[i1] = SynthArg::Int(1, b1, s1);
                push(
                    &mut cases,
                    SynthCase {
                        label: "max_plus_1".to_string(),
                        args: max_plus,
                        injection: FailureInjection::default(),
                    },
                );
                let mut min_minus = base.clone();
                min_minus[i0] = SynthArg::Int(int_bounds(b0, s0).0, b0, s0);
                min_minus[i1] = SynthArg::Int(if s1 { -1 } else { 1 }, b1, s1);
                push(
                    &mut cases,
                    SynthCase {
                        label: "min_minus_1".to_string(),
                        args: min_minus,
                        injection: FailureInjection::default(),
                    },
                );
            }
            let uniform_case = |label: String, f: &dyn Fn(u8, bool) -> i128| {
                let mut args = base.clone();
                for &(idx, b, s) in &int_indices {
                    args[idx] = SynthArg::Int(f(b, s), b, s);
                }
                SynthCase {
                    label,
                    args,
                    injection: FailureInjection::default(),
                }
            };
            push(
                &mut cases,
                uniform_case("all_max".to_string(), &|b, s| int_bounds(b, s).1),
            );
            push(
                &mut cases,
                uniform_case("all_min".to_string(), &|b, s| int_bounds(b, s).0),
            );
            push(&mut cases, uniform_case("all_zero".to_string(), &|_, _| 0));
            push(
                &mut cases,
                uniform_case("all_neg1".to_string(), &|b, s| {
                    if s { -1 } else { int_bounds(b, s).1 }
                }),
            );
            for &c in &prof.cmp_consts {
                if cases.len() >= MAX_RUNS {
                    break;
                }
                push(
                    &mut cases,
                    uniform_case(format!("const={c}"), &|b, s| {
                        let (lo, hi) = int_bounds(b, s);
                        c.clamp(lo, hi)
                    }),
                );
            }
        }
        FaultKind::DivByZero => {
            let base = baseline_args(func, &prof, false);
            push(
                &mut cases,
                SynthCase {
                    label: "all_zero".to_string(),
                    args: base
                        .iter()
                        .map(|a| match a {
                            SynthArg::Int(_, b, s) => SynthArg::Int(0, *b, *s),
                            SynthArg::Float(_) => SynthArg::Float(0.0),
                            other => other.clone(),
                        })
                        .collect(),
                    injection: FailureInjection::default(),
                },
            );
            for (i, a) in base.iter().enumerate() {
                if matches!(a, SynthArg::Int(..) | SynthArg::Float(_)) {
                    let mut args = base.clone();
                    args[i] = match a {
                        SynthArg::Int(_, b, s) => SynthArg::Int(0, *b, *s),
                        _ => SynthArg::Float(0.0),
                    };
                    push(
                        &mut cases,
                        SynthCase {
                            label: format!("param[{i}]=0"),
                            args,
                            injection: FailureInjection::default(),
                        },
                    );
                }
            }
            push(
                &mut cases,
                SynthCase {
                    label: "all_one".to_string(),
                    args: base
                        .iter()
                        .map(|a| match a {
                            SynthArg::Int(_, b, s) => SynthArg::Int(1, *b, *s),
                            other => other.clone(),
                        })
                        .collect(),
                    injection: FailureInjection::default(),
                },
            );
        }
        _ => {
            push(
                &mut cases,
                SynthCase {
                    label: "baseline".to_string(),
                    args: baseline_args(func, &prof, false),
                    injection: FailureInjection::default(),
                },
            );
            push(
                &mut cases,
                SynthCase {
                    label: "fail_fallible".to_string(),
                    args: baseline_args(func, &prof, false),
                    injection: FailureInjection {
                        fail_call_span: None,
                        fail_all_fallible: true,
                        snprintf_trunc_return: None,
                    },
                },
            );
        }
    }

    if cases.is_empty() {
        cases.push(SynthCase {
            label: "baseline".to_string(),
            args: baseline_args(func, &prof, false),
            injection: FailureInjection::default(),
        });
    }
    cases
}

/// Materializes declarative [`SynthArg`] specs into concrete values inside `vm`.
pub fn materialize_args(vm: &mut MirVm<'_>, specs: &[SynthArg]) -> Vec<ConcreteVal> {
    specs
        .iter()
        .map(|s| match s {
            SynthArg::Int(v, b, sg) => ConcreteVal::Int(*v, *b, *sg),
            SynthArg::Float(x) => ConcreteVal::Float(*x),
            SynthArg::Bool(b) => ConcreteVal::Bool(*b),
            SynthArg::Str(st) => ConcreteVal::Str(st.clone()),
            SynthArg::Null => ConcreteVal::Null,
            SynthArg::Buffer {
                elem_bytes,
                cap_elems,
                init_str,
                zeroed,
            } => vm.alloc_param_buffer(*elem_bytes, *cap_elems, init_str.as_deref(), *zeroed),
        })
        .collect()
}

/// Synthesizes inputs, runs up to [`MAX_RUNS`] concrete executions, and attempts
/// branch-directed flipping if `target_span` was not initially reached.
pub fn run_with_synth(
    modules: &[MirModule],
    func: &MirFn,
    fault: FaultKind,
    target_span: (u32, u32),
    matches_fault: impl Fn(FaultKind) -> bool,
) -> Vec<ExecutedCase> {
    let mut seeds = build_seed_cases(func, fault, target_span);
    let mut results = Vec::new();
    let mut reached_any = false;

    while let Some(case) = seeds.first().cloned() {
        seeds.remove(0);
        if results.len() >= MAX_RUNS {
            break;
        }
        let mut vm = MirVm::new(modules, case.injection.clone(), Some(target_span));
        let concrete = materialize_args(&mut vm, &case.args);
        let report = vm.run_fn(func, concrete);
        reached_any |= report.reached_target;
        let hit_fault = if fault == FaultKind::WrongReturnCheck {
            false
        } else {
            report.observed.iter().any(|o| matches_fault(o.kind))
        };
        results.push(ExecutedCase { case, report });
        if hit_fault {
            return results;
        }
        if seeds.is_empty()
            && !reached_any
            && results.len() < MAX_RUNS
            && fault != FaultKind::WrongReturnCheck
            && let Some(flipped) = try_flip_branch(func, &results)
        {
            seeds.push(flipped);
        }
    }

    results
}

fn try_flip_branch(func: &MirFn, results: &[ExecutedCase]) -> Option<SynthCase> {
    let last = results.last()?;
    for br in last.report.branches.iter().rev() {
        let Some(local_id) = br.cond_local else {
            continue;
        };
        let Some(p_idx) = func.params.iter().position(|p| *p == local_id) else {
            continue;
        };
        let mut args = last.case.args.clone();
        let mutated = match &args[p_idx] {
            SynthArg::Bool(b) => Some(SynthArg::Bool(!*b)),
            SynthArg::Null => Some(SynthArg::Buffer {
                elem_bytes: 1,
                cap_elems: 16,
                init_str: None,
                zeroed: true,
            }),
            SynthArg::Buffer { .. } => Some(SynthArg::Null),
            SynthArg::Int(cur, b, s) => {
                find_branch_const(func, br.span, local_id).and_then(|(op, c)| {
                    let (lo, hi) = int_bounds(*b, *s);
                    let target = match op {
                        BinOp::Eq => c,
                        BinOp::Ne => c.saturating_add(1),
                        BinOp::Lt | BinOp::Le => c.saturating_sub(1),
                        BinOp::Gt | BinOp::Ge => c.saturating_add(1),
                        _ => c,
                    }
                    .clamp(lo, hi);
                    (target != *cur).then_some(SynthArg::Int(target, *b, *s))
                })
            }
            _ => None,
        };
        if let Some(new_val) = mutated {
            args[p_idx] = new_val;
            let already = results.iter().any(|r| r.case.args == args);
            if !already {
                return Some(SynthCase {
                    label: format!("flip_param[{p_idx}]"),
                    args,
                    injection: last.case.injection.clone(),
                });
            }
        }
    }
    None
}

fn find_branch_const(
    func: &MirFn,
    branch_span: (u32, u32),
    local_id: LocalId,
) -> Option<(BinOp, i128)> {
    for bb in &func.blocks {
        for inst in &bb.insts {
            if !matches!(bb.term, MirTerm::Branch { span, .. } if span == branch_span) {
                continue;
            }
            if let MirInstKind::Assign {
                rvalue: Rvalue::BinaryOp {
                    op, left, right, ..
                },
                ..
            } = &inst.kind
            {
                if matches!(left, Operand::Copy(Place::Local(id)) if *id == local_id)
                    && let Operand::ConstInt(c, _) = *right
                {
                    return Some((*op, c));
                }
                if matches!(right, Operand::Copy(Place::Local(id)) if *id == local_id)
                    && let Operand::ConstInt(c, _) = *left
                {
                    return Some((*op, c));
                }
            }
        }
    }
    None
}
